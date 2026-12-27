import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 1153022669206519822) (lf 57349)) (node (lf 8560118009301034107016) (lf 927851487487967304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249124504285802479684) (lf 1135020364117164062) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15772246187) (lf 116012436029452) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454791) (lf 3506545) (lf 7674638259462424887334) (lf 92918464454791)) (node (lf 12550856883) (lf 136350717313144) (lf 12550856883) (lf 12550856883)) (node (lf 8117540287063797563540) (lf 105564659515438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 1044951125180874820) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46730922074117) (lf 138549405024380) (lf 140749836877880) (lf 46730922074117)) (node (lf 136901614297241) (lf 94568200781848) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126020867216195738) (lf 1008916274136809518) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2056379) (lf 828737102253850632) (lf 2056379) (lf 2056379))) (node (node (lf 15100747921) (lf 107215270019136) (lf 1153052360450097232) (lf 15100747921)) (node (lf 5704851525) (lf 9150512885654113337368) (lf 5704851525) (lf 5704851525)) (node (lf 16443580645) (lf 1135023666813173844) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 1071953475719790604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1153035863346249742) (lf 1204363)) (node (lf 130304007577771) (lf 1117009268907638868) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 136350985945208) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554371768492) (lf 950373881590972452) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 936842186350624810) (lf 7379454317793297612932)) (node (lf 16443187365) (lf 109960827043886) (lf 16443187365) (lf 16443187365)) (node (lf 2023635) (lf 109963646435400) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 74770817318920) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 1008889885857439768) (lf 9003074058645175894072) (lf 3691192343)) (node (lf 855786745484361882) (lf 864783497632940056) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778271) (lf 900822192269885494) (lf 778271) (lf 778271)) (node (lf 1153060609606910172) (lf 7674701293364533772296) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 95119098552453) (lf 138549404860462) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912794631) (lf 116559507521566) (lf 6912794631) (lf 6912794631)) (node (lf 7986798631) (lf 9298086860234290741312) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 17180360716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 1153035863748902932) (lf 10000343173)) (node (lf 34637904994319) (lf 83572547764248) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510223433) (lf 1116992774421282870) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 1062965521945559082) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43432789794827) (lf 13087408158) (lf 882802288551755824) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 113262181089358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901657) (lf 1008919577772163150) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393833) (lf 8707502788712033533960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893321) (lf 116561319460894) (lf 1071971067906097212) (lf 10268893321)) (node (lf 106115691405495) (lf 102264782307352) (lf 106115691405495) (lf 106115691405495)) (node (lf 876647) (lf 9150485880549023481910) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 1153051256106614792) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875314855) (lf 116561320296532) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 109955994992670) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044900) (lf 1117002666804641864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195179) (lf 1071986461069115404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 7231979450987862016036) (lf 11208302727)) (node (lf 167130062790702) (lf 105562780467230) (lf 167130062790702) (lf 167130062790702)) (node (lf 680003) (lf 927851485676027976) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 116010825252920) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 109964250185800) (lf 8781587024572645507120) (lf 114910844559503)) (node (lf 9076653869361651925142) (lf 1117002668415320136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1116992771199516718) (lf 680011) (lf 680011)) (node (lf 141303956054201) (lf 7674593206973476683784) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627467) (lf 105564391891008) (lf 1153055657777070142) (lf 12550627467)) (node (lf 12953575601) (lf 1008908581313708056) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 954868686601748544) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1071946878649925644) (lf 3318163) (lf 3318163))) (node (node (lf 128105521160359) (lf 900827140743299136) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 116560715481118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 116009886015530) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359031) (lf 7674593210272011567118) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 1071934784022216718) (lf 548871)) (node (lf 10994736874783047434250) (lf 109958679560259) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124504285399777292) (lf 123152819290142) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194667) (lf 17181597708) (lf 7584194667) (lf 7584194667))) (node (node (lf 110512261111943) (lf 3195253) (lf 140748628918310) (lf 110512261111943)) (node (lf 16308986035) (lf 12483657872) (lf 16308986035) (lf 16308986035)) (node (lf 729159) (lf 136350985551918) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 1044951125986181200) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876947) (lf 107212584501272) (lf 7674728341350577111096) (lf 10268876947)) (node (lf 12416524441) (lf 864774695634059288) (lf 12416524441) (lf 12416524441)) (node (lf 8389402717) (lf 1117005965339246638) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084797) (lf 8560117987306438590472) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 352291) (lf 136350985551907) (lf 1153055660864077932) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1008889886931681304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 136351925076080) (lf 15906676933) (lf 15906676933)) (node (lf 3293455) (lf 855785088431357964) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 8781713106670514438158) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 1117015860944044067) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532684431) (lf 105564391079982) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856897103) (lf 116009617293350) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2885787659) (lf 3416479) (lf 7674728333653995716650) (lf 2885787659)) (node (lf 134152768077988) (lf 136349106503726) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023575) (lf 12483657840) (lf 2023575) (lf 2023575)) (node (lf 7986798647) (lf 1044909887320064008) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 882809985133166652) (lf 10268893319)) (node (lf 1126002723126591642) (lf 1116985076766146584) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 1116994974384062518) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249034431) (lf 8560172030501967134728) (lf 17249034431) (lf 17249034431))) (node (node (lf 11611185285) (lf 927848737836482614) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 138549740404766) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 9298113881832055013440) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 140750239547404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 7674593222366639472676) (lf 13221666949)) (node (lf 25841409253391) (lf 900803498022076440) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078771784) (lf 113262181285966) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695729) (lf 950357389721616432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961593105863866925062) (lf 9664225326) (lf 1071953475719888944) (lf 9961593105863866925062)) (node (lf 101717107957927) (lf 136351925272696) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 1135023665873649748) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164280) (lf 6125057697579801018376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 136352529055774) (lf 140753058463804) (lf 14563877013)) (node (lf 105565935583414) (lf 1116976278525034520) (lf 105565935583414) (lf 105565935583414)) (node (lf 942115) (lf 9298086854736732602422) (lf 942115) (lf 942115)) (node (lf 17249018049) (lf 792711602964119564) (lf 17249018049) (lf 17249018049))) (node (node (lf 1035927981128999074) (lf 123158390063200) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485861384) (lf 136347495284766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196226605860028488) (lf 9150593980134220103758) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326251) (lf 7674512145478718750734) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3359083) (lf 8781532974780047196196) (lf 13355835527)) (node (lf 106114751766697) (lf 9664593950) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 1008919577503727694) (lf 1728707) (lf 1728707)) (node (lf 68727597867123) (lf 1071972722139840568) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14027202705) (lf 116559172468820) (lf 8781695110963702595632) (lf 14027202705)) (node (lf 35737953558553) (lf 1135020365459718222) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007643) (lf 116560715481134) (lf 1007643) (lf 1007643)) (node (lf 9187586568371679461560) (lf 7674611221371986198536) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960965571011592206) (lf 123158389915744) (lf 1153035866970128452) (lf 10551960965571011592206)) (node (lf 141300197695665) (lf 7379562404179991855128) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 1135012671696896064) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 882796790993436684) (lf 3547567) (lf 3547567))) (node (node (lf 101716168319113) (lf 1008911876090232867) (lf 101716168319113) (lf 101716168319113)) (node (lf 876619) (lf 138550948364318) (lf 876619) (lf 876619)) (node (lf 7449960491) (lf 116007604027400) (lf 7449960491) (lf 7449960491)) (node (lf 3211577) (lf 6789194530728616263694) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7674728318260832927758) (lf 1138821)) (node (lf 129205167038635) (lf 1008919572671741987) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 138546787516446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314408036) (lf 936826793389326350) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 110511187370117) (lf 3342709) (lf 1153035864956862502) (lf 110511187370117)) (node (lf 8929061901273685835922) (lf 116559776448596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 900819992575541302) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 140753059340392) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295441557) (lf 107212584632344) (lf 1153029269094957112) (lf 14295441557)) (node (lf 9150449853405433495704) (lf 1008889885857398808) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101305045) (lf 1117009263874179118) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675216444) (lf 1153022668803866632) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1400995) (lf 13087752238) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 1134990677303492632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 7822320312737077985344) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1071957873766367244) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 1153018271562596372) (lf 2483101701)) (node (lf 129754184655012) (lf 1135030259721961539) (lf 129754184655012) (lf 129754184655012)) (node (lf 1071971074416623758) (lf 11275206702) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 110620845065368920025317422) (lf 950356289807319082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476787339) (lf 3383707) (lf 1153055656434892842) (lf 11476787339)) (node (lf 1499191) (lf 900819990696493110) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 927847087897952320) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 6051171642093026263048) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 13086605342) (lf 140750239547452) (lf 819738705199775878)) (node (lf 173731159212093) (lf 864785696656195608) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101272273) (lf 7822284278442500816950) (lf 15101272273) (lf 15101272273)) (node (lf 16846348479) (lf 8560226073697495678984) (lf 16846348479) (lf 16846348479))) (node (node (lf 30239724199943) (lf 1135014320695902262) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 105564659515422) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1116998268758130752) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 140750642249740) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 8560081973902582349860) (lf 1006706695)) (node (lf 61026049810447) (lf 83572548304920) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085524113) (lf 136351925469304) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992432) (lf 950373882396278832) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113259362508938) (lf 12483428387) (lf 8707718983484380266544) (lf 113259362508938)) (node (lf 105015642841255) (lf 954868683783176256) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 136350985551984) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554745) (lf 7010501413119470108680) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7969822186296669536392) (lf 13087604782) (lf 140753461166140) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 7822239225953552613400) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 1008906379606097974) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 882786895388639244) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824421) (lf 136351925428344) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 900819985864507422) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 9150593983432754987092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244337) (lf 7010501416418004992014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3342701) (lf 8781587017975575740452) (lf 1122313)) (node (lf 97318323159184) (lf 11275468846) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327672045637) (lf 1135023665605214292) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 116012436029500) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 123154966773827) (lf 1153052358302613552) (lf 3422724115)) (node (lf 1405158271937331224) (lf 1135023663994601556) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056413) (lf 138550948364334) (lf 2056413) (lf 2056413)) (node (lf 8389615731) (lf 7010555456314998652936) (lf 8389615731) (lf 8389615731))) (node (node (lf 86441664369572064459407374) (lf 100067101294627) (lf 1153049061109858372) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 864774698855563288) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 109963645943880) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 93462515236876) (lf 3227913) (lf 3227913))) (node (node (lf 128105521225897) (lf 105560633008192) (lf 128105521225897) (lf 128105521225897)) (node (lf 1053955576127045770) (lf 1008911876090232862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 116009617113100) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 8560081961807954444302) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 8560226076996030562318) (lf 1138823)) (node (lf 1053936882281627786) (lf 1135020368882270286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644899552838074382) (lf 105564660367424) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 950352989795991572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110512261243017) (lf 3408249) (lf 792726996932493354) (lf 110512261243017)) (node (lf 12013838485) (lf 138550009004156) (lf 12013838485) (lf 12013838485)) (node (lf 1777863) (lf 100067101769782) (lf 1777863) (lf 1777863)) (node (lf 16980549845) (lf 639585914816921608) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 864780748853870616) (lf 9002947957855609290808) (lf 14295408773)) (node (lf 105015911211163) (lf 94569275523096) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 136347495825454) (lf 1810645) (lf 1810645)) (node (lf 141304224719085) (lf 1044909887320457224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 160535408844834) (lf 123158389325870) (lf 160535408844834) (lf 160535408844834)) (node (lf 5302198343) (lf 12483624990) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 9298059838636526469184) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 114354578489356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 140747420958740) (lf 4630618117)) (node (lf 61026184060971) (lf 1135043458626453624) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223439) (lf 864791195288076342) (lf 6510223439) (lf 6510223439)) (node (lf 131407344877774) (lf 950363986388828202) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 909820593553129611) (lf 83572547936280) (lf 7674674293757002055728) (lf 909820593553129611)) (node (lf 65425170178103) (lf 1116992772810670134) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120967257) (lf 1116998272247857216) (lf 8120967257) (lf 8120967257)) (node (lf 2023655) (lf 639585917903945736) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988180) (lf 13087752222) (lf 1071964470836232252) (lf 10330573028832560988180)) (node (lf 35738356211759) (lf 94568201453592) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 9298023804341949300790) (lf 843877) (lf 843877)) (node (lf 140754267586750) (lf 1153035862943596552) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 10847144907794593103878) (lf 107215270133824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 138550008840222) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 927851481917931592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 1098992666072973324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 936838887815741476) (lf 4764852231)) (node (lf 61027123585039) (lf 11543904286) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322158224) (lf 1008911880922333248) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1990771) (lf 950367285460631602) (lf 1990771) (lf 1990771))) (node (node (lf 97316511015049) (lf 105562780467235) (lf 8781532981377116962864) (lf 97316511015049)) (node (lf 105015642742935) (lf 1135012668878323776) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 864791188308672558) (lf 761939) (lf 761939)) (node (lf 136905641238713) (lf 8781388844198808289288) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269907) (lf 12483624995) (lf 8707746012778725933118) (lf 1269907)) (node (lf 1441187619047669808) (lf 864793393237590040) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1135007169977909302) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 882795691481792524) (lf 3252619) (lf 3252619))) (node (node (lf 101716705222823) (lf 138550948364355) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769540) (lf 1116992771199516702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 1117015860944175200) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195187) (lf 8781388847497343172622) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143286557491204) (lf 3375473) (lf 1153051257985663012) (lf 9740205143286557491204)) (node (lf 1378131176212152338) (lf 109962438246472) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 102762974726248130400632852) (lf 138549740404848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316500) (lf 17181597756) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 13087408240) (lf 1153055656971763762) (lf 12013707411)) (node (lf 12416639129) (lf 136349106503792) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 105560632983598) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 8707655911099364409352) (lf 16980599019) (lf 16980599019))) (node (node (lf 1581201) (lf 12483657795) (lf 8707908152260916215888) (lf 1581201)) (node (lf 1614019) (lf 8265042148516679974936) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1117005969768775758) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 882802288551657484) (lf 3195149) (lf 3195149))) (node (node (lf 8560118009301034123428) (lf 1116999922857476160) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7315529741) (lf 927851479636181022) (lf 7315529741) (lf 7315529741)) (node (lf 16846282987) (lf 116010825220108) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 7010564466812788293646) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 882783596854083598) (lf 90117)) (node (lf 1400875) (lf 1008916274136809507) (lf 1400875) (lf 1400875)) (node (lf 12249052440094292082700) (lf 1008922871206674462) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 9224444023324234301610) (lf 127557509644300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499207) (lf 3539313) (lf 8707655927592038826022) (lf 110510650499207)) (node (lf 12282388627) (lf 138549740568700) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 116559775957038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114419) (lf 1062965523690389572) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243006692703223812) (lf 138548129792067) (lf 7231979461982978293816) (lf 1243006692703223812)) (node (lf 12953526441) (lf 83565970964504) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 109958679560238) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 7010591485112017682440) (lf 16846315707) (lf 16846315707))) (node (node (lf 123158188458128) (lf 123156845821987) (lf 1153051262549065832) (lf 123158188458128)) (node (lf 4899512325) (lf 9298086838244058185752) (lf 4899512325) (lf 4899512325)) (node (lf 15638241477) (lf 123157785477216) (lf 15638241477) (lf 15638241477)) (node (lf 3162383) (lf 1098975073886666764) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3359055) (lf 8707908115977032499214) (lf 1335435)) (node (lf 130303739125925) (lf 1135023667417153620) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 138550009200764) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 950352991003951142) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3187075) (lf 1062942977796046890) (lf 1138699)) (node (lf 16443187349) (lf 116557896908846) (lf 16443187349) (lf 16443187349)) (node (lf 1728663) (lf 113262181318734) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 855758700151930888) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 1008895936929988632) (lf 1153051259327840312) (lf 3691241495)) (node (lf 1126004372998078634) (lf 900812294651969560) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 954865387798429750) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 8560145008904202862600) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 138551552344110) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 123156577386526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 8265096213702441074752) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 882809985133166604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 1153051256911921172) (lf 11074084997)) (node (lf 61027123601455) (lf 819738704729260056) (lf 61027123601455) (lf 61027123601455)) (node (lf 7583965257) (lf 1135007172930797622) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 1071972721200316458) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 25840603750407) (lf 13087604880) (lf 936845484885508144) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 116560715972692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 1008922876307046484) (lf 15101272277) (lf 15101272277)) (node (lf 66528440393785) (lf 8781289765007005958152) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416393367) (lf 123156241842206) (lf 140751447654460) (lf 12416393367)) (node (lf 12953575611) (lf 864774695634190360) (lf 12953575611) (lf 12953575611)) (node (lf 942183) (lf 9298059833138968330294) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 1153052355618258952) (lf 17249050849) (lf 17249050849))) (node (node (lf 127004935774343) (lf 123157785346083) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 116553870065694) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960349040712) (lf 1135017065582559304) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244331) (lf 140753326931980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 7674701308757696561188) (lf 13355786375)) (node (lf 1369155863667154990) (lf 109960827043870) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 942163) (lf 1008916278968844360) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 950367285863284792) (lf 16846315699) (lf 16846315699))) (node (node (lf 11879456905) (lf 113259361976387) (lf 9002947953457562779696) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1135017066924834888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 1135007169977434158) (lf 679963) (lf 679963)) (node (lf 9445854497302812360920) (lf 6494019600652427411464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269909) (lf 107215269986368) (lf 8560226106682844512324) (lf 1269909)) (node (lf 141300197744817) (lf 102264782848024) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 1008911882130292800) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 792724797103849484) (lf 3350935) (lf 3350935))) (node (node (lf 101716705222821) (lf 927848738507571264) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443753096) (lf 123157785346078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 116010825539640) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 8707610878401625505806) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 140747018305550) (lf 155659)) (node (lf 1342130965958639626) (lf 1117002671837872200) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12249124504285802430476) (lf 1117015860944044062) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8389501035) (lf 950352989393338382) (lf 8389501035) (lf 8389501035))) (node (node (lf 92918464454789) (lf 3228021) (lf 7674728331454972461094) (lf 92918464454789)) (node (lf 102816619585683) (lf 105564660170816) (lf 102816619585683) (lf 102816619585683)) (node (lf 974937) (lf 138550008840238) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 1062965524495695952) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220755) (lf 107213659242520) (lf 8707746009480191049784) (lf 1220755)) (node (lf 16711622825) (lf 900803493189894168) (lf 16711622825) (lf 16711622825)) (node (lf 761941) (lf 1135020364117164078) (lf 761941) (lf 761941)) (node (lf 68727329366077) (lf 8707691939896383438856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 417827) (lf 136350985551939) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 9150593950447406153752) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 138550948364400) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 882806686598234124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1153051256509267982) (lf 1089541)) (node (lf 1062946280693907620) (lf 1117015860944044099) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071971074416656582) (lf 109962437656622) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856897071) (lf 950367284655325222) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5033271307) (lf 3441021) (lf 8560172049193664806954) (lf 5033271307)) (node (lf 134152768077972) (lf 138548129792046) (lf 134152768077972) (lf 134152768077972)) (node (lf 1108004269683425430) (lf 136351925502072) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13798705064518622167094) (lf 1062924286097981448) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 936853181466918972) (lf 12282175639)) (node (lf 21206925373) (lf 1134999475275661336) (lf 21206925373) (lf 21206925373)) (node (lf 1585320401457348688) (lf 1135009372893577270) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249001711) (lf 8707745983091911983112) (lf 17249001711) (lf 17249001711))) (node (node (lf 15369347237) (lf 1008913531129298998) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 11543101470) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1008911877164236864) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 936856480001851404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 792723698397610020) (lf 13221798021)) (node (lf 61026049810471) (lf 927825095786348568) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 116560716169300) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 950360688256548912) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113809185431691) (lf 13087408174) (lf 140749300006960) (lf 113809185431691)) (node (lf 105015777091751) (lf 138550948528252) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 123156845953120) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466033208) (lf 6493992579054663139336) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393353) (lf 138551552344094) (lf 1071986461069115452) (lf 12416393353)) (node (lf 1581121) (lf 1134990677302951960) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 8265096208204882935862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751841) (lf 936826793187459084) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1035920284480454790) (lf 12483166243) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 138546786975774) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 9298167932724164952142) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522863) (lf 1153002877996924942) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3441003) (lf 1153029267752779812) (lf 11208417415)) (node (lf 97318390276241) (lf 136349106503710) (lf 97318390276241) (lf 97318390276241)) (node (lf 1990867) (lf 1135020367070330958) (lf 1990867) (lf 1990867)) (node (lf 66528306159701) (lf 1098994319904112696) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936845489248256136) (lf 116557896908867) (lf 1153049059767681072) (lf 936845489248256136)) (node (lf 66524816023607) (lf 1008922874427998292) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608356753915930) (lf 123157785346094) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854497302006923448) (lf 8560054936911655288840) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10551960982613777399830) (lf 13087604848) (lf 8707908145663846449220) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 7600923333064909127704) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 927851486883987528) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 1062940778772611084) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160357) (lf 1008911876090257472) (lf 128105521160357) (lf 128105521160357)) (node (lf 614411) (lf 900825483422728222) (lf 614411) (lf 614411)) (node (lf 8255266859) (lf 936823494854443016) (lf 8255266859) (lf 8255266859)) (node (lf 3277113) (lf 792711603769704462) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8707745986390446866446) (lf 1204357)) (node (lf 129204227498123) (lf 1008919572671742019) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 11544100910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 936826794194632718) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110512261111941) (lf 3252619) (lf 8781713119864653971494) (lf 110512261111941)) (node (lf 12416606373) (lf 123156846215264) (lf 12416606373) (lf 12416606373)) (node (lf 974871) (lf 927841590339813430) (lf 974871) (lf 974871)) (node (lf 16712114389) (lf 1071986467847127148) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220741) (lf 102265521373208) (lf 8560226100085774745656) (lf 1220741)) (node (lf 105015911276715) (lf 83570400149528) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980386013) (lf 123152819290158) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 855758700152324104) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1466531) (lf 107215269134382) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 11544100894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8265042170506912530496) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 140749836845068) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 1153022669609173012) (lf 4630585349)) (node (lf 26941189349415) (lf 136350381572208) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 136350717116462) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503516619794991923246) (lf 950357389318963242) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13624270987) (lf 13086605347) (lf 7674647272159237783600) (lf 13624270987)) (node (lf 34638441930803) (lf 954863186225037366) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901717) (lf 954868685662224448) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 6124958618387998687240) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 100066497314846) (lf 936856480001851452) (lf 1253401)) (node (lf 21207416893) (lf 900814493675225112) (lf 21207416893) (lf 21207416893)) (node (lf 17248821465) (lf 8265006136212335362102) (lf 17248821465) (lf 17248821465)) (node (lf 16846282943) (lf 8707800026287440527368) (lf 16846282943) (lf 16846282943))) (node (node (lf 56628540203047) (lf 105565599039523) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 116559775957022) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1135012667536048192) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1044949469739221004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 8781442902787499622436) (lf 2617319431)) (node (lf 34637770711055) (lf 1116976280136253464) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329751240) (lf 138550948724860) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577312605488510795824) (lf 1062965522348212272) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113259362508934) (lf 12483584144) (lf 7674728336952530599984) (lf 113259362508934)) (node (lf 105015642841239) (lf 1008911879311720512) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 138550008840304) (lf 14564270233) (lf 14564270233)) (node (lf 141303956300009) (lf 7231862342004387381256) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269787) (lf 100066832859171) (lf 140753863868476) (lf 1269787)) (node (lf 35738222010417) (lf 8264961083723387158552) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 9150593966940080570422) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 140747420631052) (lf 3195139) (lf 3195139))) (node (node (lf 101716168335525) (lf 136351925076035) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 954863182198259742) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 9298167936022699835476) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309873) (lf 7231862345302922264590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209159) (lf 3162479) (lf 9002947946860493013028) (lf 40133852209159)) (node (lf 105564995944592) (lf 100066833596470) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135043605) (lf 123156577517664) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 129756532932668) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3422740499) (lf 123158389719136) (lf 1153055656837546032) (lf 3422740499)) (node (lf 1405189058732695606) (lf 123154966904928) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1810587) (lf 900825483422728238) (lf 1810587) (lf 1810587)) (node (lf 8389615723) (lf 7231916385199915925512) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253521) (lf 100067101401142) (lf 8781713136357328388164) (lf 1253521)) (node (lf 565315) (lf 9150449835259330035736) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1117002671233892424) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 828759092217905164) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289417) (lf 107215269527616) (lf 128104984289417) (lf 128104984289417)) (node (lf 5033730061) (lf 105560632983582) (lf 5033730061) (lf 5033730061)) (node (lf 16846266603) (lf 116009885581324) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 8707655914397899292686) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 8707800029585975410702) (lf 1204359)) (node (lf 8633913990596238000266) (lf 1008922871206674467) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 116559776645204) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307833233580) (lf 936830091924209684) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 7231916403891613597738) (lf 6198790635083801870468)) (node (lf 16443138213) (lf 100065222246446) (lf 16443138213) (lf 16443138213)) (node (lf 2023641) (lf 1116992774689718326) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 738665108095467528) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 864774695835664408) (lf 1153035866164822072) (lf 1237015)) (node (lf 138001528610987) (lf 92369177657368) (lf 138001528610987) (lf 138001528610987)) (node (lf 2072797) (lf 138546787516462) (lf 2072797) (lf 2072797)) (node (lf 141304224653533) (lf 1062924286098374664) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1315106069256880132) (lf 13087146030) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6912811079) (lf 105564391079966) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 7822347334334842257472) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 127550328635404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 8560226080294565445652) (lf 2483200005)) (node (lf 34637904994343) (lf 83572547633176) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965263) (lf 954863187835650102) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 950367284923760682) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 147335430619140) (lf 107212585435160) (lf 8560118009296671146032) (lf 147335430619140)) (node (lf 31339772698647) (lf 1135007171320184886) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288921) (lf 1135012670757371968) (lf 6510288921) (lf 6510288921)) (node (lf 2023607) (lf 7010402333927667777544) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252196339615170568) (lf 107215269134366) (lf 140750642249788) (lf 84628054252196339615170568)) (node (lf 35738356211743) (lf 1116987275789402136) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 7600959378354602573878) (lf 876645) (lf 876645)) (node (lf 140754267521214) (lf 8707908112678497615880) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 10847144912192639614982) (lf 109963646361672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 100059182383134) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 8265096218100487585864) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 140751447654412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 1044925280483246116) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 9664053278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159329702032) (lf 105564391473216) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913395) (lf 1062965522482430002) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059465) (lf 105562780491840) (lf 1153029268558086192) (lf 114908697059465)) (node (lf 135802505322663) (lf 927851484065415240) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 900819985864507438) (lf 761931) (lf 761931)) (node (lf 136905641107641) (lf 1153011673687425032) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269899) (lf 12483625123) (lf 8560226103384309628990) (lf 1269899)) (node (lf 1441187618913452080) (lf 900822190256619544) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 9298276005921082507318) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 936838887815544844) (lf 3260675) (lf 3260675))) (node (node (lf 97318121824393) (lf 138551552852092) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 105565599039518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425576) (lf 1135030259722092640) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227955) (lf 1153011674090078222) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188989884648439812) (lf 3408241) (lf 1153055656032239652) (lf 1188989884648439812)) (node (lf 1378164161762451490) (lf 113260973129806) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 134704738771141) (lf 1135043456814514296) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781798484) (lf 17180647484) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 136349106503715) (lf 936849882932019256) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 138548129792112) (lf 16711622839) (lf 16711622839)) (node (lf 2056395) (lf 1116998268757737518) (lf 2056395) (lf 2056395)) (node (lf 16980598971) (lf 8781442887394336833544) (lf 16980598971) (lf 16980598971))) (node (node (lf 1843345) (lf 105564659515427) (lf 9003056057440805912656) (lf 1843345)) (node (lf 1630403) (lf 9150485864056349065240) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1008922877246570580) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 936845484885409804) (lf 3244301) (lf 3244301))) (node (node (lf 8560081976655523119240) (lf 1135012667535654947) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315628101) (lf 1008916274136809502) (lf 7315628101) (lf 7315628101)) (node (lf 16040943819) (lf 14160461836) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 7674647253467540111374) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 1044913185855340558) (lf 90119)) (node (lf 1342097980609806346) (lf 1008916274136809539) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12249124497688330010636) (lf 116555749425182) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1941613) (lf 129756532932620) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325703) (lf 3424627) (lf 936839987327369254) (lf 92919001325703)) (node (lf 16308953267) (lf 11543904302) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 123156845821998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 1098994320709419076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039678052057092) (lf 138551552508028) (lf 8560145035292481929272) (lf 1243039678052057092)) (node (lf 12953526425) (lf 819738698689265688) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1117002666804314158) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 7231952413996934955016) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 123156845822019) (lf 1153052362060709992) (lf 303139)) (node (lf 6778691653) (lf 8265096191712208519192) (lf 6778691653) (lf 6778691653)) (node (lf 15638241445) (lf 1117015865373425760) (lf 15638241445) (lf 15638241445)) (node (lf 3211535) (lf 140749299908620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3440975) (lf 8781695092272004923406) (lf 1597579)) (node (lf 130304007577765) (lf 123156241973344) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 100066832859182) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856929871) (lf 950356289538883622) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1006739467) (lf 3219847) (lf 1071950177185005610) (lf 1006739467)) (node (lf 16443023509) (lf 123154966773806) (lf 16443023509) (lf 16443023509)) (node (lf 2023623) (lf 116560716202068) (lf 2023623) (lf 2023623)) (node (lf 8121147447) (lf 882780298318807048) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175943) (lf 1008889885857701912) (lf 1153052358839484472) (lf 3691175943)) (node (lf 1126004372998078618) (lf 1008898685709058072) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738600517712) (lf 1008908583326974006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153060609204256988) (lf 8707718961494147710984) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 11342749829) (lf 864791188308672547) (lf 11342749829) (lf 11342749829)) (node (lf 13893181639) (lf 11275206686) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 954868681635692608) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 936853181466918924) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 1153055654958497812) (lf 13221568645)) (node (lf 61026184060943) (lf 102264783110168) (lf 61026184060943) (lf 61026184060943)) (node (lf 7584096337) (lf 105565599891520) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 1098994318964588586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 43432789794823) (lf 11544060048) (lf 1044931877553012784) (lf 43432789794823)) (node (lf 93696104703966975552176150) (lf 123157785739360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 116559776186452) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 1152999579059339272) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876937) (lf 123158389325854) (lf 1062977062656868412) (lf 10268876937)) (node (lf 12953575607) (lf 900803493190025240) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 8265069186607118663734) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 738668406630367244) (lf 17249050817) (lf 17249050817))) (node (node (lf 127005875298439) (lf 123157785895008) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 123151745138718) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757368004680) (lf 8265096221399022469198) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260715) (lf 140753461166092) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 8707718976887310499876) (lf 10134610055)) (node (lf 167133284016174) (lf 116557896908830) (lf 167133284016174) (lf 167133284016174)) (node (lf 679955) (lf 109962437984328) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 950373882933149752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026940553) (lf 113262785069134) (lf 1153035865627951152) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1008919575893114958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 105565599039534) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812360888) (lf 6789167505832317108232) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1810581) (lf 123156577386531) (lf 8707800059272789360708) (lf 1810581)) (node (lf 17248559295) (lf 1116994972370796568) (lf 17248559295) (lf 17248559295)) (node (lf 1990819) (lf 105565599432768) (lf 1990819) (lf 1990819)) (node (lf 3449251) (lf 91263491948556) (lf 3449251) (lf 3449251))) (node (node (lf 97318121808009) (lf 954868679756480547) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 12483166238) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 950352988990685192) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 6494019603950962294798) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7231979438893234110478) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 1135017070347386952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 1135030259721961502) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 950357387439915022) (lf 8389533805) (lf 8389533805))) (node (node (lf 110510650499205) (lf 3277173) (lf 1153029267886997542) (lf 110510650499205)) (node (lf 133603213631667) (lf 109962706681928) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 102266796605494) (lf 729111) (lf 729111)) (node (lf 139104933028053) (lf 1098994321514725456) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408787) (lf 94568939978776) (lf 8781532985775163473976) (lf 14295408787)) (node (lf 16711622809) (lf 927825091356770328) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 1008922871206674478) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 8781478916191355863048) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351843) (lf 107214597963822) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404162) (lf 9298167903037351002136) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 1135043458022473848) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 936849882931986444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3293521) (lf 7674593213570546450452) (lf 872488965)) (node (lf 129754184655018) (lf 1117015865977405536) (lf 129754184655018) (lf 129754184655018)) (node (lf 936862535504150670) (lf 116559507521582) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856700463) (lf 950373881725190182) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2885804043) (lf 3506557) (lf 8560226092389193351210) (lf 2885804043)) (node (lf 134152365310100) (lf 102266796376118) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777753) (lf 138550948757628) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 1071931485486940168) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 11275624478) (lf 1044939574134423612) (lf 12282159251)) (node (lf 173731159212093) (lf 819749700382408728) (lf 173731159212093) (lf 173731159212093)) (node (lf 1585320401457315920) (lf 7379562420672666271798) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249001663) (lf 8781532959386884407304) (lf 17249001663) (lf 17249001663))) (node (node (lf 8412490009117514285188) (lf 1135007169977434147) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 100067101294622) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 9150593972437638709312) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1071964470836232204) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882795696851320965) (lf 3490145) (lf 7231916400593078714404) (lf 882795696851320965)) (node (lf 34637770743823) (lf 954846693550620696) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858284177) (lf 123157785935968) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 116010288382000) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113809185431687) (lf 100065222352950) (lf 7231979457584931782704) (lf 113809185431687)) (node (lf 105015777091735) (lf 900825488254632000) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 1117015864433901664) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543862660726840) (lf 6789140484234552836104) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563877001) (lf 11544101027) (lf 1099008059235991612) (lf 14563877001)) (node (lf 35738356260921) (lf 837769596450029592) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892581) (lf 954863184077553718) (lf 1892581) (lf 1892581)) (node (lf 1157563659344150720) (lf 1071934784021839884) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 8486322021408760414342) (lf 12483166275) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 102266795638814) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1117005965339525198) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178801) (lf 6125057700878335901710) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3457387) (lf 8560226089090658467876) (lf 13356032135)) (node (lf 106114751766673) (lf 138548129792030) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1008922876038611028) (lf 1728659) (lf 1728659)) (node (lf 68727329415253) (lf 140751649833016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 116561319952468) (lf 8781713125362212110384) (lf 1204243)) (node (lf 66524279136281) (lf 116557897138260) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810643) (lf 12483166254) (lf 1810643) (lf 1810643)) (node (lf 9445854496202495295672) (lf 6789194527430081380360) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10551960982613777399822) (lf 138551552704636) (lf 8781695121958818873412) (lf 10551960982613777399822)) (node (lf 17248559281) (lf 7822284261949826400280) (lf 17248559281) (lf 17248559281)) (node (lf 7852597349) (lf 954873084648259656) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 140748628738060) (lf 3178761) (lf 3178761))) (node (node (lf 128104447385737) (lf 1008913531800387648) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 927847081589604382) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 950373879711924232) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 7231916388498450808846) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8781532962685419290638) (lf 1335429)) (node (lf 837764100167843978) (lf 1008919579315667022) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465358) (lf 100067102228534) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1062965520066510862) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110511187435657) (lf 3277175) (lf 1153051258119880742) (lf 110511187435657)) (node (lf 12416606357) (lf 11543904368) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038938879508502) (lf 954863188104085558) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 1099008065611399276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 107214867202072) (lf 8707800052675719594040) (lf 14295408773)) (node (lf 105015911276699) (lf 1116976278524903448) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843421) (lf 1117015860944044078) (lf 1843421) (lf 1843421)) (node (lf 14020088509751603462204) (lf 882780298319200264) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351717) (lf 109964249595950) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 11274666014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 900825486107148352) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 104457765879820) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 936830091722719252) (lf 1409392645)) (node (lf 34637904994347) (lf 136352529055856) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 138549740404782) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 950360687853895722) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 83572547674136) (lf 7010591507102250238000) (lf 11476885643)) (node (lf 31339772796967) (lf 1008906381753581622) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 1008911881190768704) (lf 5973385241) (lf 5973385241)) (node (lf 2023667) (lf 6493893499862860808200) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 107214597963806) (lf 1044942872669356092) (lf 31337759285257)) (node (lf 173731159212093) (lf 954857689203769368) (lf 173731159212093) (lf 173731159212093)) (node (lf 17248821457) (lf 864791191529979958) (lf 17248821457) (lf 17248821457)) (node (lf 16577847487) (lf 8781587002582412951560) (lf 16577847487) (lf 16577847487))) (node (node (lf 10846928735012479320070) (lf 105565599850560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 123156845821982) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 9298276011418640646208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 1062963868517138444) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 7674674287159932289060) (lf 4764803079)) (node (lf 61027123585063) (lf 1134990678645768216) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912791167120) (lf 927847087629516864) (lf 114912791167120) (lf 114912791167120)) (node (lf 13577312605488242360368) (lf 1098994319367241776) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113259295359110) (lf 12483428419) (lf 8560172052492199690288) (lf 113259295359110)) (node (lf 100617327796375) (lf 105562780860480) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711884953) (lf 1135043457082949752) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283625) (lf 7674584199774221926408) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080595987) (lf 100066832965686) (lf 7674728344649111994430) (lf 2080595987)) (node (lf 1441187619047702584) (lf 819738702581776408) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 9298167919530025418806) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 747687700647411724) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 136352529596536) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013001) (lf 1008906378532012062) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474212521) (lf 1117009263874408532) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326257) (lf 7674584203072756809742) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 1153035864822644772) (lf 40133852209157)) (node (lf 105564995911824) (lf 12483625104) (lf 105564995911824) (lf 105564995911824)) (node (lf 102762974726248130400632900) (lf 1117015864165466208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300565) (lf 130856044576828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3422773267) (lf 9664593955) (lf 140749434224690) (lf 3422773267)) (node (lf 12953526455) (lf 1117015862554853472) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 954868679756480558) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 7674638242969750470664) (lf 2072827) (lf 2072827))) (node (node (lf 1581209) (lf 12483657763) (lf 1153051260133146692) (lf 1581209)) (node (lf 581699) (lf 9298023787849274884120) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1135017069743407176) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 96761050169356) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160329) (lf 1116998268757737507) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315529797) (lf 1116998268757737502) (lf 7315529797) (lf 7315529797)) (node (lf 15906726091) (lf 116010288283660) (lf 15906726091) (lf 15906726091)) (node (lf 3309885) (lf 8781442890692871716878) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 8781587005880947834894) (lf 1335431)) (node (lf 1053944578863022218) (lf 1008922871206674499) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 123156846411872) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371817644) (lf 950352990869733412) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7674638261661448142890) (lf 7379382255801213173892)) (node (lf 16443138197) (lf 12483428398) (lf 16443138197) (lf 16443138197)) (node (lf 1777815) (lf 1135007173199233078) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618513108) (lf 792708304429219848) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2080579607) (lf 927831143637172248) (lf 8781695115361749106744) (lf 2080579607)) (node (lf 102816351084699) (lf 819747501359153176) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1135043453861691438) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 140746615652360) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1315106069256880132) (lf 136347495456814) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4899528711) (lf 109962437656606) (lf 4899528711) (lf 4899528711)) (node (lf 7449927751) (lf 927847083871420480) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 129749620326412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8781587009179482718228) (lf 4630683653)) (node (lf 26941189316623) (lf 92369178460184) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 1008906383364194358) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 950373881993625642) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 10939924510) (lf 8781478938181588418608) (lf 1171471)) (node (lf 65424767508519) (lf 105565599694912) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 1008916279237279816) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 7231763262812585050120) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 109964249595934) (lf 1044949469739221052) (lf 10330573028832560988168)) (node (lf 35738356146207) (lf 1135001674298916888) (lf 35738356146207) (lf 35738356146207)) (node (lf 942181) (lf 8265042165009354391606) (lf 942181) (lf 942181)) (node (lf 140753999085758) (lf 8781695088973470040072) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 88859811120685952352403462) (lf 109964250529864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 12482625566) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 9150593976835685220424) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309863) (lf 1062977062656868364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 1062939679261163556) (lf 9597689991)) (node (lf 1450033) (lf 100065222246430) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1116998271979421760) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1071972721737187378) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879456911) (lf 107215269789760) (lf 8560226095687728234544) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 1008916277358231624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 954863182198259758) (lf 1007709) (lf 1007709)) (node (lf 141303956185305) (lf 6494001586253917896712) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1532059) (lf 12483625027) (lf 8707800055974254477374) (lf 1532059)) (node (lf 106115691389105) (lf 927843788020891672) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 900825491073204288) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1044925280483049484) (lf 3285391) (lf 3285391))) (node (node (lf 128104984289447) (lf 900825483422728227) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 109963645616158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 9298276029010826690656) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277107) (lf 6494001589552452780046) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188989885655097350) (lf 3457393) (lf 765703200144965670) (lf 1188989885655097350)) (node (lf 11289920813158002606098) (lf 123156577779808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 100067101294638) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250566740) (lf 1044951124778221630) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1220629) (lf 136349106503747) (lf 1044936275599523896) (lf 1220629)) (node (lf 101717107875993) (lf 1135043455203901560) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 1135012667535654958) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 1153018270757289992) (lf 2056435) (lf 2056435))) (node (node (lf 1843393) (lf 105564660326464) (lf 1153049061915164752) (lf 1843393)) (node (lf 1663171) (lf 9298059816646293913624) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 116560715710548) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 1044931877552914444) (lf 3260685) (lf 3260685))) (node (node (lf 8560118005452542083208) (lf 1135012667535679552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241689613) (lf 109958679560222) (lf 6241689613) (lf 6241689613)) (node (lf 16040943787) (lf 116011227922444) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 7010591488410552565774) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 1062927584633257998) (lf 155655)) (node (lf 1342130966160039970) (lf 109958679560227) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 12249124504285802479628) (lf 1117009263874179102) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727060930667) (lf 134154579509260) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110511187370119) (lf 3178869) (lf 1062940778772791334) (lf 110511187370119)) (node (lf 12550824083) (lf 100067102031926) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 11543642158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 140751649931332) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243039678253408260) (lf 89620398456856) (lf 8707718987882426777656) (lf 1243039678253408260)) (node (lf 16711688377) (lf 102264782176280) (lf 16711688377) (lf 16711688377)) (node (lf 794717) (lf 1008919572671741998) (lf 794717) (lf 794717)) (node (lf 2072701) (lf 7674674271766769500168) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 11543642179) (lf 1153052362329145452) (lf 319523)) (node (lf 5704818693) (lf 9150539907251877609496) (lf 5704818693) (lf 5704818693)) (node (lf 16443613413) (lf 1135030263882940512) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 97860561813516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1153049057485979662) (lf 1597587)) (node (lf 96768634470564) (lf 123158389456992) (lf 96768634470564) (lf 96768634470564)) (node (lf 131405532717199) (lf 12483625006) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929839) (lf 950360687585460262) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812045835) (lf 3391869) (lf 140748897353770) (lf 1812045835)) (node (lf 101167016476820) (lf 9664593966) (lf 101167016476820) (lf 101167016476820)) (node (lf 1630359) (lf 123157785968736) (lf 1630359) (lf 1630359)) (node (lf 7986896951) (lf 936823494652559368) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 1008913529116033048) (lf 1153055657374416952) (lf 10268893331)) (node (lf 1126004372998013082) (lf 92369178198040) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600517712) (lf 102266796113974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249034479) (lf 7674728314962298044424) (lf 17249034479) (lf 17249034479))) (node (node (lf 15369314469) (lf 864791188510081078) (lf 15369314469) (lf 15369314469)) (node (lf 15503794375) (lf 136350717116446) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 9150539929242110165056) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 1062953972912341004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 7231871364596804927524) (lf 11074183301)) (node (lf 34637770743847) (lf 864774701003046936) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192777) (lf 109963646402632) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 140751649718314) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43433863667727) (lf 13087637648) (lf 1062946276330930224) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 12483428464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 1117009267364134996) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 7674512142180183867400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 13087146014) (lf 1071984262045827132) (lf 12416393365)) (node (lf 12819325111) (lf 1008889885857529880) (lf 12819325111) (lf 12819325111)) (node (lf 942147) (lf 9150512902146787754038) (lf 942147) (lf 942147)) (node (lf 17249018081) (lf 747675606019325964) (lf 17249018081) (lf 17249018081))) (node (node (lf 819747502366670982) (lf 123157785346115) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877768) (lf 7516569630) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196226605860044872) (lf 954876378217087054) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309867) (lf 140753863868428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 7674728330355460833316) (lf 11208351879)) (node (lf 167133284139057) (lf 123154966773790) (lf 167133284139057) (lf 167133284139057)) (node (lf 1745107) (lf 1117002670025932872) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1062965522885083192) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559497) (lf 116557896908835) (lf 8707908134668730171440) (lf 114910844559497)) (node (lf 1515577) (lf 113259362254926) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 109963645616174) (lf 614427) (lf 614427)) (node (lf 9445854497302812229816) (lf 7231889363602151653384) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14765211796) (lf 123156577386563) (lf 8781587035567761784900) (lf 14765211796)) (node (lf 12953526449) (lf 1135009370880311320) (lf 12953526449) (lf 12953526449)) (node (lf 8929278100447367282850) (lf 1116998273187381312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 855775192826560524) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289445) (lf 954870336271843392) (lf 128104984289445) (lf 128104984289445)) (node (lf 647243) (lf 136351925075998) (lf 647243) (lf 647243)) (node (lf 7315742763) (lf 950360685572194312) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 765690006005432334) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 7674701296663068655630) (lf 1106053)) (node (lf 102815948431499) (lf 954876383787122766) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 136347495825438) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501029) (lf 116008006680590) (lf 8389501029) (lf 8389501029))) (node (node (lf 92919001325701) (lf 3309941) (lf 8707800042780114944038) (lf 92919001325701)) (node (lf 133603213598867) (lf 113261241565262) (lf 133603213598867) (lf 133603213598867)) (node (lf 974919) (lf 864791195556511798) (lf 974919) (lf 974919)) (node (lf 16980582645) (lf 1062977069569114216) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253525) (lf 107213927677976) (lf 9002893914660080746552) (lf 1253525)) (node (lf 136901614182553) (lf 954846689523646488) (lf 136901614182553) (lf 136901614182553)) (node (lf 1024093) (lf 116555749425198) (lf 1024093) (lf 1024093)) (node (lf 14020088513050675347516) (lf 9002839845076273135624) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368227) (lf 12482797614) (lf 1368227) (lf 1368227)) (node (lf 954873085387358340) (lf 1116976278525575192) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 7600959383852160712768) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 1062950674377408524) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7674638249566820237332) (lf 1409359877)) (node (lf 129753983303844) (lf 1135030259721961507) (lf 129753983303844) (lf 129753983303844)) (node (lf 1071971074416656526) (lf 123156577386542) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13503521126143666995246) (lf 1062965521677123622) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10403045515) (lf 3539325) (lf 1153035865225297962) (lf 10403045515)) (node (lf 134152767963284) (lf 864791193677463606) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510288981) (lf 900825490133680192) (lf 6510288981) (lf 6510288981)) (node (lf 2040055) (lf 140746615259144) (lf 2040055) (lf 2040055))) (node (node (lf 12282159239) (lf 13087604766) (lf 1062953972912341052) (lf 12282159239)) (node (lf 173731159212093) (lf 102266125352984) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101305041) (lf 7600923349557583544374) (lf 15101305041) (lf 15101305041)) (node (lf 17248936127) (lf 1153029265873731592) (lf 17248936127) (lf 17248936127))) (node (node (lf 1368103) (lf 1135007169977540662) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 12483657758) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9298167925027583557696) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1098986069003108364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7674638258362913259556) (lf 1105927)) (node (lf 61027123585067) (lf 1008889889079164952) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573265) (lf 12483625072) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 950367285326413872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79174434898054) (lf 107214598701110) (lf 8560145030894435418160) (lf 79174434898054)) (node (lf 135802505339063) (lf 927847086018904128) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272217) (lf 1135030262943416416) (lf 15101272217) (lf 15101272217)) (node (lf 13872496542763149099064) (lf 738665109706276872) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 11274838062) (lf 140753326932028) (lf 14564139161)) (node (lf 35738356260913) (lf 7084369463003828371480) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925349) (lf 9298113876334496874550) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 792714901499052044) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981061849222) (lf 13087752304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 864791188308672542) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1008922872280514644) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211569) (lf 6493992582353198022670) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 8707800041680603316260) (lf 7305658333200028598407)) (node (lf 105564995944616) (lf 11544101008) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 116559507750996) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 116011630624828) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 123156242235488) (lf 1153051258790969392) (lf 1812111379)) (node (lf 66524816023577) (lf 1117009265485086804) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810635) (lf 136351925076014) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 792708305234821128) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 11543273518) (lf 9003056050843736145988) (lf 10551960982613777367054)) (node (lf 1153027620231119024) (lf 8265006119719660945432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 1008916280176803912) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 792726996127137804) (lf 3211529) (lf 3211529))) (node (node (lf 101716705222793) (lf 105560632983587) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893197963) (lf 954868679756480542) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133265261412394) (lf 936823495659749384) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195197) (lf 7674638246268285353998) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1153029266276384782) (lf 1597573)) (node (lf 1053944578930204834) (lf 1117005970372755534) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644900102929432590) (lf 12483657896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 140751649488910) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 110512261177481) (lf 3375481) (lf 6789194546121779052586) (lf 110512261177481)) (node (lf 16443187379) (lf 136350985748600) (lf 16443187379) (lf 16443187379)) (node (lf 1777875) (lf 1008906383632629814) (lf 1777875) (lf 1777875)) (node (lf 16980549861) (lf 140753327775852) (lf 16980549861) (lf 16980549861))) (node (node (lf 1745045) (lf 864774695634100248) (lf 8781587028970692018232) (lf 1745045)) (node (lf 138001528610995) (lf 1134990677302820888) (lf 138001528610995) (lf 138001528610995)) (node (lf 16980353237) (lf 1135030259721961518) (lf 16980353237) (lf 16980353237)) (node (lf 141304224768237) (lf 936823494652952584) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 160531180961796) (lf 116561319460910) (lf 160531180961796) (lf 160531180961796)) (node (lf 1630279) (lf 100066832859166) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 9150485886046581620800) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 107756703416332) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1062930883168141332) (lf 2483134469)) (node (lf 26941189349391) (lf 138551552344176) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 102266796572726) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 116009885728810) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 89620399390744) (lf 7231952435987167510576) (lf 13624500363)) (node (lf 34638441930791) (lf 100065222721590) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 105564659908672) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 6789041405042750504968) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 12483584030) (lf 1062957271447273532) (lf 10330573011789929414664)) (node (lf 1564735) (lf 1008900884732313624) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 9150449851752004452406) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 140754267586798) (lf 9002947931467330224136) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 10847144912193109418018) (lf 105565599064128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 11543642142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8265069196502723313736) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1071971067906097164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3260771) (lf 9002839860469435924516) (lf 2617368583)) (node (lf 61026049777679) (lf 11275468830) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329751184) (lf 954868685393788992) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577312604388730732592) (lf 950360688390766642) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731956873) (lf 13087752336) (lf 8707746005082144538672) (lf 9731956873)) (node (lf 135801968418983) (lf 1116998270368809024) (lf 135801968418983) (lf 135801968418983)) (node (lf 9150593986187708924056) (lf 102266795638830) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956283577) (lf 8707601867903835865096) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2080595979) (lf 107214598897718) (lf 8560172060188781084734) (lf 2080595979)) (node (lf 1441187619047702576) (lf 9297978751853001097240) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1116992771199991862) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 792723697592205324) (lf 3227907) (lf 3227907))) (node (node (lf 128104447402149) (lf 138550948364323) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 100063074762782) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 9298276022413756923988) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162419) (lf 8707601871202370748430) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188963496369373188) (lf 3342703) (lf 8781713118765142343716) (lf 1188963496369373188)) (node (lf 1466419) (lf 105564391735360) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1135030262674980960) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250681444) (lf 17180549180) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 9664593987) (lf 8707908135768241799218) (lf 10134659219)) (node (lf 12416639145) (lf 1135030261064368224) (lf 12416639145) (lf 12416639145)) (node (lf 2056403) (lf 1008911876090232878) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 8560081958509419560968) (lf 16980599027) (lf 16980599027))) (node (node (lf 1843353) (lf 12483657891) (lf 1153052359644790852) (lf 1843353)) (node (lf 614467) (lf 7600959361861928157208) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 113262180827214) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 855780690384781324) (lf 3178765) (lf 3178765))) (node (node (lf 6789194545579406164104) (lf 1116998268757762112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436383245) (lf 1135012667535654942) (lf 5436383245) (lf 5436383245)) (node (lf 15906726059) (lf 116010422517772) (lf 15906726059) (lf 15906726059)) (node (lf 3326269) (lf 1153018271159943182) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 9002947934765865107470) (lf 1597575)) (node (lf 97318390292645) (lf 116555749425219) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 11544100976) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 950363985986175012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7379454313395251101828) (lf 3506553) (lf 8560081977201117233194) (lf 7379454313395251101828)) (node (lf 12416491669) (lf 105562780467246) (lf 12416491669) (lf 12416491669)) (node (lf 1728711) (lf 105565599924288) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 828737101985054728) (lf 2023543) (lf 2023543))) (node (node (lf 1677910023) (lf 927848735823216664) (lf 1153049060304551992) (lf 1677910023)) (node (lf 138001260109995) (lf 102265856917528) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 864793395250855990) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 7231979435594699227144) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11611218085) (lf 136352529055790) (lf 11611218085) (lf 11611218085)) (node (lf 6912860231) (lf 113260972589086) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 9150512907644345892928) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 130849266171916) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 9002947938064399990804) (lf 4630814725)) (node (lf 61026184060967) (lf 94568201715736) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192783) (lf 100066833334326) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 1044951123436044330) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 25840603750411) (lf 9664225310) (lf 1153022671488221232) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 109963646206024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 109962706419784) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 7674485120582419595272) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 113262784528414) (lf 1062963868517138492) (lf 10268893333)) (node (lf 34638307647519) (lf 819738698689396760) (lf 34638307647519) (lf 34638307647519)) (node (lf 827427) (lf 900819988549009462) (lf 827427) (lf 827427)) (node (lf 137455464202430) (lf 8781713103371979554824) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 100616656707719) (lf 113262785413198) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 105557411610654) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 9298167929425630068808) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 140753058463756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 140748494700580) (lf 10134560903)) (node (lf 62126769446959) (lf 12483428382) (lf 62126769446959) (lf 62126769446959)) (node (lf 696403) (lf 1135012670488936512) (lf 696403) (lf 696403)) (node (lf 111830139851395719213236274) (lf 1098994319501459506) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14026940559) (lf 109962102702152) (lf 8707800048277673082928) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 109960827371592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1008906378532012078) (lf 761883) (lf 761883)) (node (lf 141303956185273) (lf 6789149491433807593480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 13087752360) (lf 1153035866567475262) (lf 12550627475)) (node (lf 12953575609) (lf 954865385785163800) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 927847088837476416) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1062939679260966924) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335497) (lf 900825483422752832) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 113262180548638) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129196200) (lf 1135043453861691504) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3309875) (lf 7010510423617259749390) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188989885655097348) (lf 3482023) (lf 7231916401692590342182) (lf 1188989885655097348)) (node (lf 1378164161560985618) (lf 11275468912) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406084) (lf 12483657774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 950373883738456132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46730922074131) (lf 136352529252472) (lf 1062950674377441336) (lf 46730922074131)) (node (lf 136901614297257) (lf 92369177526296) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056347) (lf 927851479636181038) (lf 2056347) (lf 2056347)) (node (lf 2056427) (lf 7674647250169005228040) (lf 2056427) (lf 2056427))) (node (node (lf 12953264273) (lf 105564659540032) (lf 1153051260938453072) (lf 12953264273)) (node (lf 1613893) (lf 8265069170114444247064) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1117009268303659092) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 1062946276330831884) (lf 3293453) (lf 3293453))) (node (node (lf 8560118009301034123400) (lf 1135014321366990912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7315431437) (lf 1008919572671741982) (lf 7315431437) (lf 7315431437)) (node (lf 16846250155) (lf 116011630624780) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 7231952417295469838350) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p33202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cd413c87d90eaa1ee40db83e304ae013c75f802901f6129c21580d485773ccc02592011d4d09be770821b1e6e3ce42c7818723ea47b478383630e3218642f185f10bee3cd4774859f0496481475f80ad00ae08243e087550f7206f415a829b1dfd086e77091f523da3c1c10d82b71e420aec79881e71e720d8c13742bba3ea47b478382b71e423c5c0c3859b05761c1c3858f331e72162c1b186190bc617c42fb8f351dd2092c9028ebf015a47743dc87550f82082215dd1f523da3c1c2cd86c50ada480c76388630b8a0ebc907867d110e1d443db91f523da3c1c362856d0b36218c2e283af057a0aec24283fb1e4d12161bc804b0b220e421fdd2031d8e0ebc90791f523da3c1c36286671bde37ac6f6837f077a0ec424a883710721dac3b28845104a121466386331e660fec2928cc91e721d2c661463390e6166c6f7858b0c36178c2f885f71e6a3ba45d391dd0c660f9c2094cc7a3ea331a242c487090a140c28b8511098e149c6ee52139e7248463978f34a41f11bc2398f2724170de402585910725218e8fa91ed1e0e1b142b692031d8e217c3aa88890cfa11bc2398f2710170de402587938b220e52138c3132341086e770818724063b1c8fa91ed1e0e086c0f38f310ada1b142cd827108de11cc7938379009616441c983af0b8a217443187510eba1edc3f583e300ae482c75f42719dc2086c0f38f310b3647d48f68f070d8a15b49018ec704e23c9c1bc804b0b221e4c2e283af07211e4e0c3885d10be1d443aa87b70f1a0f8c0008007020909c69018ec7007a0dfc1b9821b03ce3cc42cd91f523da3c1c362856d030e09c43a887b7036e0f8c02b8ebf24161fa43aa880b11120e243c9867ca4173c1c179834b24091e4e8fa87070f263ccc3858f168f27162c30c85f10bee2e9a138c56d10ba221c2e0867d0c1a1c1c3c9421ba4063b1c8fa91ed1e0e47a4793857908e6086c79886c50b36482c33e870704e21edc3a8885d0b8218343c9c61d1e6509c60c383e300ae3afc06e82708ec31d843c9520b91121d543f482f3069609ba310c58b23ea188210dd1f523d216148f9821b0c431c1c31051f39d4e20268f98f26843747d48f48f2724063b1c239858510123bfc0c681ad1d4e3ce40088579030e086c77480a90c36155c2f185f10bb63cd435f824b0cfa0824443831d91461efa10dc5f70c32086c38d831d02cd20260c392031d8e47d48f68f0701e2197415a827d0fae1d444048887241647a479383730af200f423986790712483635f86c5075e177c798520ba3ea47b478382b5030e19749018ec701e209f43ec87550f721f5c3a887e703ce3cc436283e305e6015c1a58ebf240b03741395203a3ea47b4783818d008e4814799858b035a07440f38299054a3b847988eff1e6e061c2cd82b50ada197490187070c3217c42fb8f351dd2092c0db827b24131ee445287d8a40f062c003804f04fa0ac40e652038cba062c8fa91ed24063c1a902cea723ea47b47838299054a3c5c77f8f370e16062c32e8573240247a4901c1d103ce3b8479882b50d8a19dc44387510f6e1f5c1f1800704f948061ff8f26a3ff072c8fcc019043147de8d98166a3eb47d47938591044a3ccc78b8ea7043e3ba40d480a90bce47dc76391f91dfe0a6c6f691fe8eff210c3bf51ff86f20e441ca91fd898a47ee28c8482a3f300d41bc80a9031203c410587bf0ea21e2c082846f072947de2f38189053e0a641528f071dfe3cdc2b9870b0cba082c3df87c30ea21d643f688870fb60cb433b82eb04f547d6753822523e70ffc79951f1912620328f6c1e323d23c9c8f6802b008e3b1c14982a11dfe3cdc0c580f10cba11cc8f7c10523d61e2a8f6c1e323d23c9c0c681ad053e0a4c15085690b163b1c77f8f371e2e3ccc078847303161974385867b110e47ae3a887d704fd47a60c6804b0b2206b28f3c0a91d4d479644987aea3c715dc01d819c90ab1d6442a854aa3c33afc79a80b123bf17f410c461d8c3a153c31051dd8312015c12481b881a722c43d040d181a200640694f3b9e76110c21b8ae69e772b7c21d8ada9e530bac1778b1c9d533ca479d83ff1d51476e029859b037147662ec81e70afe08ba8ebc1a902260aba8eac0b70a01474e33085810d39474624b80af016614028e7c15b02cd473605885f70439472e1ac889b113a1ffa8e4c5330a621cdc27d842a8bc317845ce481990fe2062796cee11dea08cc7744ba7974e092c79a83b91e592e9e77483b91dcd17865d385bf1749177e2f0854d0bbd471e2fe8638a38b0c4c148855d0439470e2ae8216a38317fc10c51bf865246f638287030acd0f8e2cd81ba87bb0f8c24c83dca3770de423e858d072946e62fd85f90a0146de1f685010bf210ca8dac4d302a146ce0ac815b005146c642385c9915220ba2e3c5c90a72171a414c8a9108d1cc625587310a011d9e3b38828a35f132c22591a7235613bc8d6c72f0a6d46ae22591a9874a10c28d3c3a5089610b28d2c7010e75468e37d8722a34317f410e519f8f4222c43cb4323842a08640ae85ff0c021402190c32309fe0c82318c5950bd218c28cec6130c2a159a8cdc4c105da1b2a8ccc33b2329465e28e84af0a0a14a28cac12302d5464e79a8f330c7e3bd28c8c4bb0a49463e0c4824f040d46360c2819aa317462c01b80311d49462e7ac802d1da5) (ReplayFast.packedGroup 6 0x1f5c10d8ef5031a085410c85fd1e6a08fc640834118f918863eb80091e0e086c77a818d0c421d443db87651dc2061c11d82b7036e06d42cf805723c11d963b280b10fb91d963eb821b1dea06344438765190d221e15d81d71e621f5c10d8ef5031a19241f18f3290bf019c10c8557039d1f763eb821b1dea03ac75f824115091d9612187648c431f34310821b1dea02c475f87d984820982310c7ed0f9a086c77a87d90c4217f479a91930486098a310c7d70c411f6615d81a70fae17dc30c8707065a3c5a3ebc19f05751d760af83248ea71edc45187cd04c115ce3a9800c801315cc00487558576074c770818705420a7c79b8ec70cba03c413f40098576074c770821b1dea0634004823d047e3afc79a80b10bfa067c10c400980120a8479b40098576074c77087d90eaa1ee40c381eb1e62166c0dc80571d7e02c400487dd0eba215c3eb87510fda06342b6865d0a96178c10c82231e2e1e7e799871d8e160cca310c18d043114fe44488a510bd0aee3108f3705763c1c38e853f008e3b1c3108f3700963c9c239802b05763c1c1498eff031603c48f7479391461f5a3b4c34f06551d8609e87258ed21e7a29fc6211e6e0aec783853f0e3b19742b9453f85763c1c29f857385263bfa29fc53f1d8e062c07891eb0ae51b4e33d81050ec2223a2b9c6211e6e3c5c3698f330e1615cc29f8ec7110e19ec23784731e4e0de43c946d38a7e3b1c15d8f070c423cdc0c6858b035a088c1498ee9241e3bfc0c4865d01e209fc66387db11261f0a29fc2bb053e3c1a29ec71d09e21c9215dc6211e6e06346f68ea723e6162c15d853b0a7a14fc2b685791e623c9c8f482231dd2483c05482090f7e1f0c3a887590eee1f6c9168ec705323bfc13d8f3905620ad43698ee0a45b3a9c054921d806a02ea15dd21d05761c1c8f981a90c391b4e2d581cd0bb601ac03686dd0da612aa90ecea723e648741118ee90312483c78b821b1dea0d4c15e522b8f7e1d44902522188de11cc90fc3951e4d203679c85e924210aee8f9858b1d4e086c77a8f1706a6188479b82bb101a487411182991dd2483c763818901520cd43f687f10ea21d643df888b0412151433d846f08e63c9c906c3790729203610d8ef51e2e0d4c3108f370056012c0238f271d8e0dcc23983350fe21d64406888b0712483433e42bb85ce188477f82bb243a011c15542bb831647cc10d8ef51e2e0d4c1118ee9241e0aea8f9d1f300960de410d8ef51e2e0d4c3108f371e661c2c91081ab0ae60e54242846f098a48ac14c8eff0cba487c33d522b9bda47ea914c6fd0cc9489e2d285dca44b16942ed480f901e488e43a888ca44347a48f942bb998e0aec196521f91161d643f88334a43b086c77a818d035a16142c58f311e66192460f46218c423c5a90dc7550f9e098a90cc0670395485e3bc9215914a1f3a8ffcf351d7e02c48d04621a42a1884753821b0b1e088c8ff8ef5031a0a94150829b1d8e3c1c77f803506a6062c078832b0fda1fbc3f887510eaa1d643eb885f0f1e09bc13f810305620ad429e854305da3b842e081c90b563cc2310d2150b1e086c77a818d035a0a94150829b1d8e3c1c77f835303160cac3f687510c421f5c77082b504dd48569078ee90312086c77a8f17198e1efc15087511e0e1fb41a9832aa41f3ba410d8ef51e5a08dc90780671d7d483e774821b1dea06347968239039616bc79a52058eee02ea438c76310e1480e45187b6a3ff3ccc77a864923263cc479c91f58b4a1b542ed47bb8eb21eea42dc54b0ec6216a8f6c72f1e71479e30b91c18be637be2fa85009bd71edc45187cc838b159c01481c50ace00a435e8cc9825e0b92663cea70ed702a4102432f8f720ace45287c0843747d410d8ba71dd207441598f21031a0cbc0d6800f039616bc79a85e9038e0b4477f8ea701520ac43b592031d8e09bc3ed87590f86082a159c21b0ed60aca197c21b03a215340c681c90562480c763858f1e6e47d410d81d123d216141ee920f23da3c1c79886c50ad21dac1598f2105a20cba5d3c1d1031a18840d6854d0a9e47fa3b5c1d123ea06340c4818b1dd23bfc31081ad0a9a153c0e48281042d188600780110396155c10c432f9dfe197413786790fae228c44342b3a4063b1c8fa821b03a247a479382b31e6e11cc2bc91ed1e0e3c5c1a691f30b16188419787f10eb2222c33e86bf0d8a3cc4319c5ab0bb50ace9018ec723ea47b4783829b1dfe3c5c07882b3069a09e43eb875107f71fb419543e38bee086210dc21b1e2d09be078827884a7091c1298ee8843747d413786331dd2086c79b876b1dc247d48f68f0704de3c8415b821b1e6e163c0c392031d8e063400880b1035a3afc0f3829b00ae3cc477f83e301e20fea431c75d0fb91dae0c6821523820a6c0ae832484a7095412991e08ecb08642fe8f348c6747d48f68f0704de3c841a68ee1030e091c2a3c2bd1d4d0fee9048278857b02a4195820505770c743f6426f84363cdc1378f3305763ba42f38ee1030e480c76391f523da3c1c14d8eff01e20ad413c87db0eb21f0c8f3820a8577086c79b826f0b1e3b840c392031d8e47d48f68f07031a0aec0d681e705363cc477f80f1056a0af405180b11d7e3a9c02b803507c61ee43aa87530fb200342a3827c857b3b1c77f80f10b36061c6f68219042a157c30085fd0632)) (q (ReplayFast.packedGroup 6 0x17a4125859f10be06dc45187b90f5622943e0820900061d9218ac3611bda0ac479c831501ba0d240688183062e1cb428a85330a0202cc21280cf00ca12aa8e4c499093647223f9c8750fe50c5618a8348a3d71bd438f488d911a3a9a8e1c0ad0492082242fc24b0b3e217a793c36304e906f615b81bc911b178c1ca8ee900123b540c2803701521d943d588a30f7e082a32cc6b308f713442eb86e8872b064c0048ed5030a088478b8f331d4e15dc01b819d0f6221d43c8922d23863b1c1ca82d305220084009802701da0874082854f08de0ffc90f439580123b540c28577006e06743d88875111a064c2a8855d0ac61964330821d1e6e004438592210cf50b4e1588ea700123b540c282211e6615dc01b8271033a1eac45187b7032637b48f58011004a084c15783ff1e4e16341ca83910ace11ec2c986bd074e0f8425585ab0b4a0b4c7708f35245e3c828f5c2b11d4e002476a818504423ccc2bb8037033a1eac45187b70f5e224c3bd8193043a46842ff8f3524023c848f58ee105ae1cfa8f5c1930b3e47aa900c2b100123b5401b818505a23b842cf81bb238b001405d51c380123b540c282211e6615dc75380371e2e06743d588a30f6e48b43d88875111a064c07c829d1e6e1c2c90092311e4248cc77091c505620a148e1821d2342157c79a80290b3e013c0dd51c380123b540c282211e6615dc7538037033a1eac45187b70326009410991c30b26166c2b38f3107fe160c79351c581f2064c6f68291238a196433180b7016a19dc28086bf1e72146c28a83630e9948ce0c982d1052247142ac8019039d48c638580091daa06142bb803704e23c1c0ce87af11261fc41a68334a45f061412a81b6a4030124900522d80123b540c28577006e09c4783819d0f5e224c3f883131e420d34195521b816208628f7c51b0e3d1e7e110879e8e3b1edc3df81bc84e3002476a91ef04e23ccc0048ed5052e3cdc2bd8185033a1ebc44987f10e3a3c5a907c31d0f5509c6138819300123b540c28295052e3b1c79b803b0af606743d788930ef63a9c90780a301523ba411083e2901b2034105520f80123b5401b80baa3e7480c3d551ef80760a5476351eb80123b540c287b70f7e06dc0de82551dd2468479a41bd848e081c1028541000a06f28e1c19300123b540c2821d004202c41488ebf0562015c0dd4f2d86ba09d2448c7af11261fc419945e58c761792308c37308e60e22138cef504e21844164819300123b5444881c7039e07842d78f311e6a15c43218f2d1dd20c4c78b8f210486470a796c0091daa061411c85e9198f081c3e188930f5e0662448c0091daa019c75f8f17198e1eac3d788a311261efc3f888911dd208dc05688888c2309c41648ef50326002476a81850c223cb48f0821d1dd247ac2ac8661039e3cdc033857b1d7e02b40cc87ab11461efc44451eb9e5a064c16491e1043a3ba430882910036071c0e78cc703c2164c2d787ab1e623cd445186430bd221cc31751e18326155c2ae81cf00360a428c7cf351e4217a48c751c3998e0d3c90d87ac9e5b0b24443c193110d18460c98611110f006401081cf0ab20a42308c1930c22073c00d806705223afc2ae8237110d18462ab85af043a3cd411c8ee884e33bd40c98ee10c2208f4796823f04763afc79a8f21016209c2308c61111461eac663c0091daa1d3c14b8f3690df002476a80371d4d1d3e0c2857b03311846770819300123b540c28295052e3b1c78b8f37198e18446438ee88c23002476a81851e2e00ec0cb87af112621bc2bd91c30bfa17dc3a78610a387002476a81850076065c3d788930ef63a9c8dd8ebf01620872308cf331e6a464c2f2c5e50c2146ee05280ba998f002476a81851dea3b1c01d81970f5e224c3f88ee1190e22447744c878f7e1edc10382050a8200140dc489186261da4790488f8f5e224c3f8832a911306141024887843a3ba2430c4c509551d9600485e71da91d8e3d580091daa1bb601b85e7830a065a2a3c037057706142b8819c84c701b40e6421b809246ea004c2bb033e3c5c0048ee904c6179c799858b0bc6151429d82bb0a8e075c79881d31e0e086c77a83530c323ce43838719065a3cdc3fb86c50cee1d8c44846e58dca126c376426384c63c5a3a8c89310c1098e10d8ef500123ba413182350eca3c82131c2bb034e086c77a854703a63c1c1a981d71e6200247748189040e1efc3a887cd0fda098c19686430c921c1c79a8f330be218623b2c0091dd2086c77a823924251d660b0815f00511d5603381ce8a8f151c1498754857b06241a782bc8eab3bfc3b287c30eb21f6c3aa85468ecb002410d8f2d0ec9217e0c487b70f7e06e400282088ef322943bc45479e2e086c78380091e5a151a3eed2131e41151e10d8ef506a6002477481890a8d1f5e45888968ecb00247748189198d1d3e3858f328c431d3c006400984363bd40048f070c420d4c78b46218fae086c77a818d0c423c843b28ee10fba006405880eb1d7e2a1454582451e6a17f42d782170682073a3eec6211e421d9477087d704363bd40c68887042a08642fe8f35196e321c1a0824510be3afa3b2c6211e421f5c0048f07031a1d9415a8eff062608543108f2100123c1c3b282b51dfe0c4c15887d7031a00848e182908ecb1f5c10d8ef50eca02c40758ebf047a2a123b2c6211e42) (ReplayFast.packedGroup 6 0x1d046118509095a305c3808c1f109a213c40191ff0e7e2204311860d10be194a60dc467090512b628e91970a52306c25684bb08ce1464916521581fa04e223fc46708fd47b653786af129a485437382e723da1ce46638c1d246247bc61152318a3a307c19b85091826097c0b983591632200c25d884f109a14a2917c84f109948b658c92218222120a076c5f101d9487e25a8138a42b1abc26a8b19098e306c26692151839467e8cf8138a42b465c426884f1006485460b91ff183d48568f68738a4270ba41ac52018b4a3b862bf85dc929b29bc4a6817316313b1e12f90ca929b3b1c4a685050a123b824a6c4bb0a3a14a4426884f1006307c8e68c190d5e47b460b91ff0e7e473460c91ed183e305c8ff894d240205741928281182a0ce460952118d061a442b3494d929a0ba460a8281064a0c840b091dea403307c8e68c1910be0d628ffc337068e305460982e923f3097c1ac51ed8e02305a8e6c17914dd464e1408320a31f146c3904f3785020c92798c8b110893b8660d868d18451efe25a845f0f7d3b1e60e8cc782f629ba643d19706aa22364268889909e200a439c85f183d21be25d852890bf097c609482f874a0f82388c79d0e2120a645488a6901b117c25784790fbb46c48cb47bf88f204e441788a90f311ede38086af0e920d0c39c47af8b4a1cda3cfc7110a521e7641488a68ecb05cc537468b8cfe1a2c2b34763909e1e9a3aac84d109e227a38ec7a111621fea2d8c12b0d760b82214c4c70dcd066e01f819a872b131428c848086c70bbc260813c863f0fbc8d3431580f60b5e3db88a30ed909c62d985b10955098e38086bb0e7109660c785b304c506f644f81b7909e1e720cec57f0bb5065e2c085da81db15fc30d4003801209c40ce8ee1036e1eac45187bf0f6e3c1c76a818500063ba407681bd1e4103b60ce80031dc206dc3d588a31dd20c549094003832e3afc0ce8ee101da06dc3d588a310e6000c77a81930162473410e91a12326178c79a823f0b3e18ba0cbc19d1dc206dc3d588a30f6e002476a80031dea061411e831700ae3ba40dc81970b3e1f720cec0ed036e1eac45187bf000609c40c980091daa06140ce8f2105a247844438259043a3afc77482092425096603382150402071a0cec2711e0e000c77a8351032e0674774419784e23c1c0018ef506a209640cb42d5a42a1eb212cc0ed00063bd40c98243048247fa076c2711e0e000c77a80ed1e420d4478b888f036d094e15b859f245d08562d58754833b08d40cbc1b70f5a22943e7826081db002476a80031dea06141898ee9036e1eac45187bf23da3cd411c85e9040d000e0048ed51d4e00dc076818500060c4c774819701521eac45187bf1019000e0db87ab11461edc0018ee9033a3ce2001c0ed0006064c0048ed5030a085410b8021016215742fe829124663afc79a82b11dc2095c02b81b4833b03b41b181b70f56228c3df80091daa000c0c2827301ba3afc1049210816b02d428040ed833a03b2126c4d1095503b6790800304e23c1c0768f17069a3062076cf210006064c0048ed5030a03b4774824d1dc2094c38e8c86849b07740048ed51e6215c40768ee905aa000c1408f210326002476a8185049a073c2d78f350bd2093c663424d9e4209c478380671d7e0934640834d1e2d03b616a8f21000609c47838193063e3c5c1a68281191e0adc7708c8105ae3cd439f82590b6203b216bc5af0bfa47e40e742d59e42000c1388f071e2e0d340ce8c9e85a717dc10b419d86da3ce2076c7551d7d000e0048ed505aa3ba41108f330aee061478b8ea7006e06743d7889300063cdc3f8879e800719840048ed5030a09c47838f1705aa3ba41108f330aee3a9c01b819d0f6221d43c880030266064c16b834d1e420c4c14e8ec705a6040c076829085af3c5c16a8ee904423ccc75380091daa06142bb8037111e067216ac2d51dc206dc3d588a3062a3cd416b8f38862b17a442f42d784e23c1c16a8ee10e5e0c5216acf1705ae000c09981b70f561eb445188a50f7e1fa416a819300123b540c2886f0392019c2d7839485af002476a818504d606dc3d588a30f7e0b5c2d7918f072b3cd475f82098bd20944056820885af000c0998f17036e1eb445287e905aa1eac45187bf0326073c0338ebf05ae3c841ca825124250e56056800911123b5216bc0ad049a1d8a16ac2711e0e0ac416882f1069a3c82001c193072a3ba40018ee10eca019c437826904d60b548c781ce85ab0b540018ee104e23c1c1688f211e2e0d341408ce485ab064c0018ee10eca019c44683951dd209c47838ded1e2e06dc3d687af114a224c3f487f110de09a4135918f039e0ac416882d505ae3c841a6824f05e60cb479a86bf1e721c1c31c874d085214cc255518f80ce06dc3d588a30f7e16bc79a85e900123b540c2820b0146033a437c1b70f56228c3df81930396071c2d782d1231d1f062d581dd24311d961ca8ee91d7e1d9412682510fb91d961ca8ee9015a1d8a0dbc0091daa06140db476380123b540c282050f7e1c7645187631d4d000e1ca8ee904e23c1c0048ed5062a000c75f831780ae09240c28317037214e42a08199241e470a18bc1850f6e1ee445188a50f561f040cc853b23850c560048ed5030a3c8415b871d11461eac0dbc86f032d000e18a83951dd2484c0048ed5030a))) (q (q (ReplayFast.packedGroup 6 0x205c3cd813701fa03fc080800301ae022c04b838f195e0e041e28fab20220e761ce8895a3760294449c7570ef5000e0018009054d2216040808b23ed21de0bd8cb51762120c59884bb095a32cc2829291108a211c0698cc70b9221dc657838108ee11d407e81350cce0c2c884887f890a0aba43bc07116620474256897f12f60ebc26885d725020f841ee8cb1072e0dfc43384770182031443ac02f01fe15ce03d85730edd21b602080450901018e03184aa8a23144429b486b825a00a2434d1d90bbd219e28f9282909b14744264859831e481a191c19106452036282880c857b08d415e419b8afa066a2f2c56b0bc90b4e0c882d290af061c8e1426f831609ba3b5c1890ed5213e0c291e282db14840b641b5830e06d2296c51d0a5909f60c5827c84f7062c13d427f831609fa13cc18b04f106e60c381b8840b0624102420b8312082a103c189040d08360c4820c87130dcc1c44199830a0662209c51f082511e622f847888eb117c23a452b8a3a14aa0b8c52102e105a6290816882df14840b744198a3e106220bc51f082d104628f8410882b147c20a4813909e204a3abc8930ead1e3e449878e8ee3224c3b84573914a15ca3f7c8a50fdd1e36452878c8f5b22943d645ef90fe17ba410c87f1041197e44e865e892b227424a4853913a226a40ac8a910292076454881c907f22c441f4839916220e23fcc7f910ed210e3fc886690231fe4408482d908620b23c4c8430f111dce42187728d5721d435547eb90ea1faa3c8c8750f2120f6451883c8747228c1d14621914618823c1c8a30f051aae44a86aa8cbf221432f45ef90da17ba420c86b0bdd20fe43485ee8a97215c2a5483d90a6152a41dc8590a9513ae42084ea907320f42754815907e13aa24ac8390929204e41d84948747204c1d1475b902a0e8a006c75b00191d5e3ab800ca52b166c0ddc1870375149628e8524a527048c0b5c52102d54a4625d85278a3a149a8cdc6a5233546662909198872b119c1ca4215831e0852104c1890411486e0c8921a8cb30bfc32c5219831e4862947c5af238d46860c891a0871b0de41c6439386f20e4a332c46b0cc903ee23680fa835b06340d641cd831e07320e7c18f039d072e0c781ca8393063c0e441c7831e071a243c467090d1206233848087e30df41f8438f86f20e3a1c8c379072108760c8821c842f064410b42198322086276ac0091da93bfe0018efe8523064c14848a78dea229a92cc34524b1222635a88888f83063c3e04ba7843e2e9a241c4c709054a361318c9e89071464233811709054a2e1d384aaa5130e041e25287996e32ec30e860d1e814a16222860d22fd49f607e927d02714a0e0b484e708254a061d2844d07c1120e3498482a32312ec28e813d245246423b0c4bb232e1d84428527f8a361a3c37a87410e3d49f608e8bb0a4f714643338117090549e609082c68f5f1ae43d752518a32119c08b9250a4ef0e9425552758cce1ba2456c37f07b520ce41988aca4e7188c32752718b0a1772294c51d0a5149be290811d02d549b62238654904703f460d47d78fae208a37cc6f90dee159a40bc89d102d1f6e44987da84b30964255526b8d760d22934c6a50d99201e264880688ef117c23b524f8a42493a933c4930d9949962f88c148f431e8445888970d9921be263886e81db03b429e5263831a0aa2930c7410dcf1abc373525f87020f0a92ec74104c5496e3f182c6a4871f7c3afc00d10861d7a2d8c3470b611ea629087a8900f1a6440351df8322477a910c11d0271473619e8c7ca32b117c07e847899033204798c521067e4652419c84f1065331e458882298431bec347871e87c706441f14c1f8fc21fea437c46710dd21f643f887c8b630a042d848a78e821abc39c486f8d1a21ba403c4670a2e48823e5c8070f9516c617c85b085bf0b7c4534c1d90521ff260cc4c124b512b666384ac982f492c36544ada39a12b208cc1191e61304e25384a505c112b62568c1690e70abc16482ac895b21cc2568b938e02057479b4b1987ca1402256cc1d18320cdc5c984ad18251d962338519248512b62568c21097214743b28b1905de0474426835904be307a92dc139037a1b2a16fc8a911310b7616e84a905bd496635d92578e8a48fa92ac4f109e60c92929c45f0ce211e2928c6990905098e1a38262a49f05ac38e8358a49b108c068524b8b9222623cfc51d097214243cf4873a39a21ca8fec46723f9492622f838108e91f8645887e0a48f22643654837916220dc24a4c158d6a1ae42b34873998e305460e8765163204842568c210972147460c82eb17260cec426887306b149164468358a3d7146c8f551fb88ce47ea921c1110992120a920c4cb0a6d20164038804904f21fc413523f8dea1ce291ec6990a2e1c7a91dc4bd247316fc3664525896e111c29252378702100291ac46b0a0148ce2d585dca463124409b486f8a2e120a3d4c86f023a21440b588070f511f8e44e87e2a45b04e4914c8490f3722743cd51ff8c1a46228f6c6b10d5a159a798c10d0051308e28d86fb0e3d21363fd88031162213c3d0884d02d6137c294488b9126222a256c4ad18321edc60b4a6f9e621e824a6c4230c711bf637f86fd0acd222623592288f4f1e9c444835690bf094486444ada3da1d1c60e8c1f088a1abc5378173163247b43a38c1d129a) (ReplayFast.packedGroup 6 0x1ce270dc15d0e02386a93ec7390e6e0cdc311816f082a49ee41387a4a4eb1c8438f85010b0e17d430d51958cce4652928c4930d951ade35b82850cc9144626192508507130c288412d825a0a0a8efc0b123bd06f68d881bd233522b625a845f023a1484352919b112e226441b85c9072e22b423a400380062a2a934c4bb0b7e0f241e38491091e04dc23986c69047199c411524ba372109c1f8524785da49a2903c3a50859478e2629250a3b30e0465b503f8cce40fa8d8c12105da04f28c8d2750e194106022838e8c33161c30c503f86fe11d2435c12f10d5000e0bd80028e9713343a58536a077054c81ac0fd02cd40c690685890b1a1c8a816c0d3108a14a2800c6670e4532de2828671232e32d68d88474800732d40018445196d3f2e37a85009ea7025c26885d72501226e44d82609d4b0e0423b8401104220c270dc73708361402664c1af03f532ee23b85c9108e149a3b3c767110132e625d852c878b13442eb83c507bd32ce2db86e885070a0c07d4cb18b1a0e42657d24b08e9327e25a86710a1a11e43df85c90926491a1d9c6a5096a117c338850d2336225c44c88370b920ecc23a4c8f87ce104a5d8c527236211e2598c5af039d21fe43f848693031bd439d497f8ebe20ea4bec74323b125ee3a1826291530edc41b48678b060e42360c1bf19910e6e8c886c685731834327400396620ae465c84c102f62ec465a811d000603941cd8cb30a3222a442488170f36219c09b80fd196e1b0434c9251090e13141bf8caf10ef16fc1e4486796620ae465c817b196a000c454884501a60e6c659851901d2037c5d8811d10ce0b9c09a811710ee1a649288885890e131443f487792fe25ec3a690311f963d4c028802d014a221405d486796620ae465c817b196a0e6c659886710ed22c642988b11d7a0dfc333848690cf1464260811711521a649288867109121de59882b9197213045d8811d02f632d465d85090a5221243cd8139005e2114069839b000603a406f84ad12fe25ec43b8c8f05ee1d3485f90011f2646ec02880a5110b1dec3bf87570fa60554130824102d521de26085090a5221243cd8cb324fa214c28c84672336199c93d8867890e13141bf8caf116232da304c6210f150e6e00180e516622ec408e817b196a0ae465c84c10a0a149c424879b0c1204dc07e839b0d831d34943460996620ae465c84c102f632d42828527109621f442385c9108a117c0018bb1023a14844bf897b0d8204d423b847900661b0c33586730d8a20dc02a83b3195e01ec226876d196e32c41cf883d0c12189432746c196620ae465c84c102f632d4282852710921e6c4298bb1023a04e407e86c1191e0e6c3a6928c8d8303f419a8cbb0737146c0b3815d193d0cd6338919a800712b44be898110ce146443b8335022e2214001433590ee219c5988bb1023a14840bd8cb5057232e426084ad0d8204d417681171152211419a86990e9a410219ac1171c36146465c903f18361b0c36284c5106e40ec8208caf00aa0e6c3a68707206a0abc19a81d70fe240b43dd81ba9137216c3ea46c190ee219c598817b196a0ae465c84c1022e22a436086990e9a446a360c849102e146460d9119090e13141bf8caf1136123c36083c290ef2cc45d8811d02f632d415c8cb909820b9c752887702713a965988cb909821e6c75251d98d7648fa8e1c7550a59464624783c29d7b16fc3674ea5909214b2640c6fb064922c640b88530b7e0f0c24786cc90ef219c07e8877195e0b9c598817b196a0ae465c84c1095a0bdc64786a5113622a6260852c91372124429889b0d99229637a8736913716fc65b48778a3205ec65a8b31057232e426084c51836199c28385271092214c43b489587ce104243bc4ad16620bdc8cd8c8e90cf2cc45d8811d0a4205ec65a82b9197213042568cb31136117c28280710a4e211442388490b92214c3cd886710ee11dc23c813906fe00cc33886c305da20dc647839700aa0ecc03d8caf0ede0f741ed87ad0fde126c24e85e7066a416481a829903ae0b8a43bc0711966141459884c1095a04d443b866708ea0dfc44a8caf077e1b3a44ac3dd0b6e1b3a43bc0fd1966446423991090d560aba433cb31057232e4260817b196a32cc282852710921e6c429884501a6117c44d8bb1023a148425682e702720bdc64786a5106e015443383b70d99219e598897f12f621d40ab8c808c530a0416e43c5894a1ba21cec04907210ae62568b3112fe25ec0bd8bb1196a047425d887701be0394074848319660ae4282929123222114423884905ce034c66385c9102e1e6c09b80ff020222943148caf07023a9475e839d078918a635f897f12f60ebc22684d10bae0f7c65b8cb1094a0e5c1f386e910ce1044333868f018a030431484750c3a18841c28ea910ba171215ccb31097612b44bf897b196614149488845108e21242e4879b114a0ae4657807300ea0e0423b813501fe0c2c7ff88951f150ae666380d308be2cc408e85210d7e12b44bf897b075e113426885d707be32dc658839707ce219c41b841100a2030443a847708f204e41c283870cb60ae2452c4ad06161aac10085d71147160c1c646ab834e069490642b98c5218942a586ab10760ae43af889d82aa49ba43bc8770906226e598817b196a12ec5d8811d095a25fc4bd8cb30a0a4a448c8884905ce)) (q (ReplayFast.packedGroup 6 0x134426a80a0a72f00c48c6521b8bee088490d53938b2a4e4a9cac0a9271d4e4e2b8933d272525362f885af12994e4e01b918ca7230f3c242538f8bd208e413282b3856608329c6c0570b364e2e11e82651bd606e29c4c0a90466083220ac62d087e10529c3c439088236e29c2c5f10c2d0f4e1e98583008a0e4a9c1c57f0b0e1b8a9a5c4b726954e0625b852c94df1224248852714de05aa95dc4bd0b7e4aea9b0c231042d4996022858307a60e428c7c5f70b16088c30d4c638b7e318a4bbc7450dea463c28d817512ed495e088848092ef1bd43a2871f12ee499492b86b9094a126c45392eb02fa1cec1bc801706fa157c0128553003e186c9b09365033a4e04136809b0c72033c1ef845b08594e062af8025043a089a9bcc4b926f214b29bfc87d10954de69a6884a92ef25dc9be826926f14df60c8818d044d4dee1d785d892ef06440c9832112ed4de60c881930642256a9bac4a509364dd29bbc5890b1a14f29bac3df07b2039422b5373855e03e4148537189721114985536f815e033a9b6c6f5231d4dae0d3869705514da60a2809aa6cf007400f8c14a6c7058c280432d8afa4d8c1965365860609a41b753638fe247948c65361844a0a841b7535fa61625225d8c4af17614d7697885daa6b70cfc54e5309a6121b32958c5af25614d6625c8528a6af105426d8526a6ab141c222852689c3138424a53538ab6157c31c447f8a3211fa9a8c0c702dd4d3e017926f02de138c0ab815500a2125408283750c11208e429879b1045470e25c8447238648e29a6c87d0ca54c469888846a697142429353498f2204129a3c4c10271208e260919b104604e29a2c271039d4d0e1f78028a487490c13f4cc98b6e33229a0c08b010200a299fc4bb0a514cf62e188430f694cee24e84a707bd4b4e9699292999301c466453398b6e332299bc571231a47cc0dc53358b1a0f7a999c44516c54cc62e1807b10cb1dcc432532f8846115a996c3e708294cae265845107c14ca63118736982f19c460b52738c0a49ca60bcc1708e94c9e28687bea33f048c8cf9292a64b1bfc39f532381ee04c2990c09707b94c6e25c931aa63f04748cf926ea63b0124906531b896613045c253198a1611e22d3c5a90b4e12aa98bc50508f14c5625784b509622de2989cb8709763742988c81d080d4bc62c092f0a61f048409c530d870211da985c6cb26131d5429353078ce220ca982c4c110a61e6c366849302714c0e1348230a60308442b342b385661f3a97fc33b024621341aa439582ba304a1c5c38b022a0e52976d2ed07b14bf618e820ca5f70f9c97cc0c724f94bde3cd8849232d4bd633886ca9d4b12c475252f3816200a2978c57f0a794bbe30684069843146c61052ed808a4832975d2e70a361d1437a87210b0e05741a191a5064e495c2f881910942305496fc37d0a014b5619a8755232d024e04992d500054b662828526a5ab05e454a52d394de465a049c00302fa000c04992d4921b173437c409381262434001409381264b5400152698ce206f2548c5a50df9024e00192d325be000c548800325b2024c0bc9197108e21242e48853102e1e6c2828a99151a19c422384791d7a04d493452db8f6e2cba96bc5a50b02159a969c00325a605e43db8a888127000c04992d725aa4b7c26892d3152249648cb884910a64b9c333919b25b54b9630080b704314b5e00192d500064b5c049800325be000c24e849b25d60d1417092e500054bae0018a91000605e426891971092214c54c92db066a4b4a487c0d31e61024e049890f00054ba62e785d50acd243e96a890da5d22434487926506862cba974d2e915224b9c92c91971092214c9755265a5ce1bd43a2851b0e42161c92b92650e754bae96d868f23364b4a974c66725cf1d148f552e1852e0c9296ec5f10acd024e001809315211b9e3a486e68127000c04981791531474e5d383209e6f0a04609c7010649231e0d2804c918b175c375409380064b6496b92df00064b548cb884910a6211c96e92d30ce232dc19a837f25b612b435d834501261ce437792e081271aec00183450d8214342e492d30ce211e407e836d25ce024c60991d3054e075c16e4093812e024c46288c723664b8454486ef1e6d304e10083df0536304a973c2ab25cb0a04971c17915114b7696e8002a5c320a4286860d0e194b7625685d70d5e4b7296fc179147d4b763a486eaa5b705e454352d9a5b22cd425d8cc2a5b312d42578b36a5af0c0c25652d582f22a4a969c179152d4b468c688110f692a460bc8a90a59f18dc31a8566a59b16241c852cb870245d2964c62d0ca54b1e2c6838ca58b1d1c37352c38e021cfa960c4a507c14afe1d2842aa57b139420352bb90a6205c1cd52978c1a4a5c2004085810a04a495252b987ce20e295bc6ad0cc94ad61cc8894a56714142578441070232ea958c067039d4abe3028656a55b1d0437a92ab8d5e1cda954c499094e0542953c5d30acd4a9626a830f02a14a8e15391d3055d4a86413884a951710e444a4003800605cc545529f850a222294ec3a508ad4a6e2db8656a07f40fc8da52998be2186a918c5a50c7120ce60b8478879320cc38643c787920f1c2399230a52f1394386503f89a2129c25483df207e1ba2946c7f300194a1e08b81668b6b070435e85b4a4eb057437d9274a507017404e52818e02) (q (ReplayFast.packedGroup 6 0x141c294405b88be4c6423a883701e20e1c02d85a302061e343ad549d867e2a8a096c15902594a769a4800ca4ab0d040ae828124aa059a69aca6f07852dc61ef929d07b923d65b888f502e62b525b8c8f51a6a23d45b8949d1b66146c5f98dab28f621243cd84b905da48846b294a181fa527e0ae8166a8fb141c220947ca93b23d45f98dab0d7e1c1c3a6947b10922114069949d1a6b34d45c98d64a93b1e6c429811d097214744f786a505da197c96a919b24424d3c6d286671aca03f419b91fb09364a0247ac17511e9526e2c4931ca9330e94a07549783b651fe030809e996b11041c08cb50a4d23d6a3f88f5291d52562178433074a116aa49c58729234e149928616a91f05e4579548d88ce14641914c1b8e02475419348f5983623d268dc19f2605306e0bc8d1a910b221460d548b88b610aa8e9c2f506820a041b782dd23a60a9a68dcb93158d23d668d81790a1e12e429488490f362114069852114a22adc47a811d25aa197c35282ed24424d3c19f8aa6a9130bb49105487a59e4b0aa3cc061039d346ea3c8c111a3605d45c84d1b9bb651ec42287e11a3635645c98d8a9a37047435282ed1b160d0c1ca827705860cfc68d5485890a121aa3cc17528f1520e0c682a6a903110456f5479a8f24bac5b15479a4b251e2a3fc17914d151f61df840aa8f34bac6c1947b25ce199ca3c487f8a36045c34c887ea8f7141c99f54799092214c8cd8d26a8ef4884a3ad229267d40063029000a8e7097c555547190fa2002a37c0c728d551b63388caea8d718b4a3487670ca551a6316932c983b30741ab5467801e004406754658996112c41753298ffe2004429887d0d96194c34f9328a57b199c1574c1f983e0b0a09dc19f02421a9442987e30276466c16180fd0cce09dc15641b78d4a047417788971132227c06987e1105206dc93782c3282613a413b80fd0e1a199c15644dd89ba4af2a31c60d0e1d51868a78535227d120628a84c30901517e26082ef0d9951761ff90d2a47f1d0c91f42df85be1c32a2dc2f7033e07daa25c37b08d212aa355d33b0d560802658d257099232c4a255459a222448c1ff8f9281f70a1c07d4f739ee60fdc85c40fb824e03eaa2bd1111f260fdc88d545582b60fbc05c54538326063c1715033a24e40cc2399110a8a30ea4037544f87c20f6c367c5832419152e222843b15c901fe431854a80fb01f4000807e8d931b2424586ce995f142c25985bf070232bc36743c989660f2249ac2af054e19841484933926624d4014544d86762ab2a25c11123f5481e2269206a893199c8f7544797262d5aa22c50f0702305aa21c667282f1454261811718354c36285930c8277048435284c110a61e6c3f191b102760b1c2db8071035e067c0fd41bd898206f28ecc4b723b148e625b9238a49713bc9254ebd896e3af2a0ac5f7282d4e1e1819414a6d311149c351f58b0247d2989c04126d12ec62828bb0a48f4c6c9894cb7895e32da79bc3471e6d46c626092468cbf13048d8446388c6197a1d1c37507451d6e1ba875a88fb163423e52c58b4a06725c9c3471725066e26692c4830b06140cd4cbb895e141465d474b8a261d2aa20c28911114d0e218842f075a4d0a292c525088e212c43e865690c3119c430543f88ce1464a1ec501249702cc925543b855e0a9c330869ca8730de428c8481822e1202a1bc46906f6135435784aaa1f744ac1a890faa86b10cc229542d86f20dec2ad8553098a50b2a19c4c708fd304e0ae8343182550c63389188a85f20a438652578a32495a228c37906f6156c2a984cb08a250b61ec83db012e176a1e4c671079150a604c9428a85707940d653718a0e4dc2a14c37906f6134c1ef431986321402a13c6fb0e415096234837b28331aeca0c54238a360df4234942182ba1bec280541f8872110450052578992495a410c821109550761bc837b012a134c1ed541b898e14642405419825612aaa0bc2210c3550560cf82690401498634784d5061a4982a09c2ef268d50460cf82a8a81f032c1f7842ca54f4e1430b85f30e6d0f2628683c908f111f623e83928e2b173495345f98b4a17e42b3470f8e1e137438a540d951e031c542540b89ba13a43d4540998ba315c3388c5ea80f064c0c88328a80b19942b354038c06159a8edc18723b5500632e86d2a7ff018404d53fd909a0d629fdc0dd01a14fe62d581c8a7ef197413f53f58af64fce01b93e0859716ac16581c8a7e31dc43e153ef8b0a07b402181aca7db1ecc3b98076a7d74f9c37653e980f64f9e3b987b2a7cb1fc43ed827aa7c700dc05293e1a78246329efc039237507362d581cca41f483c8c653dd8b5e07229edc77f0fe94bf62f4824b25f94f6603381c68c63103c31853d7848a2d0a9eac06103954f4e03081c6a7a316ac0e553cf80a201ea9e6c3af08a54f2e8f993a6a7931fcc19553c7806e4f0437653c5806e1bb49e1c0a527834ef43d953bf821e060a9dec77f01754eee14c82e0a773014c9d053b78a9e08729dac1db276701849d8c5af03954ebe02981baa75b17a4106533d8ae2190c2ca933d03314eae32185950b854ea6002807aa74f015c12b93a0a74b018401453a38f7606e29d0c59f03714e2e02b938aa73f02c48d0539d853e059a9cdc2a502cd4b6625792d8856702b411b82b304c10b062d79218857f0b0424982bea733) (ReplayFast.packedGroup 6 0x143c6d1819f183209ac1188605033a536442089eb299e0bbc08e8d4b0d4a04ec48794d10f4619c4a0983631e6205bc50d8a1d005e05540ab80c32539352e35f8d4b0ce21d346a8912504be43ca6d7c2af0b0e50ea6d1cc1913d6333c42082ef023a325c64286a529a2504c6d180fd29ae330a6d1c50f0ce2243c699c60d1995306642089eb033a329c0c18c4d05de30640cf826b044e08c40c885f70c0a087400c8011004a47dc28185191b0e33ac6928d7b0ce2243a4f5c19d03062e4c42082ef183227ac6264c1981fa045c6c38c9f1af527ae17b86bf194e067c1358227054e0abc11882850b0e17dc34e821d0a32473a4f4d4c5005121060ce884105da53546994841a9a636bc0ce8cf7172634cc19f86a50a3627ac4f4811d09821484a6e91a30c0a23d4a7080fd022e4d1c8cf8c191b461e5c3cd84e309ce13a40aa86730cd6034c3f0883700fe05bc163862704922102a70c15d29bf146c0b354dd8d4a27ac4f4811d098214843338699233606f42ae8da3112e226422f850b01a620dc2e48f3100aa11d40ab838110e9536e27e816689af03341d684ab240e135a6d7c19d1b5e53546998d630d4a143c4f589e9023a13042908cf729b2368c22f92690ce21efca22919b112e034c41b8f3100aa055c43a54d982ba4a1e28c9286921f1a94260919b05be225c274890ea9af057483c54d59726534e0ce8d62a9a30cec3cb879b01a61f843ff816f058e08f41ac54cf867a0cec66f54cd8d2a185439154c9889a46a2990c44d2641531e21d80c728d1531643581bf010203341d6806ea9834684205815b0a0152fe1358226a97b199c8fe54bb9ac652e619e8cea833b05d40ce4fc789ea10ca2a6c54d1f8d52be2a9855b0bb152361c08d6ea6e7088430e535d80ba033a0cec17d03394b461c08b5ea4ab125427551d38f5e4d72893c35f12ed44862c39414a2331f84163419d833a4baca61510f833e0aba83dd373055106760ce94aea0f314640b350578c86445a68dc519022e22120e3c1c7039201ac138440b816e0872145c081037e07da0e2c19305160712202c40509b6102a631c745295106760be9119033a19c40bc8aea90cf45842c485010e0a185a1e4c3cd10cd06760be819c868312cc929419da2320674631860d01fa058c68d83c90dde31341a0835f052a0c921a0c0fd0c1a0f2462686ef02c605940bc870706820d0c1939079224239ac30e82230a02458482b5079972652ea82bd07920ae443c1d7907a86831afc892829d064a0d941a094c09a3744641a591271a36024a893c19d2232474c181816302f21c1c30e8269224e0d945628701072a0c9c0c980f9044617dc10786170aa615fc0fc820100824e9283dd07b193e293a893c2690606449c1b794bf033e50441898226a3a71c1c1a586bf224a0a94981809287930f24636518982ba1c0419351618b1217d430b5119822e0672858c701064e306c191507988b641e283dc03f0afa4b441c45079a91a4462822c5f70c2d3f1e2ab861698c70d2ca5c488f8bee087224ec49b093a0b822aec11d183106760be819c890f017404d42bd8a9e157434e419d890e1c1c1a588f50c1a05e4447819d06d60d7c1b394c72312454c87991610c3a318c1118fc7057a42c2631d153208a531483d419d911e0d2c47a860d090e1c1c631819d055e410c8c491230ce21b148c181e718d9410e112861c833b05e41b782af033a531c8c4419d8e0e1afc30e858b033e185c9c28557033a42fca5d9255297d318e4478179069623d4306848706ca0db463182af20f2495482194bb033e024a83cc34b090e23d40bc888f06da0d9463194bd0125410ea63912098c7318c0ae8701064e463c1574c638e0e154430e86bf055e0aac8eb82230b16067c9068617270a155c2fa85f3033a1cfc24d84a50d760a4400d80210136033c5b8843308b6318c79d90ad227a3ecc8ad82bd21b9223e0bc888f06be0a5c1ca8ac4911f1afc2438707224a05e41a588f50c1a5324821914f23a60d845628395053650ec83c85690076223c8c651d3a2460dbc8e994bea9931afc2438707224a0d2c1b2836d012653241ca829b046153260bc8a7d0696121c35f870706da024c892819f2876532411454cb83f251e410054c98a9e4d82a63c67115d552362218adca24b1544a56448782fa0d2c47a860d291a44942439043229e521483c94c580760cac3f891e50bcd530e0bc8ac4890f1c1c28c84870c2e17dc30e948506ce089aa42c51905425212892d48d069623d430681790a32221434d9125158a474e8e994c1a246293c1768ab4a97f0d145b082ed1a494496383861d270a185c2ab85f70be644941b0873aa24b1afc1b78227033e067485f8345297542fe85f91250c86447aa46c36b02f20d94a4654bd9a363132a46c519110a1a2434d8467291a2b140ae8701072a306c1938501032608441be83f1182a521aa46c51908ce523465354bba9762c92243c5870b12121a2a8c5510aba185aa46c15d0e02306ca468326a9770bb461e54b982fa23d2a5bc667263152d621c852ca967048ca3d82ed24524d1a16fc2df0d9552c61078326a95f05e457b5485a3fa5212a56c5870d3901fe16182c704fe168c03f54ab85da1a9442987e323360b0c3338277055552a637a8720a94f146428054a58a32121aa51c51b0e3e1e3627f81668eb7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c343856680b3067402c82df0276145424088b702f6292c37a874314a210ec3908a410c0a22ea60dc0c71481291e3dd877a9177097ca3748b785be04ec0bd8a510a2a1bd43a18511149a22dc5238819149122de37a88bb116e0bac52191ef0d761c842c386870fc5291ea248cae89030674240805885bf04ec16f817b14a920c607e82ae9033132c2258536873711d441885c9103222641cd4a2fa3961b2a492c70118360c9c344c60107e10b7e09d817b0d12293433884b30a1e1204528860d148a2e4c52186a505d60b7c36584e9112e034c8cc4689890204eca21817b14a218342878a451726290c17581230d122902456c6a505d65112419c28128211f5e0bd8a50890304ec0bd8a4683f70574419413b8a2a12040ae813b0e021f5c0bd84cb115a25eca118743145e501c61187210a6e199c30285870c2610d42258c15247e1cdc19b86390f5e16bc177811d098224946aa825d04be2a6c53881bd033e01c40fd4d55a6520d62492caa725f62b9a456c7d702f6120409d815d115a2e4c49282ef023a130454d8aab0d4a0cec3cc850f0c1a1e8c0b584e905be199c3389417154522b6265817b05de04742608afb0a1e2e4c55b86a506762a9ca688363282601c46aa8aed182e11cc456919b0896225c57380d326a1355619d86a505de047428a94171046199c3d187ff233605bc1ac8897047a44625c2c33d154d1f5e3eb84810e86308c38085150e42161c0ae9407284604ec1778a2f02f6184c60a87370d0e4b3c22a8f3b22360a8c0b34b6f886a515a517c74318461c0428a87210b0e186c93a85f109421cda3ebc13b09021f5c0ae82ef124a28bc0bd8aaa945f0574419817b154251b4551492585de047428a833d04be28ba487c5bf23611f5e2408b9302ba20cc08e84c10a4205ec5768afb15be2adc1d992688717132c1d2844b07b504ee240851516de05ec265813b0e86308c29b8667086a112c56a811d124a2a7c567919b0fae531a09dc13b090214540bd815d1726130455786a505da355209dc51109022dbc0bd813b15aa505c5c2866715b22abc54f850f0c1a243a09dc51502ba1c04233850106fa0e2ca0384cb0d760d1c09d873f18360c9c2fe83f09aab2b446d18ad896df12045c9817b170a3554240817b02ba20cc5b78acc9b47142c81a930696df2b44657866716de1d0c6114d5582f62b525c2c2ed155d2dbea368ad89067045c4194b5385ee1b02419c51502cd12062608515090220cc1778b5316de05ec26587430dea14dc38f8721086a199c3028b85265224841ac4b8584be2a725b7cb5305de14543a186f50e3e199c0bd8abf195e14445614b5382f62b1a493c44b074a132c9769464924b1bd43a18aaf159e1aec1f3927d018e2a7a40dc7790edd1206240881a903f51cc57d481b82f62b2a240c833090205ec40d86711585206e177850f023a2b1c3068a9d0d130cf412f8359249e1ff4274942e890312041bf8379282e1a2434d850f103e05ec563860d124a2b041f3843b0802206c66394c7153924960bd88d30716130c23382ef023a145409d92cf155a51348d58823017a1e8c0b7481f89020dfca0b86670a1e05ec55f881f158d248e17b834892430cf454e4841867a33b240fc4432576207c4559296906705ec55e47e3a59e1cda2f7c6bb0e6d04ee35d851524ee0e94225812f10d614dc8d983ef0a021c9c2154059833a04ec5b78927124621040ae8059171a1bec3f194d929c22e14089850b0bde0b9c1758b53164a0a049b5941106521a1c108820f0ace21ac35e81c105c517be5b7851b29b22e1422f94e101fa4c6c49289210a422e4c5a986a50676048c41986670ce619ac8d1860517122d1c12f8359249e1fec40084e709d2055406987e1106e01fc0b782c70c4e09242f74d4ba3aa0c8a02cc84102762494490819d16de148428794d926362e1422f867117262d4c35282eb0676048c3658833182e225c01e80d3106e05ac0b7805902aa055c686c00d0f22040a518c6a505d61b2a4f5c57f0bb10a2e17b819f04d60a2a420c13b16c11f8e09d8b368f330bbc429879b0fc646c48cd941306c60b0c163865d01e227aa392d1db00a60c5209dca3102761c1c42082ef023a0674a678d0d1a96057437d9423280e538407e811302164d1c3cb87990f361c9406987e1103a1ffc450816f24de0d641aa84df09ce055419987f10fea1f6c3bf81b7033e355455a86a505864fdc8cd4d5584ba02f41138231041e1814014808101d610d420393df0801352e1a486f5299e146c177811d1a96493c6758d2502a61a94a688c189a97146c12e81b7033e089c1188613043a102c051815b0a0237f49e38e1e9a1b04ec420851b1462329c0ae94cf05de047450e8a2f945e0d6260cd035282528c65c9813b0a362104177811d033a52ec6758d8304be493c1ac8153145f1ffc0b3879b01fa504a0dbc1b7185d2876642825f199527ae13f920923b51e36278878c827706740c1884113d6533c0ce86bf02760c4461e8c2f0d4a0bbc08e94d1282603f4a5587ff06b206de12f8c728277306442089eb299e0bbc08e8da329b209ac0db8a31145e355468b8dd30d4a04eca6887a30ffe504c798816f06aa03fc08081571437030c9468332836f368c0cf8c1904d608c430294d9108227aca6782ef0982143c50d8cdf1a1a1a940db92f49437) (ReplayFast.packedGroup 6 0x35f467482ef0ecd4b7e23492dea90736bc11753a3897214248ea8847109217243cd9253256a2d7a994d2b5207649ba981c803109a48bc08e91d526514bde2848712a4a30be41534dfd8b7e193a60dcb931579227e33386710eca2b423d0c193290514fe04391b489b3142442385c90972494c5c98d60876b0ed417584b902460cec42683591bfa4824352876709b214a429684df0c9a1e848cc44d98d4a048c422884901a61f84429816f058e1b3419980570b364e8c3f843b58972227c175833b24a21974091884d24121a942908c1b0a52465c29684df09b246643d18853092a1b341da856d0b3214fa976c4b905da4884a2b879b067e21248cb8cf4a57712e4294919709be2d4408e82ef233e337295ac11d282547f644d8b56a06b2d546a6811d25ee504a6a7c79d0e2511d628284749a3711b423582909837211481a88488683482425c91d5108e17242848b4d293e537407e834116a1295604c91b4916b1c04280489b89721fdc3cb879b01a62124294919709be36a46a78f3125d91fde08e941324420bb469c46f39836292a377c4b90b7e51b42238849256a22c22dcc17502f20d2c25c889b0a12475442388491052214c37788b9116a294452a8a430d4a183468d86c70e1e1c342dc85bb0de61bc442d87f70655346e0bc817514a2199c3388d1b14991bbe1a5852311ea05e4377889b14aa12e48ea884910a6211c2e4850906860e5497591fd233629cc0bc94d90d7e2acc92980fd25760a6c8929303150d4aee18182af033e2a1a8fec1790dde226c52a84b923aa212442287e106860e5413b86670ce2527468dc51902f212e468d811705ce0c0c95d91fd14f1527608e8ab30d4a0bb4a4e82c294ab2e4c377489b8dde0d0c1ca827725d605d40bc8a55023a2e4c55d86a505da52ac42287e105860cfc55546ef82ea05e452281790dde2b1c44d8acb155a4b9c35282ed29a5226e377817924b22b2a377c34b0a4623d40bc84b923aa212442986ef155a0cd48cd91b129662b0c33385bf01fa47f455f46ef91a2235437786670ce253a456146ef868a1aec306844509724754425887d108e20a442280d30a1204741a5870d09d21bbc379940b0de205a439f86230c9e194c2dc85bb0482226a096c10b025953a617a8d1aa9cf2d04a638b5ca9cb0b9c91052358ace46f491a54e389be149a9abc7a501a6209c4229356a9bb045ca4f54d78b7e1492a6ac6a51a3d534e3339370a9a32dac0638b42a6a34d4469854b78326063415382a901fa52daa62c589241952ee0ae940688fb48843cd8849295506fe024847c80df06fc03754aba8f60162a3bc447097a145c4585473900648bc9c0546f867a31faa36c4470a5951963a191eea8af4c7c91084df28e937ae1328deb036951463028524a4db16fc936544f8c4e25fa545c399270221146638a8aa4cf10d42014109908a2124069885324ce05aa07dc10901f540d606987e110a640d2a26c123067605ba982c33b260951269bf8654a88b1d9c5aa543b8d8a195aa17c1bf28a10c860c9819106414dde9bb920ca5db466497687a28ecf0cf48fc443d887a0e64063862d0ecd4f1e0cf826b04614e360288874a65b10e4063932ca6d7305425547a98a121ea29a8c33f19e94cd62849476a5eb12cc97a439b8ce20e6a0afcaf107022b8a07dc15f01f54ca6a238b66a49f0cec091924e98f331e412f8c348cf7362c12f8cf08a7f19ec29f85c2a41312e48ea8851100a212442988450fc2034c35282eb24114c2e65a8ab0a4130cec0919251113e466416386cd06b205bc334815500ae166c11e827f241206e2983d1d910e94c1619e8cd6a5db0474352833b0f314aee22388b0a56b03f4982529d8afa463294bc067019d1e9e3d3816a886f10dc95a4a419482097c528528b89724752934c50d06814946352812305861f94917876324a1227e5188897113e034c9179251a332137c29451d58a1214a28e7c4b92615472e3ff88530d9146ae19e833b19c51d9e32a8767082d467e19e825f249d44662469250a06b1a94175833b02460b1c3668359271a05ba272c50f0e261394200439b88860e6a70fc33d1681323e21c8c8e9bfb12e417592fe80b7097c551405980b205dc02d4d0d87022ad21cdc50b070216fc1cd4cb18612443a60bc35321a52ad6259850b08e922de4928500915b0e1c68641118a3204440b346bd8d7a4a2a44cc21b184521b626980990612067c954943b055e4a8c99a43cb821e0f2c92b44c98a321324658886d02a1120635d83472585067628c84c9022232c44368d5480b7016445b805b021e5384562405b916e29f445b8af709022bac33884b308be143c02c88ad09a60ebc0ce8ad30266148404c8dfd156a1a94175833b02461b2c60b889711320dfc3f088370b920b1c161839707b6115c206805a9bfb043c45d43cb82561aec17c8861079646d2456c8b7115a29f26d1c589071922b645688b715ba06745698059100e2bac1c08da3156a0bac1848af308b616fc2219113114644226d1c2fd021e2a9456e8aeb0702142c5698af308b616fc221825f0736199c1578485033e09cc869439b897a0e6a456c8b715ee2b7425e819d15a612045758ac5172622b455a4481916e016428c81110901355609582fd02a132be1d2844d289d22ee095809905fa46d245bc17300b11206a4f8ac485bf)) (q (ReplayFast.packedGroup 6 0x193c32b86230e7e0cdc93793d702d911f625c86c508fa2c822cec445012e167419b926f02d605b45a1811b017a531ca178b6b0052189622694988b3b0bdc35d86050e7e188c2f8937925d2097435593bb04010156290815702aa26cc5ac811d244204dc36286c30c9e20dc2ce8055289e339226bcb592966347a264c385078613244dc84d70f420bdc4b044d78a36478c25c85070a52211c2e486f509ae023462284d985ee069402682af06fe199c55a44d78d76059c0ad84fd09f2054c42280d30d7e148c43591f709ae136493794d102d9136635d8845198e0cdc39f86230d8d132628d816702a612e42838529108a034c264926f25262d3a1e1d1e31ac10e1626c838501fa35849598d5c870b146c0b381530a4612e426c88f5088a141c294884b10fa212440b86f51ac20e1435d8d5d0b7e0e0465a83c30cce29bc39183370c0a1e7c39f4385888a12e428385291092205ca6a8d5d23860e14959813516b1136625c85070a522124291811710fe0b9c47a94771ab906c6006834103610e161c088768683043ca70428b89a64cec0a841b182ba003437d94070b72508c28d84b90a4614840c1819d01fa045c0899031172623d414581b1169e2c8422f91972566048c3528445108a2da441b8bb101a6331c04b83970cce51045a194c7067e2dac0b7844d195e02f41ee8497236e4ba2145c51b0972148408e847d25da269c4d28d3108be465c9598445108a21244258cbb17621e6c43e8387070a199c33586c30d8a04dc8d188370c0a0154327807b0b3a1db41d1862510790676a70800d86820a2c0ce800d01fa12e4087875b10921e6c95a8b66868316e40ce8d69051716e4006819d051603f40878117076a2e4c8fe428b81fa043c08b8b751726226a0cec00d0516067407e810f022e4e8a145c00d02ca067407e84b923aa21243cd92b5021e2e4c1a0419d8a1212e400680fd23aa211c2e492530b7206740d8c10f022e2db20cec4b901fa4754424879b0b72522428484b901fa211c2e49253022e1364698400d801a06740d883b5051605cc3508b57167a2cac13582f7033e0abc11882270bee1a8e2c386168d43047417794ab108a212442880d30f36201495a836319e2275c4ec802f067a49bc1aa816f02ae055450d460b867a05ba006c28b036206740b983b5288e12e408e82ef172646ac4d689af2606515c1aa94ab0666211442487f301a61e6c937816f06c6055c0aa8051005e00321e5c19f054d0a2e1e581b1033a05cc2dc86bf0c161a8448a8913163e0bdc597828b033e09ac11882271b5e17dc28c821d002247da350c4b923aa214440288490f36211406986bf023a0bbc95a836300e2227c937816f06b2054c0ab805104ba1a840b385190d460bdc0cf92a304011a8e625895912ba4c1a350cc7f0ece32a2307c2f70401182e25c91d510a220149048463969a335c17787671a4d0f2e0d89209033a05cc2dc8b9307962cfc58e8b2d09724754428880524121afca6c826b033e08c46d782e728890f2e5c984b923aa214440288490f36211c40e884501a64824284811d05de4ad41b1802f079619bc338846324de0d54273815702aa1c2c08287950f2220443be80bb080e1024220838888c70cf4a6c8cdc879712e48ea88490f364ad408e8363005e0bbc5c98851100a214c4238829108a034c90485090d7e148c365869f0d461a841e594d908c6502c937816f06b21c340ab805104ba1814118819f187625544a9930688c71c0419b886c87970474284897318fa25c419e940b24de05bc386815702aa0144305860f12fd06c60ce81730b7212e43ad88451092034c3f088530f360f2c5ba8cfd1ad204744fd89fd172634e43fb86a505da466c32f833f05860b1c798802f0cba03c40d8815724850f2e25c85b90eb6211c41485c9108a034c424819d02e6118c45683cb16b11e7e3118dfc8797212442280d307960474a05926f02de33944d989b702a6055c0aa80c320f2358426c867102021e7c3af87f5065522b62dc819d02e612e43ad8849108a034c42385c91052118c1e5889f8d761afc19b878d0a4621b63a687388d8f33949968d5e879713245ac879b0972148408e8d1f13661a9432f92d50795132668f833f19c9118e0b985b91726118c5a7891b122e2d0c0918f31067e055c0aa816f018653645b68cb7115a49a2231c5b917261e6c42984b90a420474a6c949f09de132469889e526a2118a264c5230ce2132430688f489930474284919b0e1a336469884e923b205a469680bd018e481c69744638d4a197c1e5d34f291106762dc85230306118c1e584b90a0e14a454188470b920c241da8abb11762b8c0ce8af11a1a199c8878a988797118c90484c90d8e2e4c53a83cb11762b0c8ec8abe8d8f0cf425c91d510a2201490485090d7e2ab4363835905ce29cc543819f055e199c44f8ab310da4c2a44fc15d02211b1e904825f156d132654d8b931539118e56c8abd09721d6c42288471092214c41480d30a422e4c55788db11b22a7c09186a51e62138c2748837113e1b2c53b82e70a12214c25c86c70e1a1e7c2cc860b0c1e0cac00187f1033e2154153827708c50f2e17c812b07961322a69c2eb06760d62999c2ef0ddd4abe25c88471092214442585c90f36201443e92b5293a2d8c5a0931704be1d9c33386c50e464ccc957549d96be) (q (ReplayFast.packedGroup 6 0x1a0c14492b69027053c0a184aa8d6b47cc8c645758d6a41bc2ba90668d6b15f42bb916480b729943378aef00b62b4402a903e8cdf2b0c02d87b715a119a6222852a8c0f0bb491d44e384660b1a02dcaa30cde2bbc57684e3156619a402d8aeb2322293422282e90c0e4a42271c4e315de19be02d903489c7138c92e8ac28cd3016c2838aea8c0f22344d344e394ca016c57590eb00b60d2c8c8818280ff0c2c0cf871503f1016e5618aed0d6a2bc44748aef14ca239c475817700b6293403f8b93156501fe08e84c105de148419d86a529a6493c51787fb0ffe200c27184e709d205543cc866f0cd2034c3f0881300fe05bc16386270c0e092441f48e98d6a2bc4357874712fe098c3118aa315662bb4532825f02ee27ec526843505d21d9c40288830c1a194a35ac97b15661d0c57689ad0c0a1ad44528aa30c46097c532834b02ee293409d82e915de269c3a58801086a4d3235ac8ed11d2128435a86b9233a20ea8dbc06d0395468e187847aa323464455985b11585464618684d514ca49845788aed02ee2bac357805b0676048c28484450c1a236442288471096034c414887d02d6195c27485b7232143ae0068aeea0f312dc2238657110248bca36503f82fa2baa81acaeb00aa2992818c13303054006348857f0dc934d6357873c9a5f16ac90c4d2188d211ac27a84f7280518462bc8610901f160c1c9461188e61844407867c8d7b04ac26986bc9a1b4f2c8c64cd98866115266bc579231a11cc9a487b0969f00cc5a7807a996f02b410480c90f121f1a13ec2b504f932be0dc800504193156174930e9833031c5b8c12302dd040e078810296af2d5c5b8845a97633c741df913a96af1344266845a96a30fb42194b4fa7ce061255ac4b926112a6e1f384390c1a4c44295427da4061e4c9d7854304f929be53790eb0c824392537c6450c8645f252ac051143700b403d414b83de052c04d49fd8162087245bc701116d1b2e26082ef0d9527ee26685150a6d27a62fb85f3064d2796215842f075a033a4dcc057047a06e24d7c6f528c926b628d9426882321e44408cc7245e14ac29684db0912104228fc51f0a0e4ae24d3c33923f1269635d873e8bff098c35d821d0bfe1cda4bfc7010e6d258618991a0924301840ed81ca923704bc170491782561acc48b49198692229a48bc30128a524560a18141027e40fa489c5d10b961bf2246c16f02da1234a7148f58f4a4d5c4138489082d2366284852a9163007401180ce915b0194991489f887651a244dc4fd2495221e257931688eb12bc23a460189624c32205c601081521de1688313110e478410e482385da208a1e3c4bf078d21b625e88b09077146c93a43b382420eca408c0b1252d1fde087949e8f3f077413a4795a45a14b23b1c6b10dd51bbe38a82008d8f172c37546c3a45204da0e2c28d03891b06347874118451aae17494568c17031c30546a189760ba497f44938f2e1e6c0698849092519ce03883c488274a84209466b9852031c62a45b982f2000a2cec71504d6080226cc5090a0a375a26bd22f0ec6124e99f84df24dd11f625d933488c701d408081368787502c38643858cda19d441d4363803e00941bd80cf08590a2e08e816e836312ec8ea41098cda19d44bf409181320a2a043c11302cd015600680550122021c0b98109075e1c1c25c85070a522114424885101a61e6c402838503620d8c58f41b18a360ed48f187070dea06c409684b90a0e14a4428880510921e6c42385c9108a331c06983af012e0f0c1b1891512262d7c95794e701fa0e94226940f09b227a21b1c11d05de48841b1816f06aa00bc028807b06661fbc3b743c389722d8c4e689cb1afa0474177922106c649bc0b7815727190e1602a8091067a309c02a833d001a146c048808702e60ed408491e3036212e4283852910a22014424879b108e17245a083370d760bdc3608097067a05cc177922101fa1e84a4e899109b247da0d8c4b90a0e14a4428880508c504261da83c30a3612e423e85070a52211442480d30f36135c0d882e705ee313c2df91c30212124c58f8153183106c622084b90a0e14a442888051092205c42385c9103a211406986f50a3621fc2ce85bf293a0e041c281b08b3b11042838b631afa49bc1c084e70361135e9948b5a88fb0cf461383b507861aec37a83370e7e0cf428d84b905ee21fc2838ce719d232d495986670e4617c4418858b033e186a1e1c51b09722d3469082ef28f611044248d27102e16fc8e186ef091e497c6914087801a024402a85b90a36148c0c1810f0786134c23e812b05f250943d08087236913261848a5488fb0ed455643c38972141c2948849102e211c2e4881d100e1bd428d892115862afc2208381158e06c42df838589ce34d20d8cab520021002048c00d068202420cec44509b9024600694d900aa146c25c83b51726067407e90352576211c4248851109617243cd880510fa4ad45a89317088a199c8d18605167e097ca1d8766810f021c04891f680ab16e40d8805502e62af202ac00d0dea06c42dc851b0972148c0c185070a52211c42485c90f360e148f183c308be132407e8163263211dc96f86670cd619cc1b983870e4623d402a891929ca52da02ac66701fa181426b86b70d761114089810b0972141c294884b10fa21243cd8845198e034c02a859d08fa) (ReplayFast.packedGroup 6 0x23fe25d945691cb142c752436386c6009a467c4bb2441230608b9484916714649064895899e13543a6488d88722b9a337d1e50aef15dc9cb46078c0e424c1228fe28c0f08fc11e90288a573d8c7c082571e91123e84190ed04ae3fca245cc03181a19c46054411847217a410340c1818e0cf40b640278822009c02c80c08823009c02a80c081ab1a940908836804f009ca118938804f123c484848b11ca03544a28947087e030425c893906f2005c0138025003e252c28485271092214c13189330d4a0cd48d88607128216dc49e93750821123e24580c11272251c35f83790abe158c2a992572846250430b892912961a74a18448b81aa030449c86bf0916508c0ba874c891724e447280d5128a251c21f80c11212122c35f8017004e009400f8481284624cc4a586a505da2862245c8e501aa25144a3843f018224e435f8017004e009400f86230e5e508c4a580c514320bb41ca8281126510464848017004e0dec012801f126604c435288610c0e24f206ac91f12710306060817b118203040bd841101aa2372208c17d0181035606080d502f6235a06ac8ff018203543a3826281ab030406a817b119d035606080d502f6232a06ac01f0ab6073c01280d506760d2c47f80c1099a23942b18027018e104414883491ff23f7c15a8ffd12be0c3c35791fc8823247c060c0c111fe23944e48411068e26644a289ab02461edc4f6860b0f4a209ca638a26882303044e488ff0d5e157c2ad863925850dc625d8ccf111a4d52062c4390a0e122c247852725422252060c8ff0cde10444728507087226fc060852b108a331ca638990818323fc33789bf0822278c3db86af11ca10e49a9848125860cdc06089a31362031c31688f51831030630684390a0e0f9c1b8852b1536211442380d3198e2074a638401132622cc4c68039289a466406280c102aa224a4dfc8e50872141c20889cf0f6e27cc295884501a64d4c4cd8481018e51343394411928e2394208862d126110464df88e5128e1abc4f1892908720de41bd8a8b082224f432784d10b6e47f404a83de937f157c2ad89390c72120221bc4b7086e331c4df466f8cde23fa494c60d1295241626883de91870ce4909466f91f2239421c88d70a460de42af855308ae278c48286170c1a45943db88c30cde495c0c148c386f20dec1c088e109a20f642eb88c291ff23fc0b988e511fe05ec5168929097605e4a5a89f91292211408e80d30c16267a50cc94709721424293884910a60de49af923925ea199c49e8941098a11fa50bc4d32831285602c8944941f045ca5244c3898650e2500c4af1969278e9a992ac937f2114a5a49a982f2232a49fc7491a69247e380851502ba4b7a472c91f02f6239248fc91f142e492c50a491f942a26fc50c9243123e24fc4df87010d5e48cc4f184bb0a124754422884701a620740ae92df0a32283c5c989a923fa0ba48cc92ff09a2139c500941f196a0e0492fc70b0801494e13191fc9433508c50c524b80aa24fa921c17311c948ce0bc88e4a45313dc25551fb8a2614da69fc7f90f91335626687470dc5334e09082ed268e48a49ac485b830e167c42d4ccf85d2269a656c2e905d62cea64ecc8b153205ec64e85230d7e48ca3ccc7990ffd327693f8a96991705ec52c4bb98d0e34fa59ec17b02ee28fa54cca99193a2e4c6564a99953205ec5dc8ccf167a015466a4b3d977247ec59e84bb024232b43db800306760ba44268cd30ece322a454c1210d4a46c4454865ea3f705cc54c4893912602ea263c4c723f548ee52c923380b22a5a546c441151948b635984aaa3fb007c01381312895478635784d112261baa8eec33f18312a463578d3515221ce28e9c049071d46469148c54815f02bc4f280d0a31716542e1885d2406092c8ed427d81e209f288cc1dd2465389607893f69bdf010ca154d59808a4b326abc0f128011e663528798801b1c1c00648238242208a415cf35077e459a3e5c7cb10553546a3983589a9b392c72482b51c4934fe37b86b69a4f1d1c64cc6af250130fe177911928252f5e26a830d02a12ade2d385dc935b0cdc1ab490d8a3605746f789ac8ce719cc5eb453d8d1e14f48f79001121a1b92339cc3f156e354402a8d570ce6356434791ea987f2adc6a886731ab21d0402a8d5696332c6493e4ab782f62ada339c673156d2d5608b91fa8fc7214c97a46738ce605ec6a846738fc635340b98b5509764754424879b108e17242848c3f17ae047402a8d570616326407e8479256611dc09b86671a7e0dfc3394c99987e2f5c02a8d570616349c3838c99033e09ac1138231055e084435147e38e0e120c6ab800d17ad17ee2fd83f08dcf0c1c26886af0dce1bac348868312261f8a875c4d124ed40fe0c9818f05b9150e2a181ba995f167c2f4824b195d215e901831d23ba150442b503583e2177275fcebf203140968129015077e3b0a75fcebf077e4042774d0a9077e3ba2642c3bf20cd2bc6019918a95df015402c4aed8afe185a270c7a5104e1e8c2908399018e138420c4aeb86722f22568c7290a012b0e12f8aa8956701645304aa3a60a2f3419c8bbc8c3315dc9f042bd857a1862532c57b272d2936095834891d723ac64248ed897e3152475c17b150909362ee85db0d660932474c6f523a5239e01487592961231626a830f118920fe2b385db237a)))) (q (q (ReplayFast.packedGroup 6 0x199c16d8add00b62bcc55283810886422c8b3824b21510b6e02d84af10d105260b2851b0a2a13b406e842104ea204c22d874d012211ec2c688b2804703749fd83610046493420e814906921c044bf84a909420b6c9b785010a5e060c0b284f108b514c60d5822e89e3132413a42db86c2052406e8023249a0d244bf84a10952126c38093fb083a017416d818302ba14040b2815101ba060c184827485b70d840a480dd004649341a4897f09424fec297815d0e610b3e23394a682930374011924d0bde0d8406e827527f6008c21080dd249a052c05785b5029206340d386fc8297007c01280ce82934fec0118421015e052c0a482cf03fa0b6416d92288293052c05780dd004613c4a3383610a62060c17e8149132207f20a5c02301ba519c1b093fb00ba26640a680dd27f60d84a33802300ba26640a2812b029613c44c949998306112c04e44b189624922491d24511b10b3e16682cf245120be95f882f07de4d72399c4d3013220ba213c44515b9008e06e946706c24fec2138183021e248c27884fb0e66008c4f2492392460c24796492386c6248ca5d815d021e266c1398275033e0a9c189899893371cdc24d84a9094a264c277842a93330abc31b8635287e0b7c90894829247043c1a4926b149a244417c86370c6a4e7ca29827304ea067c15782a7050a159c2c3822e884f02bc9fd836101ba145413982750a6e067c24b91c9084e1ccc8e8850126ba4a5c0ae892303f926564ca8fb122d20fe48ba4425893e1094280499789ea10aa4cac99522fe0fdc7e1499587ea0ffc7dd4993a8ce0544011935c9323008c94b45ff9f1a17fc7c7498d8fee060a488c5ef069117fe1fa8f8a8bab1cc41f780ce815f0d8406e827503ce09cc9fd80af02ca058c4ca85d5069217fc117857f122213d427d83ef0bde479c0678743255a01940c18149132124462bf834902c605940878183131a127c27b89928bff02c420585ff13ca14d49df45d5932a02bc0b1816506c2037413a81e704e64fec38092df2976175411783290afe0a744cb84f507de0fb42128aed019e3054611874300ca244425549978e02058c0b285010942127c3fb897f085614d40c145d58e022654057816302ca0d8406e827527f602c406780690baa173c3d7899709ea2544215499780ca4fec1b080dd0b4e1cc4488c1490305175606e80b1019e0194034836104e60844189870129764fec057816502c64b7c4ca82750baa13d4398818302924dac0f889108e63019403491c90e61175638092df0856140491a84a10baa25444bf4995815e058c0b2836101ba4fec21387330a02125c4ca93be815f0d8406e827503e207cc9fd80af092e13b4251849f09ea13dc0a881831332265c1a4499986c20374057849704ea07c40f984a302a2060c27a849f094213b49fd8995085614d44bf40af933202bc1b080dd04ea07c40f981832552079c13993fb0ba6175c04292a5019e293405880b308b653841179385085502be1b080dd1332060c13a81e703e207cc13980af0baa46d42548a4d00ca033c05894e1045e1d3495340af86c2037413a81f103ce0a9c057836101ba09cc4cc8313133e03741b0845b030609d40f881f325524fec21584ef293d21a6283852900b621144a080d31562298ca268acc815f0d8406e827503e207cc4cc818325524fec43480af09de522a057c86901ba26640b384fd08b602ba434c36101ba09cc2d2939f10d126661b080dd04ea07c413987c128ce4fec28a8023019e01944cc849b099a132c4cd834905c647244b0899f8b4a21a24cdc515293d266606e94670a2a008c067806500d20d849fd84ab24d60574398c4ab0e5a1cc420e853680470064011802523ed265e4c98995a49a46b24c9c42b0a6a17ba4c8c6bb283249dc2d3806913d6033c058822e931b140437a91e692a314d422d4931875e4b32488c58128210c6e2f4824b06350cbe2f4824b01520c6e9dc832f04190c6618d831891972a9412f8af2871714b42848d4e85070a0c513899e85072444013874707162654498899711960a0a1c5c02706f20df401291a70716035c9ae493192221d1c4cd8a8b134618342a9855f0c2e0de496548cb889e232a488ca8b1262154c2af899b1332268c46589a9132624444ca84472696212c43e88471052207442280d3004e0df41bd860d0c2e26445788c190866188c50c864f0ca6267c4a88a01077e03944c64a0186f6009c1be84330c1a0de48ba84e50e5e0d3c500498d86f6009c1be843313263d043978a0106760d444c682ff1e15306601380bd08465134240898c95e3009c1bc837d06f610b421591650c46035c3278a9b877e3cca488c509004e0df42269207283a02f4488933f108a034ca26899117262632545d423132128664cd8951004e0de432786531bfa16dc50c93211329289e577893091bb237450cc8f904be232a500c37922b20df4013837b085a481c4f690d114020efc0728f249403265412f89e093db009c1be837b01d210b24f1c3bf0711272664e860d1529184601e8610937f094465b49ab954633924afc03b19ad186601b8618929702c49ae414b81c6052a43fd1e310fd25062838a0092731abc66a489b80e22bc2165c1e105950d8e1be83628d1313d444d40b7816e1a22492c4ef124924ce2fe94c090db111c4364929887651aa231c4b508c5) (ReplayFast.packedGroup 6 0x388a1b0c25d007606546f0845d137208f42d185a1036a0994090883710f249cc11441af83c20b941d781af0846037c22c42e59bca09740f082bd1c7e0ebc1b08e4283c3379401885e70f661dcc12e803b012238d40ca93cf1c1608ac03d80531c460b9471f857f03c216ac1b285da85cb38c401d81951be608ac4a68e430c864e4a15ec03b032a0a8c11541af835e379471882bd05c90ece0488e3503c2177c1b2c6df1c8d0d8601885e70f5a1f3c3d59203012238d41848e2303c216ac7708e410c7e099412292191c150c2611f93b885cb00c42f387b510861ecc41687730a46378422e84671c7a0b6c71f82e5075e0eec4518e3a85cb024471a80310bce1ecc3b993cf00f6382c0298e2303c234ba16dc0310ae219341e093cf0b86171c224807b00fa16542cc859709820f9c08f8495104a10620d7cde50062024471a8367035e07c40ec85e71c7e388c3d980530ee60af471e83c1143637ca15ec5351c8d0a8e23383af077e368c71d41af835e09d2148c5a505e106be2768497052214d46f98de5012238d427a849f1c7a0374705842d035e38fc99583c118c230ac0638b9c835f1b7c2ef83af27d6295201dc0911c6a06bc25681d91c4607c471f82bd1bca00ec2bd8031231a1ecc3b98053054609cc03d83c109e10af60d780911c6a07bc25642b78dbe1d32151c1af04df02441b38e34807739140488e350076119c1378e46852303a429b426f8dae1c6415e403b9c8239140d7825d012238d427c84f71c8e1b5c1b4800305460a5c70c8e33065200ec42787ab0f621e4c3c88cab04de040c2608a3111422014a698bae837b13e42768166835f38c471b80911c6a12b41818003069e38e472382db035e38fc2b880911c6a12b40cc87b5108621c43d887910f561e4c7238de10c86165499e85c105ee0c2415b866705460a5c70c8e3300760a440788a990206041413783b303790ade71a84f909ee119c2768e45056e2a643388ca506520a540b342b7897a378422e84670e0e327459c8cc50ce6332c09091970ec221141db80d485231c1c38c85e51c8106be71b8e47012238d40d78e23095a07d41818de5000600c41a78e390e5e390c10ac23f27721ee43d685e6835f024471a81e1095902460ca81af1c46063c71b82e51c620d4c04885ab05221ec43d687eb0f9e098410a8e0b048a09047218e3905e208a415b42f188d611a42bf92dc856f000c1b28e46842b38dc718835308ce085415882f10266089c049409185ca38c471b83531c7e15c40cc87ad0f9e0244720864904cd02461b08de508ce02440a2c045298902461b08de505ca38c471b835305ce06542338e3b1be6089c25680931c8e051404882b686c30b94173819500e2080411384ac85cb10741728e431c6e0f4c1a6836087a706bc71182e51c864ed46f285af031e0b9c2358469093e128424b83d30be2159c2bf85870b1238fc72286e91c760f7c36283bf1b2d0f4e0ca83d2884b17c431c43d3845e000a172c425083a06bc71183d31c7e16ac9ea81cb0f3e3794007804f0062179c3d9877300f603a41d78e3d05ca0eec71d43d3884a107413a859501c603a41e986411c7910967238623035e388c27a849f03b6077471f859507a6190471e850308661092281c4f70942008c39f44f181d238f2212c53501d2115a1e9cde500620aec3da88430ae2119c2e085c30d8a0ebc1df8e45258e38ea15bc3f71c7a03944a841bf877e319a0d7c46705221ecc3b981af0afa15ec2b88e3b1c8a38fc1e98df31bca00dc029807b00ee0ebc09a81bf1c3106be0d782910f620adc71d803f1c6e1fcc19583531c62391c0118e0b1a1a0b6e3978e42856f1ed442187b30ee6119c6f98037056e0b6c6f2805300f610861d7838e85b711ac23383d31c7e166c16d8e3d05ca0ebc2e185c50c8e1afc3628e471c82391438c94ac85cb119c1c742db88ce0f3c1c742b7808a01246f28e1900a60b6a0d7c1af0f721eb4148c6ed1be506be71c82b708ce06bc3c987ab05224a540dd8e3f0a72463401f80311c760f4c6f2429188ce0004029918d057637942be8e3f07a638ea0d7ce39056e128417384a3035e0b9427c84f708d611b419382911c6609e413d80070a8510761b68e4686c338e43978e46861f125c28042db806204d49f6918c8293103c057d3a700d31ef43c480c880474fec0a48023015e03741b080690306112c299872f105d01a69fd8149074a01a401180af01ba519c1b0817709a60c3c20e827505b602641ef872d10c248a490694c50b1a468c391874c861f1ccc79342db894629340ae8ad082bf0ffc73f414986c203740348149069205744c693fb00461ca4212872f01ba14d421584f50ba905361fc8e82829301a401180dd015e0d849fd872f0e52057c0c1812b04e609d422d82fd0292043c0cf8993029a07f20afc02306c21ca43978069015e0374a3393fb0a6a05dc139827502924a0c17b819f03f9052606e8067252e4dbc0598425085501a601180af01ba0d8419b80bd0a06145428d81650a32060c034827304ea1aec3a68895117635540f282fd068e1ba44a5822f0cce1814562805b232e211442380d30b9220a423a815f0e1a13a40b68a5e80d30d8406e85150306146428d84ef004602bca3393fb017a1cb439781490856279495f8499075601a4058838f039e09d43a6830f0dd2)) (q (ReplayFast.packedGroup 6 0x21c627a892481ab130406a463184a218c2434c7051219217e17582ef160918be1bd837d0c5d0b361668ab6904320842004859896e14a2419c6b305f61ba23a9c42d004d1256306875285ef0bdc41943a190b20aa2092c75710aa04941d08494909f213c171485d8ffa26b242cd195054d213e255883d84e246da417ccb30cad20b60c7818d03ed20963ac812b050203ec171802927aa083c2d99229065107e60e081f8901f1a1ca2047f995862be23f5c8a50c2630523f3cfeb10be4262388c71123a91e7612f8b948f2f1bf4955475da59e03423aac5d71a011d4e222865285e3097c30682f08e631abc396d383254d1ca627784fb0e3d1c9632090c48d971d5451846338b0a163c374462f8866009a314c6af0e7d186686d83bf1df9179e0bc805a8bcb02dc18c45db88824e022eac3f90bfd171e7b990b68b831a9455a45b580a6166c99845a3a14a09147f345a18df60ca2279c4ef09e602e22ccc7890fa5165e1bd837d0856009a285c2870eb912c628584b08b1b110c1c084048a4f12e429342e189461284170456d82ba0c9a29fc53f05b9150e3148481050214fe2d781c88a7309c49ea452f888a29fa0e4c1c903961aec48d4503825214fa278c6a528bd12f61448664890f38948ed82c48573111415c43c58616025c1e242178dea1d04390416184324b9410b81610a01116687e90bb069e4412224caa31356347c19f8bda85930b246568c9a85bf0b7c37c91ee883b10745908f291651107620e8c3905da317220ec2e91e52310216bc07705ae4ee220cc24b07a700b439243b783222584a02406580ca033a1d9c1d705810d9e923931b095e12d45c54365a6b62ab21b0c79d0e19004e009809e85e3307438942e58d5e13340cd85810dd5057e9589088829b05340af8e8a85b7091413242bd857a3a3a164c2ef195a2cb215ece950d8a399a151c0a50c3109be52381ae84cf11ac23492d68457215c3bb41e188ce127c24b94c51b4601141f0414d87ee05320e6ce8b0e163a320dfc57b231906b60ea93d482ff15049c4409b8bd200ec32185950f921fe43174091a45600ee11c93ac802b005470e84f909da4e7427c84ed02ce005470e818d012205fc256822d037e0a44721817f002a387401d804303c206340878179035a026c7058e2304ae29c20dfce3502fe005470e81e10942125c71f81bd054a0734722417f8076078400a8e1d09f213b40cf830303aa07b40b38e3f1c4638d400a8e1d0942128c24b82a5053239143748e3305c61b1415a8c9a807707841a580151c3a13e427b803b033e06f414c8329037e05fc54441bf88ce024a01dcdf31bca00b404881e10696005470e84a1092e12b4116803b1c6a06f415282991c8a38cc0df8e3f039b1ba43628179150106fe00a8e1d0356063411586bf0522390c0df8e230b56005470e818d0522390c0488e3104561afc32e846b08d2119c2b385e30bba202c1d78e3b06e615e4133876d0fce01ec179804f05620732133c18b0f26216441e807b0ee61f4c130862b04cd06fe0488e31037e480c18441bf80a6005470e876d0fce01dc1798135056a06fc70c422b812238c496286331c86388c0d4c309047e1d4a0d2c1a9034a12b20f0c0911c6238dc00a8e1d09f213dc0de8299053e0ca471a83530006067c622409b89f213d4234846d013506ee15a8c38835b035c243409b80c200a404d80d70171024600a8e1d0122005470e84f909da4e6c0f080151c3a119c72281bd035a07440f181e71c4638d471f856d0d8a202c71f859b1bca014c00a8e1d1c760efc2e2885d240606ec15a81bf853238ca0d6c0151c3a011c7228de5093e128424b91e9053e06b471d8e350b0a38fc37483df0d8a06fa0f7c17300b5078601d8e35002a38740f284f7094213b424b81bd054a39140f08def27de162c71f86e91c6e1c8c72086c50e1631ea0f0c0151c3a02462338225101639046f983ff1c7500ee00a8e1d053e06f200ac015012238d401d81ef01c606561b38274807700ec0ca8226835f166c4dc411f8ae2166c2e140159bca07847058051006200541d793e90bcd00560d78e3d1bca07847058051002a38ec1dd8b4e802b024471a811f002a38c40f885df0db239142bd81e11c1637940188583223240d471185a51a1a390a0f0c0151c62037408f80151c6207840488e3503e209d20f0c01504de38c20d7c0151c62024471a8367023e005471880911c6a07c413a801501d238c208fce3f012238d46f28031002a38c42b885e70f661dcc3da88430076065408f82a3045d047e08f8e3d00f601440298e0b1c46391c07081d906d209d208fc3c100f601440298e0b1c46076490c82c10b26390c32085c2802b379401880911c6a179c3d587b50f5a480c42187cf035e38f400a8e430c8a0c241328e23048638e41658e3f0ae20f049d540159bca06bc71e80310bce1eb43e787b510861ecc4168773012238d46f0845d002a38fc2b8864d07820b6c2e185c704ce4f3c03d807d0976166c2cc85971c16047c71188372562225c3cb884505921b2c9a391d5232e355c71940159bca06bc71e80310bce1ecc3b984670b4a0784178818f002a388c029807b075e0eec4078e3a83c3097401d8195045506be6f280310bce1eb43e787b30ee61eac901825d086a07841d782bd1c7e0b940d78e0b00a201dc25f83610766) (q (ReplayFast.packedGroup 6 0x89a0e1c445290104ee7d0800f0276453a0afc15f1f42003c29181c3020e450a0e1c0e708b5057e007852302be450c074845a82bf3e840af81c322923c74007843526d20f0422283f7084e2b7c89d85190b120e740b384fd18ca0374217826b2531076605480a507c6429a0e1cf1d005a003c291857f282a446485390890152014c0e1914308b6114c070840d2016092406487850ef246ea0e1c00f088a110456f8c6504d632fa0afcfa1001e453c09d815f01d2450a0afc3f9229d04ee291845b07f2450a083c3f907ee453c6ac913a81e30fe41ff9143079e44ea00ec135020d003e078817b01e2003c00e90cb02fa29dc53f808984be29c200ec17d04e9003e078817d001e432c1ae80f1003a145440c80d1201624cc4c881771482132c0ae8e790e02140405b832901121abc2eb8939052e1baa044c13b0ff100761ae826308aa003c865835d01e205dc73c801d03862984454813b0cfd007622a800f21960d7407881770a2a057473c8a410e021404044833703861fe417783550ff6034c0af801d051626420afd0cb02ba39e46a590a702be23aa0e1c5150ea9007628a815d033e021c0fd905f071e44ec0c2803f0f661dfc8dd8fa0801f0d74078817d04c60d74078801d0a2a003c40c80d11266402a007c45506ba03c428a815d1cf21c0428083ef0112003c26740898e02070a007c5151cf2057438085010046402c027800f08aa09cc0cf81fb20be0e3c89d857d007e250c844879f00c2452478e8bb1169d00760bb851502ba39e41a582730e02140400e84cb103221c406885e52016429c19480891cf2067c143905f02620c5c9a2908881131c0473c850110e217948538019011217ec1f88f1d22a24704104914f033e1f0c337905e803b145473c815d0e02140422a801d03871cec940841b093614da00ec0232016115428a8e7902ba1c0428083ed069609cc462801f003a003c0bb819f03f6417c1c7913b0afa00fc4a190890f3e070c0ec921112710766030834b0f3e45245d881d917a201646a04943862e34344cd41d986961e7c0ec8061229244045d882e912862c2a4cdd151214e106c110914312ef453c465c3f91f41231628a815d1cf21c0428083ef099d1d564fd86af1c35133e0ae92df2976021c014810b23ed109e1fc83f7133d0f8e90d900a84db088c1f140f186ba098c13690cb084e05e44658059036e0d744628fa102ba39e438080f101be450c1fb83f92276453c2c48755099e1abc95592a70a3650f23aacd131a2a193422187552291252e21191c6899f133c12f8dd881e30d748658179036e3e8473c900b014a05cc4a5823d02be09140619089214e45445988313251e1cd4007808121ea3c74075818b005a386c22691bb0a3205941c7877b207244ec07883730ead252e0db8cf719be2d1c02c82e91a2a0c2c88048cb98122f1412f8bf0836f06dc62c426d884e0d744a5826d118a008c1ae842704c6252c805826b1f4239e44bb80e92286232c12483f9214e08848a74977929609ac61748cba1124f740e3849b12fd109e1ae8977084e432c4658ad2918b44c44628263299e326426748c5978a2fc419c826317a9109e4bb82750306299c4d68af30d5e231422d8427228525de53387b71359252e73c883b1355251689d8925924a3e82213c443084d250e02c8b7a9267298454f80c7159d246e30293c68e5b016463a44cf80b236b220fc38117850d76396927f06b9102ea38835686bb1cb420f835d0816133c0bd8aef159119fe02c8b728b5b016452944cf899e05ec53086f5123625f42f7862314d20cdc28986f50e4218144d7866713461ffc400885310fa29ac4c882ef0d92194c2718435099647ea271ca6314d616fc53444cf82f628ea205d27f1336146c37a87210e3e161c0c18bf11812246c2f79299178a252c5d1435d82fa0d720afc233046e08e40af40b58bee102c05a821c86bb1cb420f835d24fe266a1aed2e70a36318c2c3866724b21bd44bb8e79162225144a18bd5178a2ed43f58933214e0d7493f8c0a86bb048419b82ed23361a94880889706ba1f8427190ca883f05d439686f50cfe133c28991fb0e4239e448d85ef283216b420f491b8892246a33fc1750e5a26a428d84d5255a229c35786f51cf21c8438f93830cfe4a645268349286e12ac48b85ad233926a64d48173135b2bbc57a499b80b23612396c72d133605dc4d4c17314cd266e396817702e601644cd914f15ea1354398441f8be2107a396c9a90e5926ae30e8999229d26a60be94c28e5b26a4396817b17c526a6396817b1b06361c02c860d229e361435792a70b0e16249c1913b28661344a468d7a8e5b060c3968a5e8d6b15c435a49a386aa29ac1778a3a8e5b01645638acb0c1a453c3968ac888ab3cec22a91428e5b1abc266872c933f453c6d1913a93372bdc3068af2933334cc54c4091a31e162c8539385015202448a84993962201645c54327a37a0c9a4c8ca5b04be29a20afd15102be402a4c6c6a505d61b324a5c26b1d8d24961ff914e883f107c31c491b869244c2486c6a505d628ba45dd1cb06b50c9e980832691531fe456b487189fa21c21b4c59726850ade1b482b6914715bc4f148a181c24cba318c6410c611c0e01882ba897b1c0c25e42e58e8e0b9244ac0d7129520b626088a88ddf20b4377453d861614f2373c7490dcd) (ReplayFast.packedGroup 6 0x89a418c60d246d1f2e34882ae8dcb064c93140ed8e824ab407686e4890f1f6c3dd84868ea7199c41846ad85da1d4a0acc46d02b104be01691ba80df04bc037431783aa0c5a1f1c6ad07c50bc628782f0876f17f41db479982421e6220bc4bd0e2a1ba212dc25b0f96105a41ed19700b520ee241805a824b215435481248e2314243884543868e150a35bc6830d6d20e6047804c902b117c28688148ff33cc454f47a79f0a1e9c87747eba1b61f9e1fb8f848fa73a1c74b83ff1c111ed67978eaf07fe3d023d3c3ff21b51e16359812b06020b8a16cd453274a0b623bad0b5220e1924882475595662b5a130c7d304c11d4e35292788e3b1d9c38e860a8e77047412f850f067a0bc427487a68d7b510c02d44e5903a20a427245ad8b5a28ea340c4a7107919fe01883c10cdf4fa4381461f8be2108c91840b381a24a5c059842a88ab115430f4631911a2bca312c0331145056628d81590a01187e89e8f17077e44ca2fdc37b06fa1d4a2fcc51b2841170e30a87ea8b6b075c2c2824d849a4fe211cc2390fcd168e0eb83d7008651fa126c5ab27a201b4126409f8086018418b86bd013d15de69f86308ad7008c89740638b4a252a02fc05f00c515060298a1a849b01ac126453b8b5e4f740e5801904c64682267c585244d11e684290a10496450222ac455226a0f0478a445587720eec78c44298dee4bc42fc44278bfa48c21f8c5fd238e189410e43e38d0210a21ead1f3035d0e762c2922486bb120c4054323877e4f3a18bc04327fd0b6643582e285a7128427b873680cb02c4032426d94ae29f402a8a80849f0c7465742398b4608e411b9008844708fc9d041f1875e0e420b0c5f104420b4c380816083b300fc0ec419583e20652106c051019107668f2929c823f0fdc89d410787ae057a081c03127821c0a048c3cd090900763d682ba801f3e8408383af012244ec0078589003a05141e792652286452408f8103214e02a412790cb0c9a4e3c8a881d904ca1f443e68751063a083429d85410b85076611b8233201642240ea82c0823f417c048913b003a49948a485711f4200dc08383cf2286003c0a28519008a16241bc83af03b2432c326854727261ecc3da91510efe210c2f891bb0176047c2e1900b014602a4844859300ba1a24853818f234246cc91a41d98ae23e8401b81d927c1040e2fb822323c6187a00ecf1d1f42024489d8103101600b4007801d0176028c054826d214d040e7d08f1d005a041c1d7810320be1bb47d0409b805a026a13ec02d04e346ec09dc81b279d03c652a88650b85003e0838fa1229e03c48a7809122760de408383af1f423c74016813b031a012c2c8880b1166003c8658271201625dc8a183cd229219242b585b505b1003e048913b1f42041c09d8591009622cc405818d1e3a0de41d7800f0a4639e44659143079a45242b58271201622848a8863b04fa429c8c582d9a112019c08b91f684fb087c058832284e3024489d880b1f4200b48dd801d8ef61e3c23788c1022e440400e903882773c7401683af20be15dc081c7b301371dfc3b993a9017502460838091020604ec7d090cb07fe453c13883d72292003c291918f214e02a413e900b01b64cbc8a88239013509f6054803923761dec3bb87bb063a06bc01d908904924542138c35d1f4104ee08180910276453c2c5824f844a37ba09dc091020e03c47d0410381223e8401c8107075e003c291905f0afa040c86583f722860f5c8a485470f661ed43bf884323764eac805915101b64cba081cfa1020e02441ff914f03b2417c00785231cf20fdc8a183d50206429c09d915104fa17a473c81850f56480c18e8caf041a422412781db24324f6489882d904e109f68a8857d1f4200e4805920f041104ee45093b52016422442b87ab0309040e110831726e502467d08107075e040c8658f1d07fe453c09d803906ba02448a4856f04fa1dec8dd80bb20160014054807b214e1dd411191df10864eac8a8427d8ea21dc49d5807b279e4544029900b129a4222048cfa1020e040c86583af1e3a04ec1ae843507fe453c01c800f1cf239dc73d918f0122429c28d80a901761dec3bb91f1063a09f429d85eb0bda0e2428384af25b2211442388390b92054c0b380fd08f2199c38f84fb1f9509f60549389041a422411b85ab03ae4864805413b9f4200e482f8185169e1ecc00293bc82073c747d08039001e148c73c813b124a08942c5929906ba410c30d851b0be617d407491c10e3e115c0ad816305420a6ca4a9039252e440487a9089026a09f43c5810286bb0fdc8a1413b9e3a3e8401c905f0afa0ffc09d914e862f20ec169413b83b202ec3bd91e5272d01a605281af00ae01a2083cfa10276003c29181072286039422d424983aa4eca0afc5a502bd07ee11e80c882bf07b4938413b9f423c74016813b03f6450c0af913b090a037c80593c30491057e7d0815f21963c740fd83ff229e450c09d802d001e148c229840d062e463c85380a901761ddc18e878300764544211900b00a208dc06443179f423c74016905f0afa46343d9877f2376037c80541fb82be07ea124c6ed20bd07ee7d08e7912ee0fdc89d84851b46162428c839d0f1a059c0ae80b5044e48f430e413b82be003c291813b03f6116c8a141fb9f4239e41fb913b090a368c2c48519073a2a34a4f878d016a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4c3bd8c910176111c977434398fa097c33942bf8126000c13984bb0a3a04841748343232e1d84422884910a2034c3f0879b100a3154369833b233251341ac8157030e0e7c1634187830e062c15f439f930e333c4b742c780a203fc01787e108be048426c875f0f0e1f7c1cf823d0d9a0b1a1cfc7bd00a21f8406486a7106e0b1c1cf81b88d4f1f7c3de86a70d5209fc0dc82be8da72edc139809300060d0c8cb8851100a333c5d5434384e612ec049800303de0d0c283852910921e6c62a80fd0a32527c5d7434383de024c00182e9024209cc25d833b00aa124c47f813d005e0d0c54c91d50f5221140ab815501a60414a26878b00a2120c4c4898b0c411b3615f86a704fd0d0e139809300060ba419d88ff01fa01544378cd106e23222049d2e3069604cc049851908ce05741a190b08c3b015459d41a7834e1f2a2f3c4412511100e3ab844107021dec20145b988820e04201c0bb08050d86257850506c11296217843107da12941d59211082d09ce2dc817702f628fc2dc8c9d04e6179c30e80030a2a0bbc64f80fd293e1b9c2dc42738b7205ec1398747152d09ce1398c8b0b7109ce13985b902f648ea139c71d0da6187400185b902f61b9c4758a8704e6097c54a427380060ba438089fb086a05ec35784cd193a1c1c28a924f09ce1b3470d827313921cc4729471d8b72098c373c17b15111b4e59e85b88d9b0474a06927d151d18760be85b98c3a16e4549461d82e62a4a2ddc5d7122916e65da85b90b762e4c65345bb8b76187465345bb8e0e325c19d8b3705d2260c4c2927f199a332c36686a506760ba408e87fb0ffe034c3f088530f364664a2682c3121e46c48cd92b50cbe1e640ab8155018619742dd802f10ea1b4a30ecb93192e0d2c54c84ad176a187402c8ccc8c3b2ed40018b3705d2329c19d8707023a120c0f784b50dce0d643ff81830f36485430e46e7943a000a363c48303dd18765c98c9706760ba408e86c70c3a20d440286cd943a0d62363cf531982332c38e88ea8c3b0c2c24181ef197a12c41c08667055e266430e920b2215105e18584168d63199c385882e8bcf07bc0bd94d9151107be02d81ef02f6330a0f7cbb303de179c00141ef8d8e325466286b105d207bc59a46b18d8e3254641805b0676269c40184d70d611b1e5c98ca48d6305cc59a469b8d4a48e228bc517299917860c893008b3b29bc87891850c9a460228fc0e912a10dbe038836581fa1b0a143c19f05120a1c9a0859c800f05e40034345804e11342cb4269889a50b20e2c1c315ba110c579414b829618ba003c00724fe001c92c82688347068c0d081c484d30d141348a5c868b05f4003826902ea4b9c3338a3b14d6299c53486a505da4dc2134c269000e05f497582c484d3015400392eb15910086458814b0eb9001e0be80070a3e2bd401083450e924d9453e40078a3e001c1b28afc800f14240108007068a17843db8749127e0dbc311817504ba09a451e933f109621f424a8ac68bc300845c98ac90a3f008428f85d397262b1228fc02105eb2e4c17a402182fa008226cc10101fe1d5a1c5c865293d021e25887532565008601080870f6e2b12043c021010e1edc5564087810e00841b2c7b71595021e01087b714be120c02d8087024214243a487b706964cfc46b88d311aa234454e8365108a1ea424980d302aa055c0b791dd01862b043738abf08c61d5c3f8832b001d021e3db817514890086010838b1592045c00387a10a32119c0ae8c130e020d0c8c4808705120a1c96f8211110a22dc462869b26ce521a010c02114ce0164010c02100aa2972010c38b0042015453684b90a32475442488530f36208c8d8865f098a16dc03893870bc10e2e1c58af5060a0e2e28f8afd0a3e29ac28f8ab902ea147c1b384d914a614a4423881d108a034c1a588fb11fa2be4554886b067e139c274815502ae1114306828b0716101c20080c3065600e4946451f80aa29b402a851f004305d4010451f924a29721b0c60d06c24d52243c647218911962e687628747532c2e988a2851f46f43ac8029064a0a3c193436b8a9a532a183c6b109a21b1a003d127000d0c165778a668607015457b42f580aa297a162cd8500b22f8a003c30705ea05e40038ac902f20c0c539817d06060dac18282c500aa0c0c1738a69022e0e8c424928b14d90e8e28c885310da466ca5e8b9c860b0c1451d830500aa293a162c179058a0c0c1b5c17d14f90b1600382c502f22b22162c3050606001c17381790a460d9c55686a515964754424885325ea312a003c35f058a001c37d815d25c10b16003836b1845001e0be8179000e0c0c53e4297981a01646ee41b38e5a2e8a003c2f5000d03bea3a88ce800f001c0bc8a6d0f6e01544654007860e001c0bc835f06d60b9c6099281052e126c34f8b5515724a2c02a88490fc62f4a003c1790606239c173836b1502048425d851d06961a9496a928b108a21243f088530f36466c3669347027a00bc007832b0e121fc43f687db0f1e121c7128105058a119400380ef03660354416851f0745249696a805a91cf05e41828a530043015451d4019804a006400880211189232e0bc8afc918b0c8447348a3844e08c410886168d8712ec08e86c3267d006e22282b926fe2362009c01b00252286a248528911b48a439f486b95723cc455448658532) (ReplayFast.packedGroup 6 0xa1e5c193031a043c18682a685d70f2c0014287a91e302414385dd1b06176433986a51b560bac2e18667050e146ca4f80fd0aba16c22e1c2870dea146c38f87410b85177693f8dd8850f16c42ec8ddb1b060a1c2fd8c73000619cc09085dd033e0c2c2f08313297e2bca2fdc5c31811178615382a901fa045c33393271b9d0a1e60480031b061c040998a25072a462400c821118e6170c1858287030517766d582e90ce617665c98d828b8701646ec45b1971205cc57944dfa93e03f498f84df0f7d165e5c986728acf114429f86e8849f480c12744a58bfa0d5a003c00709490a1e00382868347001c0d14563800e1782147c007051d157e00388c4882f001c20b42d9800e0b62214c0070851156e0038796864f001c1934553800e20922a5c0070b850b7e00382de8a7f001c8f643b7800e0eda29ec00723c114d60038a908987001c29e407f800e01fa256c007107d1256003891288f7001c3774469800e48d2228c0070e29113e00387588897001c9674433800e1be21e9c00724210e7e003868a8233001c08c439b800e30521c2c0070df90df600391f686f7001c8d94379800e46fa1b1c00723390d5e00385668053001c0144345980601646e84343875e177216ec2dd038214fa178d1a50d5e1d32164c4d50dd10b1e1df83d2850708ec1e941dd83ba0932134c54b0c6108b617f827484531c04a5d4217a6fa000a0c0c2290005052e37d94ba819f41bc839871920e90276969884502ae034c013c2c728990096003819125e5007e25d811d06760ba4249813c802f214c4874007800e05d40a58025004e157c2ad85530c2e005c00f85d9019e27844ff89f3088616fc3069179013a460a067c017003e052c067837924ae1464261821700aa242449e9333128d0276227874c803f033c0128269004d005e067837924ae033c2618175019e00943a69439019e00941bc80170ab6154c00f84c5013a07142ec845b22fa45a479c83bf11c1052e01280cf0a32045ca4f89d4819f052c0128027019e52bc228844b06c5033e0a58553004e249c067891f1379033e0a58007004a0de448f81811472288c51b85bf0702110c0679162830300944e789d5073627020a5c00702ea052c4ff802513f2279c33885630aa61a742af86170e9a47fc4f9414b850608b40a58623042e0604006894704be12e4117d1d5109621f424a422d8296188c10b81810972001c51b9355088a097c425887d0caa49b44b685b7141a50a4495837113622e4c4ed414b8c5e165c06f814a8303085c012800702ea009c1bc855f0aa6288451c84af0c2e1d3451a928526aa183412f884b22ea21f41c084951416188c226814a819f14d48b840078302001ca1180cf0506085c0018507004a08bc4a4893b128e097c22282c9123608b2164c02512924de4a6b8623068a24f2117c02500aa2752116c055125d086619b87390d76112210bc025142a28b20c0c17b019f508c46b40078e8a001c2af85530c364db2012c0cf004a27b401280dd019d05e628d8216804b154c2af802524fe185a012c55f004a0864116821d019e08640bc8181278e258a0c0c0cf02e60a0c0678181278e2e4c4b5896912ae0dc448542198abe009410c827283df3be41df90d68303033c013855f0aa6113c266874b0bf6165c30b86af0e8e060492980dd273e09ca0bcc179019f033c28a80270e8e1abc4fd84691c36235a0a0c3b91e45033e0ba818306c605dc1bc9257004e0df41bd8025003e10d4a1b814116ae16dc06781ef0866188c47c8655110248bc1174273845a000a117c05b25b223ca0f7c8dd02eb001c0014093845e000e0018a99012609cc0ba8a3f14b201549308a9682eb05cc0018a99012605d4139805524fe2cea0bac09302e62c02001c175000605cc52c4003800607bc0ba8273001a120c0b98a9682eb024c1398b010c3a1b1c001c09302ea000c59d827300aa2c02001c09302ea000c5c98b2e8007024c0ba82c925b6000a164c09302ea2cb4357809302ea09cc8cb884501a61424580919909ce13a459c860d0592199c1b042c984e6465c423881d088a12b4200830b08f60e04599417584e6465c425887d108a034c0b9817514b2000c02a8a970d5e13541868a9505922a1c19d919909d22a14222836105e2097c35842c98b622a2215fc4b90d964a2a076c6910c660aba049c0ed1726024a076c0ed25c6000a076c4ad04e62ebc02a8cab057e024c25d82ff0592034c422919723aa07bc54c868d01d90b26544827309ae220408e849324de05bc26f815702aa32a463f825f04e60154655927f1532120c0f78ca9097614a442385c9023a25e44ba860b0186328c7a98ca108c61d7c16486270c560e1425842c9892a09ca15fd46f175d024e15f82730a46024c81842bf857e323415f8273175a015464d86c7057e2eb408e809304e6465c42280d3068649bc0b7815705910d0e00191cd17590b2605e8273232e212c43e8851100a0afc049800302660e7c40682c919261a9c64d927f06862a641ab870b0ce610fc329862d18f91a9e139805517590b261399197109621f442888052566324490394c90ce631f4972862304be46241ac84950e5e0b246108a98873f09cc8cb8847103a21140698505057e25c44b98093000604045d6811d00aa49bc64d84e724fe2a64256867318fa182c0618c9309b2)) (q (ReplayFast.packedGroup 6 0x3d447e80f324fe240a079c8f102ee22e408e80f511fa14543a389fb0d5e23dc38384cd06e61cc43068e9722ea235407992811c36202c2f28092829b2e4c46a40f580b222fa079c74713f610d4357837702ba1c04167872d1192106c97c88e281cf05346ff8e0507ea380205cc46710150056233880b01ce005405c80f31c9e0ffc6fa40f381e6005405c81bd054a1d72079c1bd053e067c00a80b9057a05d462f83530f0d005607381bd05320a9414f83af031a13dc235845d09da1c1c3918363231e164c00a8189035639847258e631cd6378c72b8df906e615e432e80a900720ccc3f887ed0fb647c44458855063a151413f83890cee17b42f5820501e603d423886a509d608d4119925a835713dc0de8299054a13b4391818d08d60d8c0cf829f0356128425182e302ea06ec2e583d6837705d425084970dd20f5a0d5c4f7037a0a942768723231e06342358363008e127c24b85ab065d02e607380b9002a463c72981bd053e399c7398353054a3a5425084a3053206ec17182e1033e05d4233853b1d26502407380b9002a463c72981bd053e399c7398353053206ec25084a305c6067c0ba82a5092e1ba46978e15048a30a205cc4a1094606f414f829903760b8c15880e70356067c1528047031a080c15980b91cd6399c72b865d0d8a09ec14888631cd21f1420842b39caa3924729865d04f637d443180a90f8a082c2f18616817306f414c82030942128c14f81bb05c6067c1528047075e063424f8497056639cc19782030942128c17184f909ea11b414885ab243202e416c8660856712841588175031a119c24b8353056a397c72d82b30dd25022159c4a109460b8c14885ab1cba48642f482b2856b0d4c2a283fa837706ec15a80148377039c0cf8175037a0a6414f918f1ce6394c7338e5b06a61c2c0dd8e2e8e17127c24b93f927a60f7a362c49f092e0f7c1ec87530eb10ad60c681bd008e0a7c1528299033e039c15a8203093e125c9fc832e85670acc70646619cde37ec6f48e751c1e00e4054803b27e24f3a197c3df07b21d4c3c542b582ea128424b82b50dd20cbc1ebc10f08390cbe25084970dd213dc27c82030652119c7358c4b18a619c462842b5840609cc0ba8291065e0f5c15a8df91c96398c7358e571c4e39a405483730af219742f4885b0f9200ea15ac661056a1b143858df0856b13dc27c820306520ad2385c6c51c560fdc71646c586a608cc61446619c9a37ec73a86611ce10cbe38586c51bf638a46f4832f1ce91c2e6fc8e271bce0cbc73446c582ea13dc27c8203065231141a982b59a9a30da073c1ab033e05d40de8299054a0a7c0c684f909ee128425184ed043e0894194872301ce1c2c17186c51cce396c71782b5186d1c2e24f84970b5634849da827501d20f6a362c7870942128c17182bd0d8a1c2c3cb83ff1bee1e3c6f847979cb238ac3c7c2b51a551b1674283ff1c0d0af66fc83ff1cc5039e0de82a509ee13b4112872309f20a6410f8329053e039c36282bc81cf127c24b83d907be039c0de878b833e1d6603093128d8b128424b86e90f0e1e2c1ff8e071bf2380c3ac86c51b191e2e25084a305c6125c3748e851cc639647158e810e160ad43628d5a8f0f39bc1ff8dfa857b06f414f8e670532396c71782b50942128c17182a5093e125c1ef86e9057a0794620476386a631123aec75907fe3a143858e6e8eb337ec3858e068ea713e427a846d0106036c05c802883cf079c375452f8a5e29f23a5c15d11691d2625d919103611d1617492448e73188c30293788d5712ec355448987ce10e419e80c7091205bc246849108251cb63a392aa8cd3141c334434b8696060a2b3c6e50acd17369b0818083f317340fc46618c8a4e52034c23d00d112960c884a4834f0c2c0d34193832619841ab455386f614020e0c2f90aa5027e0e0809e864f0c841934721869e439238ec05b07022922219c4330e410e3e6d1880b23a60e3c1c680930022527c9db4715a82e016a37ec19f04611bee0ba8ad6802746a400983688df3068411846ef8226042c01446e78216044c01246d383e6036413a4545863a1e4c13c827b00161514105431580a60c54184444f889e0ca2252c5a509490d6e1ad870f0c8e192c45d435b915622bc42988050d9219341ad46cd85024942365c6b305911b1e3b786b18ef204ba244c0d3108a1e9441394b50912323a0fcc2ff03f102861d780a08d5341a41df8ed88d4f037c0c1469d95a6111456a468d9026060a047c08f00510bc617892c28d171bec2b6453b8e5e14ea319c81b0a8118c632b937f0a59159e24b846b0acd18be1bf861d8fba11d230dcb130c362e4452887d7050e00345c78b63164e0c2c13583a3972617740cf854d0745186e93f8b8f14a218560bd8055050d184e21983630e45000ea5f80028a2f145c00141a38346000a2b1c56300050e2e1c58002851f0a3c00143a38746000a00cc0190005157e2af8002864f0c9c00145fb9962000a2a9c55300050bde17b80028a97152c00145e1a21e000a298c531000517769e3800280ff01fc00145d9a8b6000a2e1d1d700050d8e1b180028b63184c0014225844a000a0d0c1a10005087e10f80028443088400142118422000a109c2130005067e0cf8002846308c4001455d8c2a000a0d5c1ab0005089e113800284d709ac001420f841e) (q (ReplayFast.packedGroup 6 0x489c1d7914f14aa47d43b7914d0f5a299202bc05704ae02ba035c06b049205248434249a296114c78d8f9d02be019c8038ba721460726104845d0f8d01ae035903702be052484381d10b5e0a7c14c84bd039105262298f1b1f3a057c0339007043e10e4851406d80ae095c0a4406b82be038c0af849503a22e9c124914521463e74033900701d244fc238914b276201ac03683f7082244da24ad0871f3a00d40339007014a057c10f90a310ae4812229c0e302bd0fc60718f1a84931614739824c830303a489f415f8302019c80390c702be452c1f88f1b04923e74052802d0176485c16d42498492057c1c781d704610fc612481d5046109260339007218e057c8a5824504920e3c6184249849206060c09086849339cc2da82308303019c8038057218e057c8a593a70f7a1dcc3c481810c8a44fc0728f1b227e019c80390c702be452c1228f9d014a2954a3080c9075e1034229418180ce401c0af914b0b3e4e2c863415f9ce6057c84382310b6a08c40af908700ce401c8a282491e3601447ce80eb04e64a3c2268485226e0efc3638a1a82bf057c7ce80e51e3600b403390070462125436393cf075e067c267415f892a16940c0806701d608c4139815f03da16142fe84ad07e1064e2c08192897b1cbc8a7449b84ca431a24ad145092a3c6c8638067200e06bc90187cd047a039489f864d04c912568638067200e06bc3de8773047a3e741188a55058e0ebc247c485226d019e06f806685af014c11f82d680cf453c89f8f9d00ce0a0e1fb913680cf035c78d8f9d005a03741398231218e0604025848f075e0a0c8a58315210e019c0128591009622cc085837c8507123c1d780dd046216440258273016206049cf8283019a1cbc31b828e850703741398f9d01ae3c6c86391c70e5e4a3c2d2912f210e0a0c8a2448f81ba12141184411890a202c2088860859305cc5a241518242097c4618339183d04a6094805f02a108ce18682c8837305cc30d417f80a608cc0bf81b88873215c3bb812e85cb02a417240c5887203148e7448784d60802238c577041111b617d83d3050a0aa2232d0c30e4a4322230c5550ac2185c0c0445d8efe04ba208c49b25810fee25e835687eb45d43249170828305047909155077e456a0a0c1411e3e0f048ab4141877605021ebc607091d0ede342869506ad0e8e1d1864b090d0e8e89e864921850e3e86391450c86452a1c4c15d06f10dde109835686eb08748d0932486bf17fc1fb85d522150d2e25d879486930fbc014422d82e608b2197c3010d950c9e19386470c8241da193d06f0c7641c218fc39b0e7d0c1e01780331ea101de016807685cb00b405d42e3903e0b8c172817316950b96171881f02f6345c63c8bcb00aa34741728cf101fa05740cf85dd06160bac0d380030a9a1544189832685cb0b8c40f817b1796345c172850701dd0b9663c82e3103e05ec68b825d1796015468e82e505fe047425d89a106a60d442498137033e177403880030402003c2fb84510daa4a7a172d1ab0d56338a171c25f1822097c40f817b050e31e412e80551bbe0c2c1d1867a85c30cdc4d2844885b3089c05a8230857b00145a742b58af615f48b7427f80da01ac91681c6830306340c8818083cf2b4c0f38ad70906016c2578aaf23aa21140698ad514c209fc25791d5108e20a430692f685230c2c2f0427f89d21fe2133c5f1073508b656b817703cf2b4c02a8a6083c71d0ca54419b8a361c8a032c17d0e8e1334032817b033609fc0f3869103c60f4c1488747099a01940bd846504e9078e35785570ab609d421291c703c6024a0f3c74713f601940bd86af03ce1cf44bf802304ce08b41a441e7833609fc31a863707a5078e0f181e680cb145415e80650461099e39684fb02f609fc3a386af099a0b94375853d0ab616a466c40658e8e13340cd86af00ca0a8437540658336163c3a3827f0db2099c2668537057a05ec34182b506ae1ebc2d285a90b4e0c1c27d82d900ca336216cc2bd04e50ad62ab855b094a09ca133c19b04fe1d1c16982d904ce0ad40cf8015099d0b660cd87470d5e133437582a1057a08c2166c1c1023a048452e42bd8e8e13340cd868f0e61066e0bd819a85670f9c063843b24f9066e0cd830b05650ad62fe85f103010ace15a82b312720af43969201099e08c215ec2b5056624e43a387010dfe0af43a384cd0dfe1c0427b82b50566066c49c89af06be1cc42e683490b0a0b3215ecd352402133c2e642b58336065449c42b3833624e413f87470ba2175c29a8f2d0d5e24e42e885cb04fe12543a385350ab60acc26689af0e6209ca159d1c7076e02c418f4291861609d213fc22902f6234a13dc667046b19c438a41c18376148c2d68a4503761d1c4fd86af0a2a08d470d8467038108d651d81bb0e8e098c521812313f61abc4bf924d02ba1c0428a843514961bcc70b8b18838306ec3a389fb0d5e25fc9268d270a2a46bc70d838f0e3a3a1a0ddc175030506ae241883c829b1354359812b17ae245c14086cd0f0a07540218061038103ce34786e50985035645f80f301aa015447e40d581e60dcc1bb80d51206142447b86690c1a111441040d5a4c20354481814d11b64bac46a414d81e6148c1a540d5829a233407988b90976148c28e846106ea475442288d501aa23f43db818281eb067c04340f3917e) (ReplayFast.packedGroup 6 0x60c0a781d3088a06540ed936d0c0a078c0a78653110248bc65c927f02e62dea0e9c1db03c6060c0a780551782097c22281d283c725ec0bd8abe83b72e4c6ba41d38dea4db439c85ee83a3097c550419584be339a0c9c46d06ad05f60be8b7a830705d456681750306053c5f580551b2e277c4ee927f02e6120c6cc8b691b22142408e9197108a211c069881d1b2a35745c984451a5a1834679833f1e62502c0b784e702aa055c1b080c3080e10041c384730c421b0c3b68a54830705d40bd8acc829b043c0a6418182e62c2a0bec17315c1053e5fd814f00b236f20a7c1751ade364c5028a031a02053c6df8483172636ec69e8add02e62de498a8bfb02bf0484174850d050e467c3b3860d09ce13a40ab87fb0ffa1ffc069881d10521e6ca26870d18aa030c23984d908121dec90e414f8d8235ba0a4c4fb0335047e8a1811f1f41051e390915e82872e4c5ee410982ea1d3400740f395b603cc0bd8db681e72fe46b5810901e62dda084c17315b503ce0ba8d8f01e60cf467f40f3823a12ec6dc884d02ea363c5c98d3b199e33fa078c12309760ba49fe40b384be4b22057c2ad0dae0a9a04fc26b0006084423d409b8ef602ea02bc0571a4902260ba891880fb022461e8b9700aa310403e927f188501f603e8c3d011305ec539407d82ea30e45cb800d188214244a989550ce63094334860d088a0cf412f8845108e212c03e80d3103a20a443e8b1d24de194c145940b09ce05540ab862b0c4e030c3868483080e100461d8039021101f60b98a7280ef433c77883bf219901b618580f280d7442488a83ff0bfd019e8e3809280af34a402a8bcc804b4f94195401d8a26078a000c01d000212f48a5401d803a1454033912f03c6015c012806b15560cf4536402580ae44bc012806715520cf4535406b80ae019c00e8177038244bc177946104f60d6c5c28a6880af019c00e8177038214540f1817d004a2b5c56c80570cce1c3c45588532336306c5574057803a019c11a914c804b019400ec1750002019c00e802514ee29f453f8669109621f40448652804b019c000914b003a44fc99790070306116c1d7813301323c6c03e876f0ef204bc7ce401d80ce060c8a78001229639cc21a81c50a5e09a439983a50b4a175c3978727142e18d43a6912f0892146c391815d03263202009c09b0f661bb2000c013003a019c73980571e36010c000908703aa0c5ca3f921909a6027c0e34001803a015c78d80670002087c0f290a3049629c2000cf9d004a44fc8638645047e09943e887cf0f761de411180012389015e7ce8025227e00740168057210e01ac8638315075e0eec247406b803a087c05790a280af004c012801d0c46019c02b90c703a248642d980b280af004c033825d0285004e7ce8025227e00743118067200e02942078057210e004c78d8051137e428c10f90c70c8a091413285990419004e0c6804303aa004a012c06b218e019c03b8025210e050c078402580d6431c03690ff02ea019c03b8a77028e009478d8f9d005a08fc02982d705d237aa0a3c06b218e05d40338077011229da03bc175004a3c6c03590c7086a00743119461028e0e3c0eb90870612014c3de87731f3a019c8188076828f01ac863801d00ce051c0eb9087047e2a9a0a3c06b218e01b40128f1b00ce07fc0a19007048a431c7ce802d04ca485c8dd4143902209ca036c0251e3601ac863801d0c4601b40f581d3071e421c11f830924061f3424d406d886a5184033817514ee0b9c03590c7086a29f403681c1097614b4428880506aa090c538406d80ce009478d806b218e39cc0998143028e053c81b8a57005e015416b8a81210e1abc1808258804b01ac139802500da421a012c01d008601ac863862300ce39cc0ea8061062e51fc2d184d3075e0f3c8a2838f226e15bc9d588430faa0b6c8038025024e14e2036cf9d02921ee43bc8895200e02940364149a74e225480340f1a00e0914538406b803a087c00e90a300d6079478d81d1015e421a036c06d003902be18d80a91f3901b605d8039272244da035c06d01e100761188f9d003a417403380af228a1f040ca908700d61ee43d686ec80d743fc00e806b20b902be0578f1b20ba1c0c3d59203012602bc78d801d0292421c8ed82550ad505260588067252d02be00e806d0da6451482e8571003a01b403381990f5609d40ed9087049e2254851406b84a615aa00ed00720ba3e74118809300d600740578f1b00da019c3cf9087274e1ac43dc40af8462007403381f30291007600e9137228a41740578f1b00a20efc5a740af8462019c05781db029301b413a40f180ce09d2057d05d228a3e7401b90870d6a4e9a036c36d229d007682e91450ae23e7401b823100da3c6c028801d00f60ebc057401da0ba3e7401b801d0edd02be28f914e80db41740338045079e525c686908680d706448038f9d014a188c033913f081e01ac78d83f7226e0114036908703b6004e0098a7a80d7401c89f8f9d014a01ac8a280af1f3a0a0c89f40afa27e160c8038e7300da0774843406b8ae2165432083c101e1019e2298f1b00ce401c7ce80af228a057c074913f07820144035905d006e19ba057c15f1f3a02bc2c1913707ee0602057c15f04d6057c1f88067200e39cc0af81dd210e3e7405280af229601b40c040af80d641747ce8067200e)))) (q (q (ReplayFast.packedGroup 6 0x14f457d80c115d21354091814306722404241805b232e2a0c4228acb0132105c069845b000e05ba0a1c55503820c0c57d84d503562aec27b8aab0672137c57b8901021e0c345eb848314da4aa408d805b0182465c28284af15d22b2c42288471506105c06985c902de02f42dd814286070c0c29e42fda48a32e20d5ca8314da137c57b81ab00aa14f20d5c55503820bf409584df15ee043c26484830356000c02d88470b9203d22aac1330376137e03284de874b0e94001437586ea084c4fe430382ee0c0a28ac66703761d9402d867106070c0c53644df9202137c57d451194da0ed457b44e1a1d6000a26dc4db2331137e11e8267159605dc0e0853d072a09dc26f8b931575137e27b82ef0d4a0544555423d8a7a148c169823d00b229b211ec4e10a7a0b4c11e834704f714f429184de847b08f4291827b09bf016452f427b82ee0704177833709821454a6c805b0ce209ec26f8a5a84f719c40bb81c10982148c12f8059121a297211ec177038229a457d8ac702ba3cdc3398aa704f608f2265c4cb00050b4e16984e18a46155a169c2d3132214f4291805885a726bc00e85870e860cdc16984e10a2613e44d786670a7a05dc0e084c10a2a25ec28f82ed0a22016c26fc11d09bd0b4e37a873705a61554434839a89c305dc0e083370b2e29a408e8aa70dea1d0c28a873509c2132c40c91fb15ce10d497d44e1866e165c553853d158e000c3118177038229a408e89af003a161c260897b0ce61a94270858115cd1386270860a8b2f05dc0e0853d05de130428a8595803a18144d786670e8628bc1ac869f0ffe2004452885310fa188c36486530b7e10d492080028a7b2b245c9853c8b03203c225453d8df6160455c8ac9155214f40bb81c102420ba428a88c30ffe1e6ca4f94d901fa487c02d4593886a110c0c045818376160428d87f715911606564845d15fa29ac57a850915f21bec1318ab90cd21834422884710a22aa40698829100a3cc44d38a8109d20b9c0cf870d021e4af22bbc133037515ce83693f31f65099e00e89af0b0e1d0c91f8267130108f619f86a505da130408e919b145e225c06987e1047a05ba26dc8230f4508f611e86ac882f1abc31a863706bf0f4c20b422d89ce136c816919880d70d7c03540b98172039a0bac175045915be0ba876285c305d417041e782ea079a20ec175083915ae0ba86a685e305d4178456182ea1a722adc1750d1908660ba82188aaf05d43aa41b782ea06da2aac175122115160ba866a8a7b05d4454453b82ea316229cc17513dd14de0ba89f08a6b05d44fb452f82ea27d213ac17504e914b60ba8d388a3f05d4557451382ea2af2286c17515a513e60ba8a6089ef05d456c44eb82ea2b52267c1751b3d13360ba8d9a898705d46ce44bd82ea2daa256c1751abd126e0ba8bec892b05d46b0449182ea2db2247c1751a6112360ba8da688bb05d43a6445382ea3682224c1751b6510fe0ba8da8887305d46da441382ea316a208c1751735103e0ba8c56881305d462f43f182ea2dca1e7c17516e90e7e0ba8b20871f05d46b3436f82ea31121b6c175136d0dae0ba89b286b705d45ac435582ea358a18dc17513690c5e0ba8cfc862b05d4672431182ea30a2184c17519e90b6e0ba8cf885af05d454f42c982ea2d0a153c17517e90a160ba8bf0850705d45f9426582ea2f3a12cc17517dd09560ba8bda84a705d45df424982ea2fda11fc175161108d60ba8310841b05d469b420182ea36c20ffc1751b5907960ba8da483c705d46b441db82ea35920e9c289089d074632c8002812b025400141c387ba000a0cac17517b60bbc5834183873e1c7a060c33d018e10fc31688f502de0304246849109ce104a0c0d2bf000505f635691b11992197a0a7c19f0401050e22d8430822305d467d409f84e6089c017c58b0c2d000e0018d710306027c088814f0006281c5048bfd1a060cf4a3d884501a60a2c93780bf0186055402a8dc124fe370c2cb801f0e9200bc2b94111800605ec56f409f8006186c0b98ade8007027c531809f030205ec0a7809f1782000c1b8818281e71d1465c400380062f4404fc003013e2ac40a181830006027c55880551a8249fc6a18669109621f442888050c1a111403e8cdb04be1d9c32b82e703a1027e0c18195076a027c0be81830222097c0ca809f01e649fc00181c316fa1114306866910a2212c402887d0ece195c1738b2303a316dc13585dd033e0daa0e1c17301e5044604f82c901e703cc93f8ae281e7027c52484d511be060c0ca8523157e057455081d10386116c08888d900b6122442284af01e6034c1178a79289a188c003c0bd000d027e0c18195067603c412f8aa103a606540c1801f00e20ba419d88ff01fa03c412f800303b6339c61585dd0616067c2a8809e83b7538404441d38306065419d80f104be0ed46824195829e01940bd805915c1050e0bd814e8007050c0018195001a053c0bd8b93157d000e0a1800300ca2e4c6b9400383a62e4c00141d183a2060a001c9bb029e065428484831ada465c42385c903b62d6c55f8c47095e0bec0cf83a1050a1774135800303f217dc1e9807f08f60dbc43941db82e62afa0e9c175032a1c1c3a682631ae506565c98abf1726076c0f1814f032a01545ee419583b6065431192ad1ae506560ed81950e8235ca0cac1db03c6) (ReplayFast.packedGroup 6 0x4f607a817d000e375468784891b8e3d4c63740eb800e1424091833b095e465c643822d27fa2114423884902e60974069881d0f36186ca26813d004e02f4038837301d6187421a925e80eb001c2848123067612dc11693fd23aa4bfc12e8845108e21240b980d30fc220743cd861b24de51340c388ed027a054c0aa8157017a014407e807100ea059c0758519086a0a0c013837324be1872141c105143e18220bec615000d03d617c8007037205f400182c318220bb4339828303621d2442380fd17ca17245d2949f0a3230148ec8c0f061603d20bec28305863044176867305a6186c0d88845109221443f088530f3620145e388c3067209745d280070bba067c0be80fb033a303c2c483c485db2e4c5f242c3800e05ec16182ed050e015493f820083ef04dc03881f7189d0b0e28d82f505da1d043a1828705a6186c02a85071b12527c07e80ef17260b0a17ad1eb0d0e1a5c34782f505f3034414342f585da0154519851b05d6112c68c84891b990bb65f280d10d82303c5c9867329b2301428d82870a0a0a1c169861b2942334a175c54b295107de17d819f090e09ac0c781f6851f0a3c79c42dd893e3f1a13fc5d70005072e13f81ca85af067ca654067884a019a169c173000d0b361d18000828b03ac003411b808a046c1c890410a2e045c3c6411b8a36051402291e3241a1a5c08d4145828a478c6ac42c38ce6186c17482ed04010afe77483b907823b9a149d0ad21560eec775417187ba000c14982bf02e23bd215fc3b907823bca149c3dd0526000a0e0c1c11df50a4e86e8ef707764352147d17d077e45a2144d1831e820efc8ba40219f563a9c7d983dd0041090e1228243051509ee17d8275868e40fc35d826309020a048c9845d0bfa0bec16e849d06be150a136cf7d21ce0ffc86a42699eba3d140d78f5484cf134c001423d844e0a4c194423387a614fc1fd41fd86420a3a0c9d0971fd242ec85e84712171063e2d5818f044e08c42fb857f032507be2d485a50861005624f80152869079e0ae832883a72a6c8b241418282070a0e2c9050005070687483bf21b106ee3ce8ba4835707bc87341779d8a405c1df902682eb1bbc1be4171a1a60efc86e415197522bfc3a48410829b02940548fe6827f0f7c00140df81be001a095c51b0aa504a624291e31015049e8a1864522a1046e37a8722810b3bbc04290c481bb037400340fb8462161c0ce40d588220e7c29d847d081103460bd80068133166c99b408f88ba1bd40cd4085877e430202dcedd077e41fa01ec3dd08aa000a01ad13907ee3e7a010c3bf0005001e00380210a79001e003803d02961afc01a81bb000e0d0401ec007004214f401e80850382201c087805b096605d41828055232e211c424809909c617244298003131a12c452e866705f2023c1574099810a07040878099099200f4010826c8133023c04281c1024e04ac25484a7094600f409f855b1269023e010853d007a0c1402a819f14ad021609981bb007b008429e80070a4600d402c88bc806b0b4c1334021a4fe001e01e8007010a2972003c02102660264003827b0375001e04c808f004200d400380d500ca2b14013883a813300840998035011e0cec04c8229004200d4174803d02660b34003853d0d4a06ec11e839504ee0b0c3f0889723364bd435e408f804200d417488bd14be29a40478065047a14f41ca86a504ee054452d408f8aee0082042c14d0043070404280210a7902160478177007a00d4003800d14ba145415f4021821e023c241830d00b6465c42385c90042049c07d8a75033e13240438002804300d4047848300b6465c42385c9108a034c25784d50d5e043c18680ed079605dc0b8815d0e02021413a819d034a04a42af80290fee0cdc10784ed09de0ca40e984f304e60a6c05e80d1004218142a682330b6e3b8487592bf023610d40b78a69132218c2094c1290a06116c0e28e511ce20d4c732419d846241141134085861a0f2c0878085033e0bac2fd86670fee11d41bf88390abe00a41898227004613ca0b8c03d126a067c53a408f82ee2b140b8853d09aa1abc087830d01da05dc01e88ef01f629f4042819f05d617ec14487f7033a4b0c4bf83130daa024c113854d0046073c279808f03f9067600382870c1a2a944778a67082e4e140108ae508ae09a4063901a82e305dc182402785d20cec25a852125a6465c07884d70e92007c0ab88450fca034c0c38026829b001c0a6853d001a01620a6c133013301940dd403d807a019401e81bb060204ac0a6810f17ae174c04c832f055e07b453a4099807a120c02d810f02562f5c3338171013225040014171807a053453a403d807a07040bb85d305ea14f201ec13303762e4c13d403589f200d401e86fb00ca158201ec0590a46158201ac4f9006a14f402c853d00aa13e201ac0350a3e2e4c289403580ca001c158850d0906016c96c88470b92207442280d3095e13ac30681e709f2048c287832b05ae1fd419f877f007a1c240b88477080a100401a80ab017505c6003850d09d6016c96c8847103a183428784f90a4205c420384e725a505c61c383f30176029c40a403d8c1a11d41b08887007a13a40ce8171017e02ea0a1c6f10cda0d82092c45f0cea19b42398405080202ac1f4832b024a1fc2003c4f709be2bdc5558a6d0aaa07040d58abb0a22)) (q (ReplayFast.packedGroup 6 0xcdc170862326f218145cc819b0cce2d4c61f80c501fa2f7ca6f863502b60dec10e81a10125074605f810902d20bbc2608be900b21d6c42888050ece33c20dac10900e906c602a807e832b0c0408d8002821304245f38169098204cc0ca80bf0e0e034403f845d23aa06c4428878d100a08648fc8bbc836305a417780fd193e045c5f04109817e1c1c0b480d100fe117425d91d5001a212c222860d10fa042407e878d0bde33bc311825f0ca504260b4807f09764754425887d10921e6c006811d0e0e11f409b82e700e23144084814f06a64a6a0bec44b085502fe05f838f00aa0952022c045084105ce85d8645222505a6169816882db202c3e5920c82d301d4068835b00fe05a45ae8b0701822d020b4cb0700fe05cc5b3835b001a2d942418b5f095e05b43118169045d05b61ad807f02e62d9c0068b6509062d7c0be8669108e172442280d3003e2d3417d8e1f02da02f40c782c5010d063e1d28007086105f603f835b001a2d942418b5f0cd2211c40e801f169a1834222850709ce13a4200836125a2199c0e88b1e82e72c1c577927f16c905a612f8b40813b120c625403380ea465c42280d300e20d4c1a8825d0a46007c12f809d24de0a2c44e80bd02ae051421a8032813b02740c78b98806704d40288cbb00661d7c3ab87bd0f8e1f7c3bd81b5040a09e48dd8f711f0e3e5443b8f648137026c05fc0d100fd026e04d8075062a0b4c1ad8255023a120c24a84b5063614142948845108e49fc35780d3198e20740f1828b02d20cdc2738415095a02fc0b98375019a032c377878d01ba0b8431a809e817f10d4418800681370c5412a8483017a02fc06180c7095a034493f81e300fe01d4169835b04aa047424a836b06da465c4238849103a1e6c0b98435000e118c95983810c1a136404d840482e70514135836e829f09ac0a7409d84aa2f3400fc2d302e601fc28e81b1067605f4241820116ce27644eb8d8105d212ec00f80f111fe02748cb4201836208040be41b185b601fa0bec07f076a06c45b2417380fe0b4c1768329001a2d944e981730a3205f2194c07f05a60b6a176c2d309060bb403f8b1f1732312c4ae802685db09ac0cf82310c0a0c2c241807f05a6142415881b1160e2d7c19d84af232e4b4c42384e90b9220a41d0870d1a36199c157907b02ca198c16c42db83622c1a168c6230c510b160cf8b1e85870e94180407f989a01fc16241f9827a0c0203fc35500fe349400b82d316c101fe4e2828705fe0d5404b84831af62f8c135819f0462089c0fc8ceb297217dc19483d300fe0d5c154858900ea0b441c0825f21990a1e135818f833e183c0c785d883cb0e94218401781a201d40d881e5050e361c00b8d7b096a270c4e3815f19d5069e0cf81a70339005e28c8483022e36140b381532332136c3d18017030d0a1e06882c504030ac404441e5836203445f141b1836201d425d82e902420794100833b01e223fc426876701fa0b8c28d816702a64b4c674420185d22f848cb8851100a269c5de41e580ea0ba428c81e517d212ec0909355088a21241a580fd10de2f9c35291c3030e208a0f2c51903b701d425d82e9067623fc07e816702a64664069884526a906c603a82e90362214440289a7131e2ef401381730a3233a20becbe7004e35fa09cc84510921f8442986ad267213c2080c0eb074a000a07ac0030d9e0be203ac0f500ea04040be820082030b4c1768075020219cc13d81da820301d416d80750586112430d80f505da0a1c24181e50a124cfc424879b108e207442280d3023a14e429b833f1e620a2c273815502ae030c08080eb08c6100a080c0f505da0a1c16180750892142430d933f108a034c19f828b018602f48ee84c31e62055c273940b03b6211c24181e5103a12ec29c8537027203f408084d90ef61fc405d832b293e3e547d0871109de1cbc2399267085d04e607a82ed050e0b0c03a84490a12186c99f88470b92120c0f288490f36047425d86af0272221c17386670dd2104c959827e86830e9421642ed80ea0194100817d01e9001e1768006811b02340034097812e001a041c083000d025604a800681d303a400340e181c2001a071c0e3000d036e06d800681cb0394003408b8116001a135c26b000d02060408006819b033400340cb8196001a06bc0d7000d036606c8006802b13d400a40c58a0e031213dd25d04f50cbe75f81c281e30cec07843298aca11b2183c02d060d0ad62b882b486430ebc1c64305875e0e4a181c3af0bbd000e1f0800286030f6400142f987b6000a17ac3cd00050bb6226800285070f44001408d811a000a04bc097000508b62e7800283ef172c00141b98ba2000a041c0830005061e262800282f70ea4001413d874e000a075c4d1000501d6003817b00ea19cc07a817d058603ac22e82631b1103ae14380750ce603d4169861b030e2e4c42080750ce603d400380eb036221140698b93097621243cd813d01fa211c40e85090f520a2c0a984e702ae059c2778ced017a04044e689cb000e12240618d7709b2481c3bd85b90005061e03a8673058609ec2418d7c827b04740fb40eb81ea0b0c0be8ddf00ca01d4339827b1b1501d6003817b01ea0cec161828700ea0b4c30d82e301e101d6143800700ea0ba40dc407581ea001c03a800301d604f428c81b902e70cec3a4903b0f51) (q (ReplayFast.packedGroup 6 0xae74f806d1dca0244785918f1d9a0384776807500563c343228f071e220584787857b27c6037c75b41618afe1c640ce409181c23bb4048807481c308040368ee504423c2c10f80750c7a191c78681b51e11024631f86491e1a00ac784406d84060384048802b044e3a7c1398161029e02a477682c11d6e01b411b8f0527be1ddc18e820482c3080c07082731d3e024401582271e123bb476f80750c9a3c1c03680df1e0a3adc11593de81c3024413582091e1203841048f0902de3c2c13580910406024c2d285851d3e0d0c1ff8f0500960bd44598160841305bc78580750c8e08060748f0682df09ac04882251d3e3b34054803701761dec8f281bf1e1e038415d8f0881c347d478840919e1a024478380e100ea18f43208f0b1e12089410440e181223c1c1008f0c81233c340708eed04063a7c11380a900761f1c3bf80bb00723c1404880c51e110386786820301c201d475b816f1d3e02b43e3877f017600dc01c8ecd1e0a08940488f0b0c763c22104c2090406379c1008e9f012602a42bf80bb03ba1ddc97e8ede84133b3401b8e9e84033bb40fcc64500e906d67668f0b0b4a471c74f81b51d6e108c1fc8f06836b3a7c1518f0a80573bb474f81b51e1609cc01581d11e0d00ae78085a512963adc788872f1e060d3c120802b03cf1dfc13041b5836a15fc74f938503ce3adc015877b23ca07e48c78ecd006e06fc78787191e2107e67768e9f00561ddc18e8ee5046e1daa0f3c61f036900ae9ef91bb1e0a00ac1e441b58afe3c1c78893850e321c6c0da41e3a7921df20dac57f086a3a7c0a281b5270a1a2427f81e302520fdc78241e39bce17e416c41d18c9601d20b0cf071e1e058478583f91d3d05866f381611dca089474f8ecd01524fd20daceed1bce46e42d28f070dca01d43258f0b0afe479c1ab86f7287a05120b7ceb71dca0824786416b8ada005a0b4c1e7002d054e15f8292826b0e2400b412d9e260efc8944125854a08c2090c11706090426232913d0c864502076c62908b903163218074817f407480c863b2035027609e822d027d022679f86471e7901fe25e862d059101ce09e800280df067c113406d8b1604a49c2405f8b4a0d0a022d189002d00ce0bd805f0005007e2408016803b0e9400382f8802f007c00b830b003a146c347806d04d6067c11382310bee157438b856705b1007600f80170616120c068807f02d200cc25f801d0a0e14a442385c9008a0a1c0cf80871a450116071807101a201fc0b48033097e005c24185070a52211c2e4830b033e021c5f08365034d00ce00b827f012e0c2c0a7401f803a005c03e809d01a201fc8cb88470b92007c05f8033101a11d44a080fd06fe06f403780c1008901be17d86b31066070c09f868f01d2129c07d829b109d011600b80d100fe0dbc0b48b99013a00cc8cb884b10fa16dc03a80450d1e1b54629800f0c1a0d8432b834f2815011600b80d100fe02741b78b990066203407e894100ea01140374033803e05a400b809d12b6007403e80d106de01fc8cb88490f36141425a8b9912ba256433388330b6e030403980fd02ca233c36192b3006606e40fb80750c6218346298bb90c2501ce00b801d00fa034403f801f0cce20cc060848305f6170c36785b702d202741b7919710921e6c40b8b9912ba256403780df00ea01cc022c007008901ce959838100e60f1a037c017003a01f417d82ab04ee034403f801f1066030424180bf0b861b3c04e816901124acc1c0806e8183111403a406f80de3bfa044c017003a01f405f82fb003e170c068807f09062e641b780f5074a0222022c045189102fe00f8169002e02744ad801d00fa1acc068807f232e211c2e4850505f604b45cc813300e2039406b86c301fa03b43c681bd0d6e017c05f86671066170c050837d005207dc1bb84f2817f11d44a0837f011a0df401484f304260d5c04dc1f703f102266248075008b0304613401f808a03a406f801f002e03ac0b4809d003a01f4068807f232e211c2e482fb173204744ae895925660e04043835d00e61d84779856f1e2901ce03981351f163ffc09780a509b21dea022c045003e005c0758169013a007403e80d100fe465c42385c905f64acc1c0808706ba0024037c1352211015ea288074808b005c07580d100fe111c03a401f802e03ac068807f0882005c068807f02d22e6408e809d06de01c43b080e301ca120c0228381182e44ca00ec06f04aa05a4068807f0976007c15880170112078c8ea88490f36211c40e850906d60db429080750242183422284830136125400e83812566250423180ff024a139200ec09706dd005e0b480bf002e034400e805680df005c0b4401d82d21aec06289d117ce0474677801d018a2f9c05f8cef067a042407e8169023a274403f947b092612ec2448845108e04dc6bc80d30b9201c4628816f025a045c08980bd1afe18041d2800700de0d242164109818a33bc0b480c517ce04744e886bb02a601fc00ec0750212363437a8743003a17bc2ae85b1056635e431b82de82a703145f380bf067a05a408e8507267e2114069816b02a6537c0da8d8c818b031403a41b189de536a062c0c50a4601640e880c512fa0cdc28d80bf02d20bbc2608bbd04be1652062c169017e130403f81b10eb621243cd8853088a24dc0e886f505de1aec5de825f05fa) (ReplayFast.packedGroup 6 0x3b3c76d8ed31d361cbc9ef8ed10efe0d3c120826080d303449e6840d04e20efc7588e9b00d23b22138d0471eb201a47e9426981b20174062918f0bee08840278ed5028a388483883bf0112110483340d980ba03148c785f70442013c2db80d9028a388483881c3037f022422040d980ba463c008800701be036494781bf1d623b4c74d8ec9047700e413791ba837f16dc44d81bf1fb63d147e6823b058e3f4a11dc23b0e5e3f420dfd3cf0eda1dbc9018779237609a206cc0c520d23b647ec8f61007209c202ed18f0442013c02e904f01b2037c008904d1d960efc7ab827d1f9d036e0b2936281b3088402e918f009e0394827405d80ba08840278f7b01b2039474e40d9844201740278f7b00223de41df8b4f00a2037c7a4405d8bee088402785b700ba036486181711dea162438186170f621c1c19940d98162088400880a501b2037c7f640d9814a00142db822100ba004406c80df055503661108b4f01be3ad2042ceef010a430415e93f280bb463c110805d0426432c8c7822100ba03ec38385f70886013c05880a5088a0362058c57127e501762b893e3009e08842fb844301b215c402e80e51fdd017601b82210322036c05890e3037e4fcc3d5800b0f260172109c71901f5017602e895f205e010401480f927ee42ca06cd0d301b63fb2027c3a906ba013c11085f7231e03642218f79209a15c49f180d71fd90366027918f0bee08841d483a3086a16dc0b881e10b12185c0a280891f02414c77d8103000a19fa044c6890121013e1d4835d074e013c10990d6809f09ac10f8089074e03647af80e31d5619fc027805327623daa06cc0d9064e15c49f1432781b2038c10f83a71dae0f0413e40d9843e0e9c06c80dd1fad03662b883a727e6001433f80dd01c63b02044c3a3074e10d42db8fc1064e15c49f193f32052001406c867f01110ee6039863886bb16dc1bf84350772070c071835d074e0ea41fb8f7e86bb0ea41d1822107ee3e041d4918f04420fdc7ab8f7506ba1c1c222c89103090cce3f9833286bb08842db837f086a0ee41d4854d084a0e94180835d01d611743f34443823611062c48616887b4ea49f9443b8b1245849c2818084ef146c9b682eb0c0a188c1ca407584ee01d2219d07900e905ce0b9807484ab095403a4109821201d203fc07f00e902fe05f80748113022403a42cd859a01d20a1c14300e9108e2c98074824f049c03a40b3816601d2193c32700e90fd61fa807488431a6c03a44178cd201d220ac63100e90d861b08074845f08bc03a4413914201d200dc01b00e9101639d807488071dd403a43fb8b1a01d21fcd46300e90ae615c807486e30dc403a43f3934e01d21f4c43d00e90f86a6b807487bf1d9c03a43dda98e01d21edd0bf00e90f66494807487a7227c03a43d18a4a01d21e6d28500e90f2e75e8074879318ac03a43c78c7601d21e2c64900e90eee31f8074876f183403a43b5887601d21d7c44300e90ea63268074874f191c03a43a38c8201d21d0c64f00e90e7e3288074872b194c03a43938b7e01d21c8c5bd00e90e3e3168074871b195403a425f84be01d21c5c65700e90e2607586e2870f0b145758bd886f705bc10c8379853a05a2142c1ff05090dde19f8b7086eb126c02a84ce825b033408c402b825a01dc1a9802b08b20efc88142b5856a4f8a1b7c15d06db0b0411a436b819a1bba09bc0fd026e01c40a241ff80b207fa1b2d095211a0ffc7b641ad8a3610ca04dc04b013604fc0cf849f0d01026e02581ad01ca026a1afc5330dba11721aec4cb060107c60bd813e802f07c400b416f82de005a1adc871002d08ce119801684f709ec00b427584ea005a11ec23d002d0d563a5801686a3113c00b434b9902005a17bc2f7002d0d263458016845308a400b414b8296005a0d1c1a3002d0d1e2b1801686770e2c00b41fd83fa005a194c50b002d006600c8016864b157c00b431b8b42005a18cc5e5002d0c562a180168627326400b430592fe005a17ac9e9002d0bc63fb801685db11a400b42e1a9c2005a16fc867002d0b6e961801685b30e5400b42c59726005a160cf37002d098e1318016857f0de400b42bb8e0a005a159c325002d0a36189801685030a3400b41f38502005a0f6c1ed03e608c2155ceb51fda0efc7f842a3877e3aba096c12d22590a4e19b828785e2005a108c211002d09e62d2842484ef432c8a4864d2285099e133809505f108ae07181c2832709ac29d415d82ba005a0b9c1730456064a04dc0eb013509568b690d90c9a459a107c20f002d08ae326905682e705cc88e421d875a033421642198e02005a109c04b0461048602481208413536400b4205812e05120f8c15d116d056e2f88b5082a30edc0cd40b582a22e8a008c1f1000e012c074822704620804008871b0e2e162405b815b0bf202d20adc467263a06f2008c1f100960804102800701d2089c05b8231111e00440ad94c50dea0b3a102c51b1132527a0f8c0e9009608c411385890bee07c4190801100921464a4f821c840303a411885890339042608484650c9a19148a341b58b3a01d20b7c0b702ba0c6445b404b9016164402588b3022e0586a4f801682a709cc058814481c30d1c00b40918bf2005a036c153038500ae0368ee51d3e01d40708eed01223c2c8c78ecd00563c24326857127e63c1c06f80a51d6d))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0a05ac50f0182149c425887d09720edc383825f01660f84117838b0c4616dc05a82d304ea217a05ac3db223609ac0038b9e804b143c38382e7004a02ac12f80b501b2030429384b910a208bc402862305260d6206cc0b5004a02ac12f80590e0e0574034845d04120b4c24590f304d60db205ac0250156057405a8c0b145228ac1608d5304120b4c1a2836702be264a05ac0250e0e02ac12f82e708ba0edc06080b5014e301c96c8851100a0e1c1ac40a784be0cf405340258e0e11741db8285018202d406c81110e0e01a41738025061103661db870708ba0a1406080b502ba01a4173850f01b2149c4228849198e214c012825907ba1334160848f0b82108400580070b6e45fc21d81c2804b143c06085271092214c0a1867125ea454c352802521f201540f9826481b30edc383845d050a030405a815d054e1234160820d067e030496c8847103a211406982e70a1e0edc169929307e2139c27480ef080211cc1b040b58e0e05740348467141e1464460820105be45fa055c0ab058a0b4c10480b501b22eec5e192d517920c2c5ca40d981560b141698209016a003406c8c2d0616344206cc0d9061633844ce802681b3253c013807c816b2c0c59f920916920c2c58d40ab978a016468a830b185d029e06089228147067411382310ad20014051404f886a00f406b80e3059a04242f89385013e00bc2b4804f01473e6c80293e320b501261db84e48083012402081c28143058c0b291e68133095406291628113001c0c0407b8afe4dea034c2a101f609ac03482d306dd01a634886930d060a8436b86d90da21b6c03480fb00f64a9c049407ba24203a41a3807306422652034c2a101c603ea031c01d027e04f431c40618afe17c49c285a50a3610a40c1937a807f09cc118804b0f4e265401f83f51f6245d42c283bb22ee018c0838427202e1ed42068007014a04bc028805f0eee075c3c181fb06c900fe118804b128a26543d38273042e00fc7e183c507760edc7df8fc50b0a169425281ad084e001c1c0805f26f607aca2c83e306a610fa01fc23100961f4c4ca87a700720ffc37e80df01ca40ac3da812f00a21dec3dd8771007e0a2403d403f8b0a00fc1269094807f088c2a0805f230d00b600581451f763ce4872802d007e018483a8227000a17dc8be8aed0e0e01a48b482e1043647aa034c32d2285018679c804b231e42bc05482e50ef61ddc3dd831d02fe00ec84891810766014e14781c2807f08c402589948017038c072800a806316dc00281b5044e17c414f82a1294600ba005cfbb001608c48bf804b07fe45a2005c00b01ae4082005cfbb00164f1483a400b9f764394025918f22d242bc9ef823703cd0016027805d018a01a42b8800527c6014c0058fbb1f8a00447d881850f561eb490187cf035e00c47b68fa9251e16bc070800728f20a8a005c00500d20174027800b007e0044030403f809e08848c7805d00d200140298213001615c49f18fb90e9e1eb43e78031007d0186110918f0426014c034857100ba00149f18061011206143d587ad24061f3c0d780310e5e3d9a044cfaf1ed20f543a740618442463c109805300d215c402e800527c64a3c003872f00c23e8c7d7803105aa1d3a030c57127c606141df87ad0f9e00c40728ea280a701a42b8805d000a4f8c062804f1f3e3e640088f97030a1eac90181af1eca4a3c00383bf01ca3a8201fc72f1f4900c61a787d8801715c40cc87b30ee64f8c0628fb700223eb401f80e506463ab2002c00b01ca002c008805d00d203142db80df00c200140bb8031077e1c0c3d887f320060cac1a7872f201900c6005800501be004402e85b702ee031403480611d323ae42a387b10fe61cbc3b48eba800b017406280690016004406f80610ae2001c94780311d323ae47598547006e4fcc3d880050fe6026412f832a806315c438180310f661dcc21e807b00a63d1a030c5b71d8640548128f4d057a040a005c05d00d215c406285f70442013c2db8061028a02842a380370f661dcc005843d038637b40df8f348017017403480c50442051405085470f621fcc02785b7001600f4147882b0e5e1da40a0400b80ba01a40628221028a02842a387b10f2215c49f9800b006e17dc02785b703c2162449883210c2e01242378089020a40f2050c5f7009e16dc7008fb7037e0082030c069231e17dc110804f0322110c0308081012e022c06b83930ae218147a590212022151c9f982130f62028c00580ab203e488c014895f1f92239407c86790cba3fea030c5f7088601a42b8918f0442181402780d701a20b4c7098f4b20423844808854727e6084c3d587b10146001400580ab014e407c901922312be3f241fe804101b20e4c05083b1077a239403086790cfa3f84378865b0e0e4a5492a8123016903660c880830ddd01a68c7804f00d2036407280d71fa9036603480d90106025c2fb844300ba0394062918f009e41c47ad906727624f7c137904881b317dc034844300ba03148c7804f0726036483a90711eb6419c0ef9049048208ec7ea424181ae01a20efd18f20b2018459893b10e5e0ac40ef906320aa0d3c17987e90fde0caa06cc0e500d103261c0867880d30174062918f01b209a400886a901be01a4947840d04c20efc44d906b1eb23f4c8dd872f014a01443bb90610f06090406442619d62) (ReplayFast.packedGroup 6 0x95c7f24009814e0194004853b005e029c032827b00e20c2c02c402f8012029c03281928047031c1ec400980e2002405e802f014e018c03f80fd0432181429180c1021e105c425887d004600141d086230c520a3415482e706160352011c417109621f400480710c2e162457686050182011404f825d004603a4071826b072a0cbc0368251062102f60318219042205a414a81650012018c10c815d0bea0b3ca4d8071042205a405386af00fe18148e0830f093e1ba42db833b04ba03a4071843305f101fe10c86a304220de2038d27f014d018e053927f00120574053806302ce0b4c28c807f00e20a44204407182ba00240b3851905a6018c038807f017901c62838859108e2074004860501824acc1fd8381080201c402440bd814e0a44207407f8a0e21644238829014e1abc30286672926250419b8259087e0f0c2484063801201fc30b858915da029c351802f0c0a03040d88417108a212c663887d0172027c00280bd0742036403140bd84320ab414682d1057102e6074822a80ff029c075800904321814060815d0a9e17c410882f50bea05a419b80b901120b4c20b88451096034c43e80bd04ba09ac1ca807f0822151414540bd8d5e08640ce829b047a1ba205cc0a704fe16dc00485f10bea1814060808905a6105c422884b01a621f41c583a100fe1044121831080e30fac19593db2439018e124831707ba114a005c007031e035c0804009818603240048231033e1022004c00901ca037c06180c90462012c20b884b10fa030405383b700163dfc1ca8ef90716435c7f986230b6e0efc097801f01d607140f8877b027a073c3dd83d723b6420a005c3b70002002407280df01860324118804b00163b047558f2b03c64f7a005c0a70186002c0648273042208c4025800901ca0edc03885b701be02e4031872f05b20a640008417108e2074183947d077e02f4809406381d6018a05cc0c522e63f048148f3f007246ec1df813a80e3002407280df01860324118804b04e608641698417109621f442280d30182029c1d086230c520cdc146807122d63aa47de902321ee0dcc01c805123760294122818b0ef6094c164889d0ead01c606185230016032413980a7043218a4146800901be08c400a82110d5e08a436a85b50cca181c22883108013030c06482310096105c425887d018202e403883b721be048c0048107074245e40d485b5211d041e2db810682470edc7da804b22ca00e400080d7203602f60f191ba80e3012c169841710921e6c40b8845198e034c0538249079e0c5c08e84bb07ba114c05e8145026e01c40d8941b068210b421f83970bcd02f618b8249017a0ddc162852c8193030412e826b01d2037407180c91f6a0edc20440c9882e212c43e80c108120edc1c58f33203616dc052810320de012c083400f8c460322005c0c10016003c01f80e901ba0f3479c8fbb20420cc49ed812e8223517486f410783a6070a061c179014f029c5778122814f0b1406880a70186199c083812303fe250434c848c820f034408380c2814f029c06880c2814f048c4d781ff0222029c104848c814f029c9594111935e041e08382d307e1041e09181ff041a041c099947b108a2124069879b02ba537c08880fd06ee233c00380bd083a09ac1024123854e0344142800d0492048c28d82f082470574283823f29be03f466982c504c9041e0688285058a0034083852d08a6092420b884501a6477418b4107850a0b141ba8417108a034c08382a7041a4774088410785a6141c02a8265047e029c669410584d6067c1da8231044e181400283a081df13d40be40d98c460222064c5b70825030e0068438814f03f4170407b84d601660cf802d846206742a6857f2995009635786e8801b1c1c1db845d004a00340168e6d2246153402c815d1f2608246e891250b865314888903307ee0e040b280a1223647042bf80e9000e18e41ed40598e0e0094006802d08ba0edc89181b31cda067c02c8aed0afe0aec2fa815d01420b3c6d740598e0e0094006802d08ba06cc88f8393012e053a016c059005a003438382d313260ba46a98c7504d6067c07d82f680b300b400682ef00b20b4c588402d850a00360168aef001a1c1c22e807b04c6083203dc00d0a6a14bc01680c10a1e0edc088833f082e211442380d3103a4a4c1bb84e702ae05540618401080e00e4449400d805a0304012850f076e105c42288471092034c40e88290f36003403d80a72332139c27484010e1a199c6198209033e344415784af08e6043c62a8b48814f029c03d800d19c1029e383845d04c501ee0168417109621f406080250e0e11741db80a704be0e541c586230b6e098c03d40b5876e030420b884b10fa097c1ca83c907160cf44238829103a2114069850f25260ddc27384e902ae05540618401080e1c341b980390af202ec3bd875111161d5c2e28549019101ee18286b905a6107413582d6801b0034016c50f018201ec293884910a600b4383845d04120b4c5e18b03066a098c5dd407b979200b601680250e0e0a9c1698b1506e209d45ec402d804a1c1c22e80b5076e03042878527109621f4012870708ba002c208802d0c460e842db814e805b1c1c22e80c100160edc287852708220094135802d007e053c06c854d00f50366423881d108a331c003849b07ce0e3c1e9840704fa)) (q (ReplayFast.packedGroup 6 0x241d78231044e17dc0028aed05c64372006c0010462089c002803b006e003402482310aba0ebc1138005028a046c012906d1f660ad480c400d8002089c28d82170092051404580810019012606686e705c100de00483af0462181410b8667042603ec067914321ca3eec8be814706a600dc030911b23021b641658303212207d410a8f388077085c01d81450682020c04684ef008f0fbc0ba403d8462085c109803d08ba1cac270403d8aba2224225403b800200d411882270bee085c06b80cb019a070c0ae8aed0dde537a01ac231044e17dc10b84430876051406580cd05c20464a4d40018096002c0048001042e06f43c681b1043a00d4044834101ae00740e180eb0b0a0e740d0812b05c60d7c9c287a6806b2bbc000819f05c2002c1d78035070231eca0d8c70806b002c00482e321a500960f783428003011c068803d075e0e9402c80010b1616142c781c30602023c04b808327310006004803d00b2085c14f802503a207e4000834f06a600d41fb91030e5e443201acf890e5e3e42000c001006a463c01d8048804b00f414f85c7004a002401e8059075e085c1a6806900c64332034c009069a00f402c83af042e0fdc7bb80638e5e108c0f283ef06d50166004811f053e2dbc1a987ea807b002401e90e5023e0d4c14f911a807b00cc8c7858b02ca058c0238217007a012438b804f0a020fbc1b5843106d20eac07c82be809f127c4cb40498142154424f80ee807b00cc8c7858b270a00ee3978348806700b4004803306a60a7c035403380c60002016c1111ef5009e8aa915d07fe3e9200dc2c519c100361078174801703441db87070016000400d8027001a16dc2bf8aed270a178c2fb85f5005a00cc861838b21420894103887b20b21f0c0ec8048806703041da84231a0d00b600483b700160004383800d15da17d42fb857f270a009c00d802d01820ed4211803a805b39c486181dd08f10036013801b0e0e0edc00580010a9a00b4019914321860884006803d1242428423c90850e5e091c895400d8012002c01983b70002009c006837f0b12012442e804480670024016801b076e002c0008707075e03041da8033087600ee5ff840505a62dfa019c009001a0ebc07583b5018200b400d800b007a0b0c04a8bff080a2dfa016c01b076e002c000800d0e0e00b41d780c1076a03ac0388d06805b009c00d83b700160004861913d044208948508f9920b202a405840278012006c1db800b00021c1c12e825f0156009c08480750e5e4e1487d8589009d009e013800b0e0e0edc000857f04ba0192013c0090036002c383825f076e00042bf9385024e2bb42f980ed05a600ca012d0c107ee3dd200dc0250b6e0edc00580010e0e009c30b85f70bc64e1421a800d0a1e03a406f8227002a011419b80590b6a00b446c801b108e207441480490e260fe41b985790de2137401c814d01761ddc3c0831d10b600ec83e402d804a00341db800b0002009c38386170bee03a49c280df047230bc016827e80b3002400583b708160e2a019c00b185e00240708b9516361a8403e402d804e1c1c1db800b000203a4012854d00ca0d0a012c009076e002c0008707004e185c2fb9385001a03a406f8239015600b4012849901d62d449e6402d876e002c0008707004e185c2fb82270be60a6c0b44027876e002c000857f0b1615a4383802704ba037c0514027802203a40728f75010a412a009cbc5071e2ffa005c0090e0e01fc0058275004e1cbc311821902d601b400994cf178a0ce45ea4013801201fc38380270e5e188c005821902d601b41088275001a1abc1db802d1f4e441c1a990d101d2038c10f915d1e4a41941d78012805b4dcc02c800515da00b40db90ce804f1c1c00f800b00f6002400682d30906007c019825f004d00ce169800d09061c1c00f8033050e0cdc004800d0d7e01f401380691746259c6368b2512ca029a034c00901e602d457f4027801201f44a78c2d172a30bc0138b1a80670b4c1da80c1001a01a46838483006501a600683af01d610d4357808903ca0e9427a81b1115a12aa019c009076a030405e400b80121c1c03f800d05ce02ac18686df05f6097c2418033050e0cdc1ac8803245e105c03483af076a002c05ecd45142237145bf8a1317fe029e25a815e80d3002438380ab04be0b9c03f8033050e0cdc1ac8803245e105c400887d02ba00341858219076e02cc0348169047a0a5407480dd036210bc634406980120edc38380ab04be0b9c03f8033050e0cdc1ac880110fa0e2c114800d05f61b84185830d00d20a3400280a702ca042c14f8113046203a406e8369039a05ba053c00904be0edc0de82ad038e087c86f856b07ad00ce00480ab04be003417d86e10dbe0c3417382190d5e0edc311872f05b20ca40b58295042206f401983951102220c917880511b20f7c1f98bd4806710d41d78033064a04c404684e1077101fe004800d076e1c1c357826306260c1419b862300fe0b9c055806904be0d64400887d073e0e542db83af071101fe00483b70e0e01fc8918353076e43bc13580e901ba038c9ee8fc322fe40ac7a09095075e18cc097407fa0024e12038c43b058501b600480c1076e236400d884b0b6e001443e8001072a09741a78353080501960cf819c80c73e641ff913280b3162ca4840458d5e229ca48402f8496) (q (ReplayFast.packedGroup 6 0xb204cc09908c2025404b803f08ba020407586bf04e602dc118804b005a037c07280a31bea3de405386d50b0a07dc7c1838500c6036c7a740a79efa04fc1e3813d238e3e02051c3ff1de609f47f640998102025404b90df1efe037c0728ff304fa3be204bc0c1076a012204ac007000100261c38008805700ac004400b801631c2048c1db0011023609c800881170bf4004408981e60022042c0f10011020e05980088103002400582e280ff1224004407b80160a5a03ac1bb001101c622c800880db0dc4004406b8c160022034cd510011018e005861080c30f7c004405f85de0022029c00b1a91013e0058c6a8093002c6e540478016374a022c00b1869010e0058c76807b002c5c1403b80162d2a01bc00b171900d619e80088067097c00440318016342a014c00b1a2d00960058ce28043002c606401d80162ea2007c00b180100360058bca80071a1c31b83628003002c0008003001a09ac5d44003801e003400183a5003a06540c380dd068206c410d949b0291007600680dd0039003e00680dd001e003400180b9003b00341358003031e49fc47492c500a5003e0058003074a099c006825d01a200046068b170a0e030425d80dd0172003c0c7400d8016000c000801d004200d40064021803a085c00180d10002146c01080970106023406b837d031e0d0407e84f507de046401480f701f200f43948667174620345d04021842e051406580cd0dde0b8200ec2170006008428d8129004a05140e1801d019603342c280eb0dde06c41be808903424892012c51b0006010c04180d7008e0d02010c00b00060004025800d801a025c5d4400d80160024001800101a2303406081c3003a0d7c17190e48007002c00483af000600340108231009600940b8803305c20b8a012c0030002008411880430062146c0124031875e000c01082310096085c01981b1043a0df2012c00b033e2ea2010c00d00020ebc00180250062008402283210092013c01b82130075013e1d7918f009e43847bd90d3213a0e0c1c080a9174202ec0ea8777049e4202027c00902120ebc1a980990702035c5d081e902e5012600483af000205c412f841f013100c600490e5228645f41a98031223500860048003000200949c2800d042e1c5c38c803b0096008406580cd0d1205640148043034206ec0b84021800600041d78025270a1c6401d918f009618140a294550042020410e83e50362283c07e88e5174100ee00683af0006089c0028fb322f641b42bd804927c64062012c55d0b1600da010c5f1075e000c0068217270a146c38c802111120d5c1d5803b085900860a28217004a00841134025801200144b0913d21ba0d3c8ad402180860a641be400d8006008400685a526f6009493f9384804b000c00685a5004a00840f6803f0df21cbc0a28153019a07f2006c003001a011610b8045021a04541b480cb0259011628c8160801b002c004800d0006013c0128021042e0c84022878d0362087421780d705c6231c09540458012003412f80d1000203f4020cbc525662f0a006c00301a20ebc01085b7042e00047bd804526f600342ac83ab019603340be81b102320102022c3af21ca16dc36e86d5008211fc09084c680830ebc19090d307020ffc2198c02804b000c01082170686009402f83ab01960334215803b8dde06c2010c57f0b0a08c2001c00b075e000412e80030c4600842db826b00be15fc068838d110248bc2ed8c0d00a64bc2010c26b001600045d4800300420374216849f012100860058623075e1a2401d8ba9029206c4071821b054a0cbc0108575101202942b993e3190900ee12e83af0c0a03441ca8881245e176c5d14003875e000406e8431085e0eb41f283ef0006181413581b101fa239449681191741000e06e842f07da10c41d5800104d6002c27d81b101a203f45d4892d174605449598ba08003000400180410afe09ac01d80dd004900ee001803b0082000413580610afe1cbc02292248083000406880dd0016002400080030076018c02980410b6e09741d78623071a220491785db0e5e345c19e826b004e160c01240538dea014a031c003000203740f7842f09f6018c0cd817904d6065a031c00101ba10bc0d8800308620fbc1d680d10076117415b86d50dca1bba020c0010082018606e81e48083000406e800300c200ec000834109de13ec27e80530082059a029c19b04d647d2020c0d108ba0d7c0dc86d500a6007201dc003000200ec1d780dd031e0d040d88041132a160c141821b00a72d5498e40418afe4e14135927f11d100ee0008fbb007645a44ca8225044241d4857857d01524fca01dc03b0006160c00080dd068206c408b931c8077000c2c1800101ba09ac0124003800200ec00183af01c6037479c805320423eec8be80a50096040c83a4003801601840e1837f074a000c0c3810101a200ec0008aef01ba0d040d880fd00824ddc14b8dd7018232ea01dc001007603441d280610202000c0e1818701ba0d040d8821b2936023a030c0e3000100ee068800115de0b4c135803b00b249fc594405980162caa01dc009001600041d7825d007630d463b833d01e2354403e82e7062900ee004800101c60374577825d24fe06cc61980f1067a01f407083af22b63e940a0900f072204a49f19062801b07bc9bd4001800200ec00680378016) (ReplayFast.packedGroup 5 0x2c1d78021005a009c4ca80dd0e5e008c2db83e9005d008e019800b075e02fc063802e80430b4c00e8605001e00d4068803300164f34074856b01ca00fc1188023005609b4010807680571614032804280471814118803300160ebc28384b700d20b9c01185b70826188c16e85b50a560ffc7f6825720fd008e302800b04da00ac010c3c70e5e070200ec00f0066008c00e8021005f002c1d78001005a09ac02740218022003c01a80d10066002c07482d30ad60394729803f21a208c40d5872f0b6a0f5a00ec00f00660344011800b003a0004008802100f603a4169856b0146089c04f858b0be20b74050941b008e0e047f6909b04a24362010c03300160ebc068850710b2212c43e839507a2003c011801d0c4600cc02e800100221534068800b01d20b4c2b580e5044e027c30c82dd005e162c0ad845d00b6028424c81a7039500762a6803500661094169801f006d003e068800b075e00842838859109621f401c801d0c0a020c007401d80020344019801105a60074135856b0072028c0374039803a09ac37e400b81a2002a01bc097009200f40448052801700dc04a809701d20374071800b1f76408413e8f38801700dc07180e908ba03ac02880630016044ca4d80f50172127c0dc80a0801700dc22e8051044a018c071826b0016016415780390cce0134317804280b300dc02880950a9a10943c680ed066e117413582d304ba025c17d804300fa022402c406389061172028c45d00c6120c028406388ba03ac01b80e301d20254397872700c6087c0b540638126019c213807280a3014422e81a50226024c3c680ed051a02ba028c45d01d600dc07180e9012a03d424f813d02f601440b2816f012614c40c68299070a0d42028c03701d2117407580e301ea04f43c681b101da014404986030a6206341194051843e00e436b828d055900e6157816d0daa02e201bc08105a602643028095012e00e42db838b10f22204069922f082e00840248037023a01ac01440398132018c00880df01ca028c113809f0be200542c580a700723d247bc8e9d1ede02840568373060e01440c480a91e9e1f0c8f887710eae189407f80788073018c06f80e501320044051809f0be2029c11380391fee3fd475a8fe508ba1064075809b1fb900e604c80630022037c07280a3013e029401c877b0eee1dc418e80a914aa3b8a054c5e3041500e6052812f017600e477940a7a13e3fc47be8ef7039243a2051c5f7231e017457686a31fe23df415a905080c7026404a809721ca117403185f700ba2bb486e40638d7e39442a68461044e012c2c590d3014204d4817829b00c6438a016c2310096)))) (q (q (ReplayFast.packedGroup 4 0x3e19d8168801b002c169849708d60d8c04e841d046a01d4725400780160b4c3a0851b02c20574047821b053a0c6c1a5816f0e5e039c074856b002a08c2001c00b00061d0c1698007160600cc006800f012a2c32007c38f001d0036005800705a62c44060800d162a141c293884910a60f84302808f0cce0f2c4a082e710fe2c3a007c00b000e0b4c0018743162203040068b150a0e149c425887d020a2bfa001c003000e0b4c586800f01a22c42007c00b05a6001c9b68605076a003458a85070a4e212c43e80831605000e005800705a6241c28d86f526da0bac001871e801b49fc005400785a6002c577800724fe2d22003c00b001e0004003800d05a6105c428880500c20b9c42385c915de21fc93f8b87010e067c594400f80160034169841700fe00cc425887d0182247413b874100aa2e02006c2d30016034493f89928017034401180e900460394007801d004200340408085004a002c022815d00464f34013845d0432007c07082ff056618d400c8281034611ea013c081004600440108507001600fc30c80568047003c0148001003a003c00580810062003421b80850c46007c0124021801e00a200ec2d30076003e00e8605001e00d4019800b075e0084008804b0126080c0178399071e031c12d4021803a181400780350066) (ReplayFast.packedGroup 3 0x1e0058741000e2bbc001811d0012003468a83dd24f601aa006c00b0006146c048807f003500260018d091b9201b41628d46800f001c00680c1076a2ffa003c00b00061d0428d816102ba1bd419b82b306920d6c00b830f0946128424f888d084e001c14a8221000a002402f8070801b0b14005814b0a36001c2ae85b1073600341a482db002e00142138e7c801b002c00385b10aba1d0428d816101fa05740a586f50e5e0034008800f016e05bc00282cf05da3944744803300ea0104116400f8016146c37a800e80230b4c001825d04d6107411a808b0026445a006c00b0a36052c37a8011279a03a4072800d0632)) (q (ReplayFast.packedGroup 2 0x463c94383450a0e4a4420a8033185a33740468d10801f002c28d8161024a023a006c00b0012000428d816102ba052c37a872f083618d431b82b305da0a642ae82308013002c000815d0296146c9b682eb0aba16c420d863705d9001e005851b02c205740a5800726da47ac175837b04f20a7474880050635) (q (ReplayFast.packedGroup 1 0x49fc04a843501d203942b58009001a007c16e835507ca0fb400786050aba239418f800b066e146c001828d0675000e00580030c0a12fc0ae831b000a) (ReplayFast.packedGroup 0 0xd100160b4c28d86f50296058407e80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33202 : (runProg 6 (evenMask 217) (s33202,get4 s33202 0) p33202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h38 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u102 := (R u38 Z1943 38)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z7136 u64 64),(R u1 Z3 1)⟩,⟨Z1041,Z4596,Z1041,Z1041⟩,⟨(R u38 Z1964 38),(R Z5296 u79 79),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2726 113),(R Z6078 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z173,Z3831,Z7506,Z173⟩,⟨(R u90 Z1281 90),(R (R Z4796 u8 8) u20 20),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2203,(R (R Z5421 u22 22) u87 87),Z2203,Z2203⟩,⟨Z2975,Z6634,Z2975,Z2975⟩⟩,⟨⟨Z474,(R Z4042 u8 8),(R (R Z7740 u64 64) u94 94),Z474⟩,⟨Z1449,(R (R Z4922 u22 22) u79 79),Z1449,Z1449⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5554 u87 87),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z6839 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u80 Z821 80),(R Z4332 u22 22),(R Z7841 u64 64),(R u80 Z821 80)⟩,⟨(R u38 Z1742 38),Z5039,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2550 113),(R Z5741 u29 29),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3380,(R Z6979 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7162 u64 64),(R u65 Z28 65)⟩,⟨Z1125,Z4684,Z1125,Z1125⟩,⟨Z2029,(R (R Z5324 u20 20) u22 22),Z2029,Z2029⟩,⟨(R (R Z2786 u102 102) u120 120),Z6326,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z191,Z3864,(R Z7599 u94 94),Z191⟩,⟨(R u90 Z1348 90),(R (R Z4817 u8 8) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2233 107),(R (R Z5455 u22 22) u29 29),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),(R (R Z6722 u70 70) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4101,Z7764,(R u43 Z522 43)⟩,⟨(R Z1513 u94 94),(R Z4942 u20 20),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5654 u29 29),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3208 u94 94),Z6857,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z921,(R Z4414 u87 87),Z921,Z921⟩,⟨(R u43 Z1804 43),(R (R Z5202 u20 20) u79 79),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2590 49),Z5772,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7282 u64 64),(R u65 Z63 65)⟩,⟨Z1156,(R (R Z4737 u8 8) u87 87),Z1156,Z1156⟩,⟨(R u38 Z2060 38),(R Z5360 u20 20),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2846,Z6434,Z2846,Z2846⟩⟩,⟨⟨Z315,(R (R Z3984 u8 8) u79 79),(R Z7653 u94 94),Z315⟩,⟨Z1382,(R (R Z4852 u8 8) u29 29),Z1382,Z1382⟩,⟨(R u43 Z2252 43),(R Z5489 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3054,Z6744,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z596 80),(R Z4232 u79 79),(R Z7784 u94 94),(R u80 Z596 80)⟩,⟨Z1599,(R (R Z4968 u29 29) u87 87),Z1599,Z1599⟩,⟨(R u49 Z2495 49),Z5677,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 Z3291 127),(R Z6880 u64 64),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z971,(R Z4532 u29 29),Z971,Z971⟩,⟨Z1856,(R (R Z5226 u79 79) u87 87),Z1856,Z1856⟩,⟨(R Z2650 u20 20),(R Z5811 u120 120),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3519,(R Z7031 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,Z7461,(R u65 Z117 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u22 22),(R (R Z4774 u8 8) u79 79),(R (R (R Z1222 u8 8) u20 20) u22 22),(R (R (R Z1222 u8 8) u20 20) u22 22)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5383 u20 20),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2928 113),(R Z6534 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,(R Z4016 u8 8),Z7675,Z389⟩,⟨Z1409,(R Z4873 u8 8),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z5529 u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3097,Z6800,Z3097,Z3097⟩⟩,⟨⟨(R u109 Z664 109),(R Z4274 u20 20),(R Z7817 u64 64),(R u109 Z664 109)⟩,⟨(R u80 Z1659 80),(R Z5007 u29 29),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2517 113),(R Z5711 u29 29),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,(R Z6943 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z1024,Z4556,Z1024,Z1024⟩,⟨Z1888,(R (R Z5262 u29 29) u79 79),Z1888,Z1888⟩,⟨(R Z2680 u120 120),Z5903,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3572,Z7089,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R Z7142 u94 94),(R u1 Z11 1)⟩,⟨(R Z1065 u22 22),(R Z4607 u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u38 Z1968 38),(R (R Z5303 u79 79) u120 120),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u38 Z2737 38),(R (R Z6098 u64 64) u70 70),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨Z177,Z3843,(R (R Z7538 u64 64) u94 94),Z177⟩,⟨(R u90 Z1287 90),(R (R (R Z4802 u8 8) u22 22) u29 29),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2212 43),(R (R Z5428 u22 22) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2982 90),Z6654,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4056 u79 79),Z7748,(R u90 Z488 90)⟩,⟨(R u90 Z1453 90),(R Z4927 u79 79),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2332 45),(R Z5569 u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3165,Z6843,Z3165,Z3165⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4357 u22 22),(R Z7851 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R Z5047 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R (R Z5747 u29 29) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3388,(R Z6993 u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7167,(R u65 Z34 65)⟩,⟨(R Z1143 u94 94),Z4697,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2041,(R (R Z5330 u20 20) u87 87),Z2041,Z2041⟩,⟨Z2793,(R Z6366 u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7612,(R u1 Z200 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4823 u8 8) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2240 107),(R (R (R Z5460 u22 22) u29 29) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3019 43),(R Z6726 u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4112,(R Z7769 u94 94),(R u107 Z547 107)⟩,⟨(R Z1517 u94 94),(R Z4949 u20 20),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5660 u29 29),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3241 127),Z6864,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u90 Z926 90),Z4488,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1819 107),(R (R Z5206 u20 20) u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z5777,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,(R (R Z7015 u64 64) u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7405,(R u65 Z70 65)⟩,⟨Z1160,(R Z4742 u8 8),Z1160,Z1160⟩,⟨(R Z2074 u8 8),(R (R Z5366 u20 20) u29 29),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2853,Z6450,Z2853,Z2853⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3995 u8 8) u87 87),(R Z7657 u94 94),(R Z323 u8 8)⟩,⟨Z1388,(R (R Z4856 u8 8) u29 29),Z1388,Z1388⟩,⟨(R u107 Z2272 107),(R Z5497 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3074 u64 64),Z6779,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4244 u79 79),(R (R Z7790 u64 64) u94 94),(R u80 Z604 80)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z4976 u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2503 49),Z5691,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u127 Z3297 127),(R Z6889 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4536 u29 29),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,(R (R Z5232 u79 79) u87 87),Z1863,Z1863⟩,⟨(R Z2654 u20 20),Z5844,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3525,Z7047,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3801,Z7471,(R u65 Z127 65)⟩,⟨Z1238,(R (R (R Z4780 u8 8) u79 79) u120 120),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5398 u20 20),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2947,Z6558,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z399 80),(R Z4026 u8 8),Z7679,(R u80 Z399 80)⟩,⟨Z1419,(R Z4887 u8 8),Z1419,Z1419⟩,⟨(R u45 Z2311 45),(R (R Z5536 u29 29) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3102,Z6812,Z3102,Z3102⟩⟩,⟨⟨(R Z746 u16 16),(R Z4296 u20 20),(R Z7822 u64 64),(R Z746 u16 16)⟩,⟨Z1669,Z5012,Z1669,Z1669⟩,⟨Z2522,(R Z5715 u29 29),Z2522,Z2522⟩,⟨Z3339,(R Z6952 u70 70),Z3339,Z3339⟩⟩,⟨⟨Z1029,Z4569,Z1029,Z1029⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z5266 u29 29) u79 79),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u49 Z2694 49),(R Z5994 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3582,Z7108,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7152,(R u65 Z20 65)⟩,⟨Z1077,Z4653,Z1077,Z1077⟩,⟨Z2017,(R (R Z5308 u79 79) u120 120),Z2017,Z2017⟩,⟨(R Z2756 u22 22),Z6145,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z182,Z3849,(R Z7556 u64 64),Z182⟩,⟨Z1306,(R (R Z4807 u8 8) u22 22),Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z5445 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),(R Z6686 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4068 u87 87),(R Z7753 u64 64),(R u78 Z498 78)⟩,⟨Z1464,(R Z4932 u79 79),Z1464,Z1464⟩,⟨(R u109 Z2356 109),(R Z5574 u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3181 u64 64),(R Z6847 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4380 u29 29) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1780 u102 102),(R Z5052 u120 120),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),Z5755,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z6998 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z7237 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4703,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2047 u111 111),(R (R (R Z5336 u20 20) u87 87) u120 120),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2810,Z6402,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7632 u64 64),(R u65 Z232 65)⟩,⟨Z1360,(R Z4840 u8 8),Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R Z5466 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),Z6733,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4200 u79 79) u87 87),(R (R Z7775 u64 64) u94 94),(R Z559 u79 79)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u29 29),(R Z4956 u22 22),(R (R (R Z1543 u14 14) u22 22) u29 29),(R (R (R Z1543 u14 14) u22 22) u29 29)⟩,⟨(R u80 Z2479 80),Z5666,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u127 Z3250 127),Z6869,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z953,Z4508,Z953,Z953⟩,⟨Z1840,(R (R Z5212 u22 22) u79 79),Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z5783 u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R (R Z7021 u64 64) u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,Z7429,(R u1 Z89 1)⟩,⟨Z1164,(R (R Z4747 u8 8) u120 120),Z1164,Z1164⟩,⟨Z2093,(R (R Z5370 u20 20) u29 29),Z2093,Z2093⟩,⟨(R Z2862 u64 64),Z6470,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4005 u8 8) u29 29),Z7663,(R (R Z350 u79 79) u87 87)⟩,⟨Z1397,(R Z4862 u8 8),Z1397,Z1397⟩,⟨(R u107 Z2276 107),(R (R Z5503 u22 22) u120 120),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3082,Z6785,Z3082,Z3082⟩⟩,⟨⟨Z615,(R (R Z4260 u20 20) u87 87),(R (R Z7795 u64 64) u94 94),Z615⟩,⟨Z1630,Z4996,Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R Z5698 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R Z6910 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z1016,(R Z4542 u29 29),Z1016,Z1016⟩,⟨Z1877,(R Z5249 u79 79),Z1877,Z1877⟩,⟨Z2668,Z5854,Z2668,Z2668⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z7476,Z141⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (R Z4785 u8 8) u20 20) u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2172,(R Z5406 u20 20),Z2172,Z2172⟩,⟨Z2958,(R Z6578 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),(R Z4031 u8 8),(R Z7686 u64 64),(R u1 Z414 1)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4892 u8 8),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 Z2316 109),(R (R Z5540 u29 29) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3111 45),Z6821,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z750,(R Z4321 u22 22),(R Z7826 u64 64),Z750⟩,⟨Z1678,(R Z5017 u120 120),Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R (R Z5721 u29 29) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3353,(R (R Z6962 u70 70) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z1033,(R Z4575 u120 120),Z1033,Z1033⟩,⟨(R Z1939 u102 102),(R Z5272 u79 79),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2708 113),(R Z6046 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3601,Z7113,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,Z7158,(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),Z4668,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2022,(R (R Z5317 u20 20) u22 22),Z2022,Z2022⟩,⟨(R Z2782 u120 120),Z6182,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z187,Z3859,(R Z7569 u94 94),Z187⟩,⟨(R u90 Z1341 90),(R (R Z4811 u8 8) u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2228 107),(R (R Z5450 u22 22) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2991 90),(R Z6713 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4082,Z7757,(R u90 Z505 90)⟩,⟨Z1506,(R (R Z4937 u20 20) u22 22),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5581 u87 87) u120 120),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3195,(R Z6851 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4404 u87 87),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z1789 43),(R (R (R Z5197 u20 20) u29 29) u79 79),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),Z5759,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3433,(R (R Z7003 u70 70) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7264 u64 64) u94 94),(R u1 Z42 1)⟩,⟨Z1152,Z4724,Z1152,Z1152⟩,⟨(R u38 Z2051 38),(R Z5353 u20 20),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6418,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3975 u8 8),Z7646,(R Z244 u70 70)⟩,⟨Z1367,(R Z4846 u8 8),Z1367,Z1367⟩,⟨(R u43 Z2248 43),(R Z5470 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z6739 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4212 u29 29) u79 79),(R Z7779 u94 94),(R Z588 u16 16)⟩,⟨Z1577,(R (R Z4962 u22 22) u120 120),Z1577,Z1577⟩,⟨(R u49 Z2490 49),Z5670,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z6873 u64 64),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4516 u29 29),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1849,(R (R Z5220 u22 22) u79 79),Z1849,Z1849⟩,⟨Z2633,(R Z5798 u120 120),Z2633,Z2633⟩,⟨Z3500,(R Z7025 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7455 u94 94),(R u1 Z101 1)⟩,⟨Z1168,(R (R (R Z4769 u8 8) u22 22) u79 79),Z1168,Z1168⟩,⟨(R Z2100 u120 120),(R Z5377 u20 20),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2893,Z6506,Z2893,Z2893⟩⟩,⟨⟨Z385,(R Z4009 u8 8),Z7670,Z385⟩,⟨Z1403,(R Z4866 u8 8),Z1403,Z1403⟩,⟨(R u45 Z2298 45),(R Z5522 u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3093,Z6790,Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4269 u20 20) u29 29),Z7799,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5002 u29 29),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z5703 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,(R Z6939 u70 70),Z3322,Z3322⟩⟩,⟨⟨Z1020,(R Z4547 u29 29),Z1020,Z1020⟩,⟨Z1884,(R Z5255 u79 79),Z1884,Z1884⟩,⟨(R Z2675 u120 120),(R Z5863 u120 120),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3555,Z7079,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3826,(R Z7485 u64 64),(R Z163 u8 8)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z4790 u8 8) u20 20),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2178,(R (R Z5413 u20 20) u120 120),Z2178,Z2178⟩,⟨(R Z2970 u26 26),(R (R Z6598 u64 64) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4036 u8 8) u120 120),(R Z7732 u64 64),(R u65 Z440 65)⟩,⟨(R u90 Z1442 90),(R (R Z4898 u8 8) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2324 109),(R (R Z5547 u87 87) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),Z6825,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4327 u22 22) u29 29),Z7833,(R u80 (R u78 Z817 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5024,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5735 u29 29),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R Z6975 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z1037,Z4580,Z1037,Z1037⟩,⟨(R u38 Z1959 38),(R Z5278 u79 79),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2718 113),(R Z6062 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3613,Z7120,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7138 u94 94),(R u1 Z4 1)⟩,⟨Z1042,Z4601,Z1042,Z1042⟩,⟨(R u38 Z1965 38),(R Z5298 u79 79),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2731,(R Z6082 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z174,Z3832,Z7508,Z174⟩,⟨(R u90 Z1283 90),(R (R Z4797 u8 8) u20 20),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,(R (R Z5425 u22 22) u87 87),Z2204,Z2204⟩,⟨(R u90 Z2976 90),Z6638,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4043 u8 8),Z7741,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1450 90),(R (R Z4923 u79 79) u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2329,(R (R Z5555 u87 87) u120 120),Z2329,Z2329⟩,⟨(R u109 Z3150 109),Z6840,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R Z4349 u22 22),(R Z7845 u64 64),(R u80 (R Z828 u79 79) 80)⟩,⟨(R u38 Z1744 38),Z5040,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u113 Z2551 113),(R (R Z5743 u29 29) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3382,(R Z6980 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7163,(R u65 Z29 65)⟩,⟨Z1128,Z4688,Z1128,Z1128⟩,⟨Z2032,(R (R Z5325 u20 20) u22 22),Z2032,Z2032⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨Z194,Z3866,(R Z7601 u94 94),Z194⟩,⟨(R u90 Z1349 90),(R (R Z4820 u8 8) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2234 107),(R (R Z5457 u22 22) u29 29),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),(R Z6723 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4102,(R Z7765 u64 64),(R u43 Z531 43)⟩,⟨(R Z1514 u94 94),(R Z4943 u20 20),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,(R Z5657 u29 29),Z2435,Z2435⟩,⟨(R Z3209 u94 94),Z6858,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z922,(R Z4416 u87 87),Z922,Z922⟩,⟨Z1807,(R (R Z5203 u20 20) u79 79),Z1807,Z1807⟩,⟨(R u49 Z2591 49),Z5774,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R Z7009 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7289 u64 64),(R u65 Z64 65)⟩,⟨Z1157,(R Z4739 u8 8),Z1157,Z1157⟩,⟨(R u38 Z2061 38),(R Z5361 u20 20),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2847,Z6438,Z2847,Z2847⟩⟩,⟨⟨Z317,(R (R Z3988 u8 8) u20 20),(R Z7654 u94 94),Z317⟩,⟨Z1383,(R (R Z4853 u8 8) u29 29),Z1383,Z1383⟩,⟨(R u107 Z2269 107),(R Z5494 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3056,Z6745,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z597 80),(R Z4234 u79 79),(R (R Z7786 u64 64) u94 94),(R u80 Z597 80)⟩,⟨(R u127 Z1602 127),(R Z4969 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2496 49),Z5678,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 Z3293 127),(R Z6882 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z972,(R Z4533 u29 29),Z972,Z972⟩,⟨Z1858,(R (R Z5229 u79 79) u87 87),Z1858,Z1858⟩,⟨(R Z2651 u20 20),(R Z5812 u120 120),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3521,(R (R Z7033 u64 64) u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,Z7462,(R u65 Z118 65)⟩,⟨(R (R Z1223 u20 20) u22 22),(R (R Z4775 u8 8) u79 79),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5385 u20 20),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),Z6542,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4023 u8 8),Z7676,(R u80 Z396 80)⟩,⟨Z1410,(R Z4874 u8 8),Z1410,Z1410⟩,⟨(R u45 Z2308 45),(R Z5530 u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3099,Z6806,Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4276 u20 20),Z7818,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1660,(R (R Z5008 u29 29) u120 120),Z1660,Z1660⟩,⟨(R u113 Z2518 113),(R Z5712 u29 29),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R Z6947 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z1026,Z4564,Z1026,Z1026⟩,⟨Z1889,(R (R Z5263 u29 29) u79 79),Z1889,Z1889⟩,⟨Z2681,Z5915,Z2681,Z2681⟩,⟨Z3575,Z7091,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R (R Z7144 u64 64) u94 94),(R u1 Z12 1)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4612,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u38 Z1969 38),(R Z5304 u79 79),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u38 Z2742 38),Z6118,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z179,Z3845,Z7546,Z179⟩,⟨Z1292,(R (R Z4803 u8 8) u22 22),Z1292,Z1292⟩,⟨(R u43 Z2213 43),(R (R Z5429 u22 22) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,Z6658,Z2983,Z2983⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4060 u20 20),Z7750,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1454 90),(R Z4928 u79 79),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z5570 u87 87),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3176,Z6844,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4359 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5048,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R (R Z5748 u29 29) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3412,(R Z6994 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7169 u64 64),Z35⟩,⟨(R Z1144 u70 70),Z4699,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z2043 u111 111),(R (R Z5331 u20 20) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2794,Z6374,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z201 1),Z3876,Z7613,(R u1 Z201 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4824 u8 8) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z5461 u22 22) u29 29),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3021 u63 63),(R Z6727 u70 70),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4116,(R Z7770 u94 94),(R u107 Z548 107)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z4950 u20 20),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5661 u29 29),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 Z3242 127),Z6865,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u90 Z927 90),Z4496,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1827 107),(R (R (R Z5208 u22 22) u79 79) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z5779 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,(R Z7016 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R Z7425 u94 94),(R u65 Z71 65)⟩,⟨Z1161,(R Z4744 u8 8),Z1161,Z1161⟩,⟨Z2080,(R (R Z5367 u20 20) u29 29),Z2080,Z2080⟩,⟨Z2856,Z6454,Z2856,Z2856⟩⟩,⟨⟨Z330,(R (R Z3996 u8 8) u87 87),(R (R Z7659 u64 64) u94 94),Z330⟩,⟨Z1391,(R (R Z4857 u8 8) u29 29),Z1391,Z1391⟩,⟨(R u107 Z2273 107),(R (R Z5499 u22 22) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3075 u64 64),Z6781,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4248 u79 79),(R Z7791 u94 94),(R u80 Z608 80)⟩,⟨Z1625,(R Z4977 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2505 49),Z5693,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3302,(R Z6895 u70 70),Z3302,Z3302⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4537 u29 29) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R (R Z5233 u79 79) u87 87),Z1867,Z1867⟩,⟨Z2662,Z5845,Z2662,Z2662⟩,⟨Z3543,(R Z7052 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3805,(R Z7473 u64 64),(R u65 Z128 65)⟩,⟨Z1239,(R (R Z4781 u8 8) u79 79),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5401 u20 20),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2949,Z6562,Z2949,Z2949⟩⟩,⟨⟨(R Z402 u70 70),(R Z4027 u8 8),(R Z7681 u64 64),(R Z402 u70 70)⟩,⟨Z1420,(R Z4889 u8 8),Z1420,Z1420⟩,⟨(R u45 Z2312 45),(R (R Z5537 u29 29) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3103,Z6813,Z3103,Z3103⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4300 u20 20) u120 120),Z7823,(R Z747 u16 16)⟩,⟨(R u80 Z1670 80),Z5014,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2523 49),(R Z5718 u29 29),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3341,(R Z6955 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z1030,Z4571,Z1030,Z1030⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z5268 u79 79),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u49 Z2699 49),Z6005,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3585,(R Z7109 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7154,(R u65 Z21 65)⟩,⟨Z1078,Z4655,Z1078,Z1078⟩,⟨Z2018,(R (R (R Z5313 u20 20) u22 22) u87 87),Z2018,Z2018⟩,⟨Z2769,Z6147,Z2769,Z2769⟩⟩,⟨⟨Z183,Z3854,Z7561,Z183⟩,⟨(R u90 Z1335 90),(R (R Z4808 u8 8) u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2224 43),(R Z5447 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2988 90),Z6690,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4078 u29 29),Z7754,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1503,(R (R Z4933 u79 79) u120 120),Z1503,Z1503⟩,⟨(R u109 Z2358 109),(R (R Z5577 u87 87) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R Z6848 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4384 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R (R (R Z5193 u20 20) u22 22) u79 79),Z1781,Z1781⟩,⟨Z2575,Z5756,Z2575,Z2575⟩,⟨Z3418,(R (R Z7000 u64 64) u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7256 u64 64),(R u1 Z39 1)⟩,⟨Z1149,(R Z4710 u120 120),Z1149,Z1149⟩,⟨(R Z2048 u111 111),(R (R Z5337 u20 20) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2813 u63 63),Z6406,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3918 u87 87),Z7637,(R u65 Z233 65)⟩,⟨Z1361,(R Z4843 u8 8),Z1361,Z1361⟩,⟨(R u43 Z2245 43),(R Z5467 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3035 107),Z6734,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z565,(R Z4206 u79 79),(R Z7776 u94 94),Z565⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z4957 u22 22),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u80 Z2480 80),Z5667,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u127 Z3252 127),Z6870,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z954,(R Z4513 u29 29),Z954,Z954⟩,⟨Z1841,(R (R Z5216 u22 22) u79 79),Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z5784 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R Z7022 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7431,(R u1 Z91 1)⟩,⟨Z1165,(R Z4748 u8 8),Z1165,Z1165⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z5371 u20 20) u29 29),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R Z2864 u64 64),Z6478,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4006 u8 8) u29 29),Z7667,(R (R Z351 u79 79) u87 87)⟩,⟨Z1398,(R Z4863 u8 8),Z1398,Z1398⟩,⟨(R u107 Z2277 107),(R (R Z5504 u22 22) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3083,Z6786,Z3083,Z3083⟩⟩,⟨⟨Z618,(R Z4265 u20 20),(R (R Z7796 u64 64) u94 94),Z618⟩,⟨Z1636,Z4997,Z1636,Z1636⟩,⟨(R u113 Z2509 113),Z5699,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R (R Z6916 u64 64) u70 70),Z3319,Z3319⟩⟩,⟨⟨Z1017,(R Z4543 u29 29),Z1017,Z1017⟩,⟨Z1879,(R Z5252 u79 79),Z1879,Z1879⟩,⟨Z2669,Z5855,Z2669,Z2669⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z150,Z3818,Z7477,Z150⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4787 u8 8) u20 20),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2175,(R (R Z5408 u20 20) u120 120),Z2175,Z2175⟩,⟨Z2960,(R Z6586 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u1 Z420 1),(R Z4032 u8 8),(R Z7687 u64 64),(R u1 Z420 1)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z4894 u8 8) u120 120),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 Z2317 109),(R Z5542 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3113 45),Z6822,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4323 u22 22),Z7827,(R u80 (R u78 Z814 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5018,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5722 u29 29),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,(R Z6972 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z1034,(R Z4576 u120 120),Z1034,Z1034⟩,⟨(R u38 Z1950 38),(R (R Z5273 u79 79) u120 120),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2712 113),(R Z6050 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3602,Z7114,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7159,(R u65 Z25 65)⟩,⟨Z1093,Z4673,Z1093,Z1093⟩,⟨Z2025,(R (R Z5321 u20 20) u22 22),Z2025,Z2025⟩,⟨(R (R Z2783 u102 102) u120 120),Z6209,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z188,Z3860,Z7571,Z188⟩,⟨(R u90 Z1342 90),(R (R Z4814 u8 8) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2229 107),(R Z5451 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2992 90),(R Z6716 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z512,Z4083,(R Z7758 u64 64),Z512⟩,⟨Z1507,(R (R Z4938 u20 20) u87 87),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5582 u87 87) u120 120),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3198,(R Z6852 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4408 u87 87) u120 120),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u43 Z1792 43),(R (R Z5198 u20 20) u79 79),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),Z5768,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,(R (R Z7004 u70 70) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7278,(R u1 Z43 1)⟩,⟨Z1153,(R (R Z4734 u8 8) u79 79),Z1153,Z1153⟩,⟨(R u38 Z2052 38),(R Z5357 u20 20),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2841,Z6422,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z3976 u8 8),Z7647,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1368,(R Z4847 u8 8),Z1368,Z1368⟩,⟨(R u43 Z2249 43),(R Z5471 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z6740,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z589,(R Z4216 u79 79),(R (R Z7781 u64 64) u94 94),Z589⟩,⟨Z1578,(R Z4963 u22 22),Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z5673,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z6874,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4518 u29 29),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,(R (R Z5223 u79 79) u87 87),Z1850,Z1850⟩,⟨Z2639,Z5802,Z2639,Z2639⟩,⟨Z3501,(R (R Z7026 u64 64) u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7456 u94 94),(R u1 Z104 1)⟩,⟨Z1172,(R (R (R Z4770 u8 8) u79 79) u87 87),Z1172,Z1172⟩,⟨(R (R Z2101 u102 102) u120 120),(R (R Z5378 u20 20) u120 120),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u49 Z2895 49),Z6518,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z386,(R Z4011 u8 8),(R Z7672 u64 64),Z386⟩,⟨Z1404,(R Z4869 u8 8),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R Z5523 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3094,(R Z6792 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4270 u20 20) u29 29),Z7803,(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5003 u29 29),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z5705,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,(R Z6940 u70 70),Z3323,Z3323⟩⟩,⟨⟨Z1021,(R Z4548 u29 29),Z1021,Z1021⟩,⟨Z1885,(R (R Z5258 u29 29) u79 79),Z1885,Z1885⟩,⟨(R Z2676 u120 120),(R Z5864 u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3557,(R Z7081 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3827,(R Z7488 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z4792 u8 8) u20 20),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2195,(R Z5415 u20 20),Z2195,Z2195⟩,⟨(R Z2971 u26 26),(R (R Z6599 u64 64) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z455,(R Z4037 u8 8),(R Z7735 u94 94),Z455⟩,⟨(R u90 Z1443 90),(R (R Z4899 u8 8) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2325 109),(R Z5548 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3141 109),Z6826,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4329 u22 22),Z7835,(R u80 (R u78 Z818 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5026,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5738 u29 29),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R Z6976 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z1038,Z4581,Z1038,Z1038⟩,⟨(R u38 Z1960 38),(R Z5280 u79 79),(R u38 Z1960 38),(R u38 Z1960 38)⟩,⟨(R u113 Z2719 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3614,Z7122,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z7140 u94 94),(R u1 Z8 1)⟩,⟨(R (R Z1063 u22 22) u29 29),Z4603,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨(R u38 Z1966 38),(R (R Z5299 u79 79) u120 120),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2734,(R Z6086 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z175,Z3837,(R Z7533 u94 94),Z175⟩,⟨(R u90 Z1284 90),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2205,(R (R Z5426 u22 22) u87 87),Z2205,Z2205⟩,⟨Z2978,Z6646,Z2978,Z2978⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4044 u8 8),Z7743,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R Z4925 u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2330 45),(R Z5556 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3151 109),Z6841,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4351 u22 22),(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1748 38),Z5042,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u113 Z2552 113),(R Z5744 u29 29),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3384,(R (R Z6981 u64 64) u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7164,(R u65 Z30 65)⟩,⟨Z1134,(R Z4694 u120 120),Z1134,Z1134⟩,⟨Z2035,(R (R Z5328 u20 20) u87 87),Z2035,Z2035⟩,⟨Z2790,Z6354,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7602 u94 94),(R u1 Z195 1)⟩,⟨(R u90 Z1353 90),(R (R Z4821 u8 8) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2238 107),(R (R Z5458 u22 22) u29 29),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3009 43),(R Z6724 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z532 43),Z4103,(R Z7767 u64 64),(R u43 Z532 43)⟩,⟨(R Z1515 u94 94),(R Z4947 u20 20),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2456 u64 64),(R Z5658 u29 29),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3210 u94 94),Z6859,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u90 Z923 90),Z4473,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1815 107),(R (R (R Z5204 u20 20) u79 79) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z5775 u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,(R Z7010 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7292 u64 64),(R u65 Z65 65)⟩,⟨Z1158,(R (R Z4740 u8 8) u29 29),Z1158,Z1158⟩,⟨(R u38 Z2063 38),(R (R Z5363 u20 20) u29 29),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2850,Z6442,Z2850,Z2850⟩⟩,⟨⟨Z318,(R (R Z3990 u8 8) u22 22),(R Z7655 u94 94),Z318⟩,⟨Z1384,(R (R Z4854 u8 8) u29 29),Z1384,Z1384⟩,⟨(R u107 Z2270 107),(R (R Z5495 u22 22) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R Z6747 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z602 80),(R Z4236 u79 79),(R Z7787 u94 94),(R u80 Z602 80)⟩,⟨(R u127 Z1605 127),(R Z4970 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2499 49),Z5688,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 Z3294 127),(R Z6886 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z982,(R Z4534 u29 29),Z982,Z982⟩,⟨Z1859,(R (R Z5230 u79 79) u87 87),Z1859,Z1859⟩,⟨(R Z2652 u20 20),Z5838,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3522,(R (R Z7035 u64 64) u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z7464,(R u65 Z125 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R Z4778 u8 8) u79 79),(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R (R Z1224 u8 8) u20 20) u22 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5386 u20 20) u120 120),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z397 80),(R Z4024 u8 8),(R Z7677 u64 64),(R u80 Z397 80)⟩,⟨Z1411,(R Z4884 u8 8),Z1411,Z1411⟩,⟨(R u45 Z2309 45),(R (R Z5532 u29 29) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3100,Z6808,Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4293 u20 20),Z7819,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u80 Z1661 80),(R Z5009 u29 29),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2519 113),(R (R Z5713 u29 29) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3333,(R (R Z6950 u70 70) u94 94),Z3333,Z3333⟩⟩,⟨⟨Z1027,Z4565,Z1027,Z1027⟩,⟨Z1890,(R (R (R Z5264 u29 29) u79 79) u120 120),Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z5978,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3578,Z7095,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7145,(R u1 Z18 1)⟩,⟨(R Z1068 u29 29),Z4616,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1996,(R Z5305 u79 79),Z1996,Z1996⟩,⟨(R u38 Z2748 38),Z6126,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z180,Z3847,(R Z7551 u64 64),Z180⟩,⟨Z1293,(R (R Z4804 u8 8) u22 22),Z1293,Z1293⟩,⟨(R u43 Z2214 43),(R (R Z5443 u22 22) u29 29),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2984,Z6666,Z2984,Z2984⟩⟩,⟨⟨(R u78 Z492 78),(R Z4062 u22 22),Z7751,(R u78 Z492 78)⟩,⟨(R u90 Z1455 90),(R Z4930 u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2335 45),(R Z5572 u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),Z6845,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4376 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1778 u102 102),Z5049,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2556 113),(R Z5750 u29 29),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3413,(R Z6995 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7209,(R u1 Z36 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4700,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z2044 u111 111),(R (R Z5334 u20 20) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2797,Z6378,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z206 1),Z3878,Z7618,(R u1 Z206 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4838 u8 8) u29 29),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2242,(R (R Z5462 u22 22) u29 29),Z2242,Z2242⟩,⟨(R u107 Z3028 107),(R Z6728 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4190 u20 20) u79 79),(R Z7771 u94 94),(R u107 Z554 107)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z4954 u22 22),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5663,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 Z3244 127),Z6866,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z932,Z4505,Z932,Z932⟩,⟨(R u107 Z1828 107),(R (R Z5210 u22 22) u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z5780,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z7019 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3762,Z7427,(R Z87 u70 70)⟩,⟨Z1162,(R Z4745 u8 8),Z1162,Z1162⟩,⟨Z2082,(R (R Z5368 u20 20) u29 29),Z2082,Z2082⟩,⟨Z2859,(R Z6458 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z333,(R Z4003 u8 8),Z7660,Z333⟩,⟨Z1392,(R Z4859 u8 8),Z1392,Z1392⟩,⟨(R u107 Z2274 107),(R Z5500 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3077 u64 64),Z6783,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4254 u20 20) u22 22),(R Z7792 u94 94),(R u80 Z609 80)⟩,⟨Z1626,(R Z4991 u29 29),Z1626,Z1626⟩,⟨(R u113 Z2506 113),(R Z5694 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3316 u120 120),(R Z6898 u70 70),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z986,(R (R Z4539 u29 29) u120 120),Z986,Z986⟩,⟨Z1875,(R (R Z5247 u29 29) u79 79),Z1875,Z1875⟩,⟨Z2663,(R Z5847 u120 120),Z2663,Z2663⟩,⟨Z3545,Z7068,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3806,Z7474,(R u65 Z130 65)⟩,⟨Z1241,(R (R Z4782 u8 8) u79 79),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5403 u20 20),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2952,(R Z6566 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z406,(R Z4028 u8 8),Z7682,Z406⟩,⟨Z1423,(R (R Z4890 u8 8) u120 120),Z1423,Z1423⟩,⟨(R u109 Z2314 109),(R (R (R Z5538 u29 29) u87 87) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3104,Z6819,Z3104,Z3104⟩⟩,⟨⟨(R Z748 u16 16),(R Z4308 u20 20),Z7824,(R Z748 u16 16)⟩,⟨(R u80 Z1671 80),Z5015,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2524 49),(R Z5719 u29 29),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R Z6958 u64 64) u70 70),Z3351,Z3351⟩⟩,⟨⟨Z1031,Z4572,Z1031,Z1031⟩,⟨(R u109 Z1930 109),(R Z5270 u79 79),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),Z6006,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3598,Z7111,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7155,(R u65 Z22 65)⟩,⟨(R Z1089 u87 87),Z4656,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2020,(R (R Z5315 u20 20) u22 22),Z2020,Z2020⟩,⟨Z2778,Z6154,Z2778,Z2778⟩⟩,⟨⟨Z185,Z3855,(R Z7563 u64 64),Z185⟩,⟨(R u90 Z1336 90),(R (R (R Z4809 u8 8) u22 22) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2225 43),(R Z5448 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,Z6694,Z2989,Z2989⟩⟩,⟨⟨(R u78 Z503 78),(R Z4080 u29 29),Z7755,(R u78 Z503 78)⟩,⟨Z1504,(R Z4934 u79 79),Z1504,Z1504⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5578 u87 87),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3184 u64 64),(R Z6849 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z883,(R Z4388 u87 87),Z883,Z883⟩,⟨(R Z1782 u102 102),(R (R (R Z5194 u20 20) u79 79) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2576 49),(R Z5757 u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3420,(R (R Z7001 u70 70) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7259 u94 94),(R u1 Z40 1)⟩,⟨Z1150,(R Z4712 u120 120),Z1150,Z1150⟩,⟨Z2049,(R (R Z5338 u20 20) u87 87),Z2049,Z2049⟩,⟨(R u127 Z2827 127),Z6410,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3973 u8 8),Z7644,(R u65 Z237 65)⟩,⟨Z1362,(R Z4844 u8 8),Z1362,Z1362⟩,⟨(R u43 Z2246 43),(R Z5468 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z6736,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z579,(R Z4208 u79 79),(R Z7777 u94 94),Z579⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4960 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u80 Z2481 80),(R Z5668 u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u127 Z3255 127),Z6871,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4514 u29 29),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1843,(R (R Z5217 u22 22) u79 79),Z1843,Z1843⟩,⟨Z2626,Z5786,Z2626,Z2626⟩,⟨Z3496,(R Z7023 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,Z7447,(R u1 Z92 1)⟩,⟨Z1166,(R Z4749 u8 8),Z1166,Z1166⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z5375 u20 20),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R Z2865 u64 64),Z6486,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4007 u8 8) u29 29),Z7668,(R (R Z352 u79 79) u87 87)⟩,⟨Z1400,(R (R Z4864 u8 8) u120 120),Z1400,Z1400⟩,⟨(R u107 Z2278 107),(R Z5506 u22 22),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3089,Z6787,Z3089,Z3089⟩⟩,⟨⟨(R u45 Z631 45),(R Z4267 u20 20),Z7797,(R u45 Z631 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4998 u120 120),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5700,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z6932 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z1018,(R Z4544 u29 29),Z1018,Z1018⟩,⟨Z1881,(R Z5253 u79 79),Z1881,Z1881⟩,⟨Z2670,(R Z5857 u120 120),Z2670,Z2670⟩,⟨Z3551,Z7076,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z156,Z3823,(R Z7478 u64 64),Z156⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z4788 u8 8) u20 20) u29 29),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2176,(R Z5409 u20 20),Z2176,Z2176⟩,⟨Z2963,(R Z6590 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4033 u8 8) u120 120),(R (R Z7704 u64 64) u94 94),(R u1 Z423 1)⟩,⟨(R u90 Z1440 90),(R Z4895 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2322 109),(R Z5545 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z6823,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4325 u22 22) u29 29),(R Z7829 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5019,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5723 u29 29),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,(R (R Z6973 u70 70) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z1035,Z4577,Z1035,Z1035⟩,⟨(R u38 Z1955 38),(R Z5274 u79 79),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2713 113),(R Z6054 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3603,Z7115,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7160,(R u65 Z26 65)⟩,⟨(R Z1094 u87 87),Z4675,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2026,(R (R Z5322 u20 20) u22 22),Z2026,Z2026⟩,⟨(R (R Z2784 u102 102) u120 120),Z6298,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z189,Z3861,Z7572,Z189⟩,⟨(R u90 Z1343 90),(R (R (R Z4815 u8 8) u29 29) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2230 107),(R Z5452 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2993,(R Z6719 u70 70),Z2993,Z2993⟩⟩,⟨⟨(R u43 Z519 43),Z4094,Z7760,(R u43 Z519 43)⟩,⟨Z1509,(R Z4940 u20 20),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5584 u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3206 u94 94),(R (R Z6855 u64 64) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4411 u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1793 43),(R (R Z5199 u20 20) u79 79),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2587 49),(R Z5770 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3437,(R (R Z7005 u70 70) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7280,(R u1 Z44 1)⟩,⟨Z1154,(R (R Z4735 u8 8) u20 20),Z1154,Z1154⟩,⟨Z2055,(R Z5358 u20 20),Z2055,Z2055⟩,⟨Z2843,Z6426,Z2843,Z2843⟩⟩,⟨⟨Z300,(R (R Z3982 u8 8) u79 79),Z7649,Z300⟩,⟨Z1369,(R (R Z4849 u8 8) u29 29),Z1369,Z1369⟩,⟨(R u43 Z2250 43),(R Z5476 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),Z6741,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4220 u79 79),(R Z7782 u94 94),(R Z590 u16 16)⟩,⟨Z1580,(R Z4964 u22 22),Z1580,Z1580⟩,⟨(R u49 Z2492 49),Z5675,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z6875,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z962,(R Z4520 u29 29),Z962,Z962⟩,⟨Z1851,(R (R (R Z5224 u29 29) u79 79) u87 87),Z1851,Z1851⟩,⟨Z2640,Z5808,Z2640,Z2640⟩,⟨Z3505,(R Z7027 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R Z7457 u94 94),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z4772 u8 8) u79 79),Z1201,Z1201⟩,⟨Z2102,(R Z5379 u20 20),Z2102,Z2102⟩,⟨(R u49 Z2902 49),Z6522,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4012 u8 8),Z7673,(R u80 Z387 80)⟩,⟨Z1407,(R Z4871 u8 8),Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R Z5526 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3095,Z6794,Z3095,Z3095⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4271 u20 20) u29 29),Z7804,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1656,(R Z5005 u29 29),Z1656,Z1656⟩,⟨(R u113 Z2515 113),(R Z5708 u29 29),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,(R Z6941 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z1022,Z4553,Z1022,Z1022⟩,⟨Z1886,(R (R Z5259 u29 29) u79 79),Z1886,Z1886⟩,⟨(R Z2677 u120 120),Z5866,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3559,Z7083,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3829,(R Z7492 u94 94),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1278 u26 26),(R (R Z4794 u8 8) u20 20),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R (R Z5419 u22 22) u87 87),Z2201,Z2201⟩,⟨(R Z2972 u26 26),Z6610,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z459,(R Z4039 u8 8),(R Z7736 u94 94),Z459⟩,⟨Z1447,(R Z4901 u8 8),Z1447,Z1447⟩,⟨(R u109 Z2326 109),(R Z5549 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z6828 u64 64),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4330 u22 22),(R Z7836 u64 64),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5027,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z5739 u29 29) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3376,(R Z6977 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z1039,Z4583,Z1039,Z1039⟩,⟨(R u38 Z1961 38),(R (R Z5281 u79 79) u120 120),(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R u113 Z2720 113),(R Z6070 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3615,Z7129,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7141 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z4605 u120 120),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨(R u38 Z1967 38),(R Z5300 u79 79),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2736,(R Z6094 u70 70),Z2736,Z2736⟩⟩,⟨⟨Z176,Z3842,(R Z7535 u94 94),Z176⟩,⟨(R u90 Z1286 90),(R (R Z4801 u8 8) u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2206,(R (R (R Z5427 u22 22) u87 87) u120 120),Z2206,Z2206⟩,⟨(R u90 Z2979 90),(R Z6650 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4054 u79 79),Z7744,(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1452 90),(R (R Z4926 u29 29) u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z5567 u87 87),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4355 u22 22) u120 120),(R Z7850 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1749 38),Z5044,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u113 Z2553 113),(R Z5745 u29 29),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R (R Z6983 u70 70) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7166 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4696 u120 120),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2038,(R (R (R Z5329 u20 20) u29 29) u87 87),Z2038,Z2038⟩,⟨Z2791,Z6362,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R (R Z7604 u64 64) u94 94),(R u1 Z199 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z4822 u8 8) u87 87) u120 120),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z5459 u22 22) u29 29),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3015 43),(R Z6725 u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4104,(R Z7768 u64 64),(R u107 Z542 107)⟩,⟨(R Z1516 u94 94),(R (R Z4948 u20 20) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2457 u16 16),(R (R Z5659 u29 29) u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 Z3239 127),Z6863,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u90 Z924 90),Z4475,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1818 107),(R (R Z5205 u20 20) u79 79),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z5776,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R Z7012 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7404,(R u65 Z69 65)⟩,⟨Z1159,(R Z4741 u8 8),Z1159,Z1159⟩,⟨Z2066,(R (R Z5364 u20 20) u29 29),Z2066,Z2066⟩,⟨Z2852,(R Z6446 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z320,(R (R Z3992 u8 8) u22 22),(R Z7656 u94 94),Z320⟩,⟨Z1385,(R (R (R Z4855 u8 8) u29 29) u120 120),Z1385,Z1385⟩,⟨(R u107 Z2271 107),(R Z5496 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),Z6758,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4240 u79 79) u120 120),(R Z7788 u94 94),(R u80 Z603 80)⟩,⟨(R u127 Z1611 127),(R Z4974 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2502 49),Z5690,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u127 Z3296 127),(R Z6887 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4535 u29 29),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,(R (R (R Z5231 u79 79) u87 87) u120 120),Z1862,Z1862⟩,⟨(R Z2653 u20 20),(R Z5839 u120 120),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3524,(R (R Z7036 u64 64) u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,Z7468,(R u65 Z126 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R Z4779 u8 8) u79 79),(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R (R Z1227 u8 8) u20 20) u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5387 u20 20),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩,⟨⟨Z398,(R Z4025 u8 8),Z7678,Z398⟩,⟨Z1413,(R (R Z4885 u8 8) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2310 45),(R (R Z5533 u29 29) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3101,Z6811,Z3101,Z3101⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4295 u20 20),Z7820,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u80 Z1668 80),(R Z5010 u29 29),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2521 113),(R Z5714 u29 29),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R Z6951 u70 70),Z3337,Z3337⟩⟩,⟨⟨Z1028,Z4568,Z1028,Z1028⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z5265 u29 29) u79 79),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u49 Z2688 49),Z5990,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3581,(R Z7098 u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7146,(R u65 Z19 65)⟩,⟨Z1076,Z4652,Z1076,Z1076⟩,⟨Z2006,(R (R Z5307 u79 79) u120 120),Z2006,Z2006⟩,⟨(R u38 Z2751 38),(R Z6134 u94 94),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z181,Z3848,Z7553,Z181⟩,⟨Z1299,(R (R Z4806 u8 8) u22 22),Z1299,Z1299⟩,⟨(R u43 Z2222 43),(R Z5444 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2985 90),Z6674,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4064 u22 22),Z7752,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1459,(R Z4931 u79 79),Z1459,Z1459⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z5573 u87 87) u120 120),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R Z3180 u64 64),Z6846,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4379 u29 29) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1779 u102 102),(R Z5051 u120 120),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2557 113),Z5754,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3415,(R Z6997 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7232,(R u1 Z37 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4701,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2046 u111 111),(R (R Z5335 u20 20) u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2809 u63 63),Z6386,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z231 65),Z3879,(R Z7622 u64 64),(R u65 Z231 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4839 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2243 43),(R Z5464 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z6730 u64 64) u70 70),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4192 u20 20) u79 79),(R Z7772 u94 94),(R u107 Z558 107)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R Z4955 u22 22) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u80 Z2476 80),Z5665,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u127 Z3246 127),(R Z6868 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z936,Z4507,Z936,Z936⟩,⟨Z1837,(R (R (R Z5211 u22 22) u29 29) u79 79),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z5781,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R Z7020 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7428,Z88⟩,⟨Z1163,(R Z4746 u8 8),Z1163,Z1163⟩,⟨Z2084,(R (R (R Z5369 u20 20) u29 29) u120 120),Z2084,Z2084⟩,⟨(R Z2861 u64 64),Z6466,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4004 u8 8),Z7662,(R (R Z347 u79 79) u87 87)⟩,⟨Z1393,(R Z4861 u8 8),Z1393,Z1393⟩,⟨(R u107 Z2275 107),(R Z5501 u22 22),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3078 u64 64),(R Z6784 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4259 u20 20) u87 87),(R (R Z7793 u64 64) u94 94),(R u80 Z610 80)⟩,⟨Z1627,Z4992,Z1627,Z1627⟩,⟨(R u113 Z2507 113),Z5696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R Z6905 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4540 u29 29) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,(R Z5248 u79 79),Z1876,Z1876⟩,⟨Z2664,(R Z5853 u120 120),Z2664,Z2664⟩,⟨Z3546,Z7070,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z7475,Z139⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z4784 u8 8) u20 20) u22 22),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2155,(R (R Z5404 u20 20) u120 120),Z2155,Z2155⟩,⟨Z2957,(R Z6574 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u1 Z411 1),(R Z4030 u8 8),(R Z7684 u64 64),(R u1 Z411 1)⟩,⟨Z1432,(R Z4891 u8 8),Z1432,Z1432⟩,⟨(R u109 Z2315 109),(R (R Z5539 u29 29) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R Z6820 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4315 u22 22) u87 87),Z7825,(R Z749 u16 16)⟩,⟨(R Z1673 u94 94),Z5016,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2525 49),(R Z5720 u29 29),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,(R Z6959 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1032,(R Z4573 u120 120),Z1032,Z1032⟩,⟨(R u109 Z1931 109),(R Z5271 u79 79),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2705,Z6007,Z2705,Z2705⟩,⟨Z3599,Z7112,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7157 u64 64),(R u65 Z23 65)⟩,⟨(R Z1090 u87 87),Z4664,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2021,(R (R (R Z5316 u20 20) u22 22) u29 29),Z2021,Z2021⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6166 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z186,Z3858,Z7568,Z186⟩,⟨(R u90 Z1337 90),(R (R Z4810 u8 8) u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2226 107),(R Z5449 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2990 90),(R Z6698 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4081,Z7756,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1505,(R Z4935 u79 79),Z1505,Z1505⟩,⟨(R u109 Z2361 109),(R Z5579 u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3186,(R Z6850 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4400 u87 87),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1784,(R (R Z5196 u20 20) u79 79),Z1784,Z1784⟩,⟨(R u49 Z2577 49),Z5758,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3432,(R (R Z7002 u70 70) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7261 u94 94),(R u1 Z41 1)⟩,⟨Z1151,(R Z4716 u120 120),Z1151,Z1151⟩,⟨(R u38 Z2050 38),(R (R Z5352 u20 20) u29 29),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u127 Z2830 127),(R Z6414 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3974 u8 8),Z7645,(R u65 Z239 65)⟩,⟨Z1365,(R (R Z4845 u8 8) u120 120),Z1365,Z1365⟩,⟨(R u43 Z2247 43),(R (R Z5469 u22 22) u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z6738,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4210 u29 29) u79 79),(R Z7778 u94 94),(R Z587 u16 16)⟩,⟨Z1572,(R Z4961 u22 22),Z1572,Z1572⟩,⟨(R Z2482 u111 111),Z5669,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z6872,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4515 u29 29),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1847,(R (R (R Z5218 u22 22) u79 79) u120 120),Z1847,Z1847⟩,⟨Z2628,Z5797,Z2628,Z2628⟩,⟨Z3498,(R Z7024 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3771,Z7451,(R u1 Z100 1)⟩,⟨Z1167,(R (R (R Z4768 u8 8) u20 20) u79 79),Z1167,Z1167⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z5376 u20 20),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R Z2866 u64 64),Z6494,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4008 u8 8) u29 29),Z7669,(R u80 Z384 80)⟩,⟨Z1401,(R Z4865 u8 8),Z1401,Z1401⟩,⟨Z2294,(R (R Z5521 u29 29) u87 87),Z2294,Z2294⟩,⟨Z3091,Z6789,Z3091,Z3091⟩⟩,⟨⟨(R u45 Z633 45),(R Z4268 u20 20),Z7798,(R u45 Z633 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5000,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z5702 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R Z6934 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z1019,(R Z4545 u29 29),Z1019,Z1019⟩,⟨Z1882,(R (R Z5254 u79 79) u120 120),Z1882,Z1882⟩,⟨Z2674,Z5860,Z2674,Z2674⟩,⟨Z3553,Z7078,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3825,Z7483,(R (R Z162 u8 8) u20 20)⟩,⟨Z1254,(R (R Z4789 u8 8) u20 20),Z1254,Z1254⟩,⟨Z2177,(R Z5410 u20 20),Z2177,Z2177⟩,⟨(R Z2968 u26 26),(R (R Z6597 u64 64) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4035 u8 8) u120 120),Z7723,(R u65 Z434 65)⟩,⟨(R u90 Z1441 90),(R Z4896 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2323 109),(R Z5546 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),Z6824,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4326 u22 22) u29 29),(R Z7831 u64 64),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5022,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5734 u29 29) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,(R Z6974 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z1036,Z4579,Z1036,Z1036⟩,⟨(R u38 Z1956 38),(R Z5275 u79 79),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2714 113),(R Z6058 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3604,(R Z7117 u64 64),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,Z7161,(R u65 Z27 65)⟩,⟨Z1122,(R Z4679 u120 120),Z1122,Z1122⟩,⟨Z2028,(R (R (R Z5323 u20 20) u22 22) u120 120),Z2028,Z2028⟩,⟨(R Z2785 u102 102),Z6318,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z190,Z3863,Z7573,Z190⟩,⟨(R u90 Z1347 90),(R (R Z4816 u8 8) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2232 107),(R (R Z5454 u22 22) u29 29),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R Z6721 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z521 43),Z4096,(R Z7762 u64 64),(R u43 Z521 43)⟩,⟨Z1510,(R (R Z4941 u20 20) u29 29),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5653 u29 29),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3207 u94 94),Z6856,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4412 u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u43 Z1801 43),(R (R Z5201 u20 20) u79 79),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),Z5771,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,(R (R Z7006 u70 70) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7281,(R u1 Z45 1)⟩,⟨Z1155,(R (R Z4736 u8 8) u22 22),Z1155,Z1155⟩,⟨Z2057,(R (R Z5359 u20 20) u120 120),Z2057,Z2057⟩,⟨Z2844,Z6430,Z2844,Z2844⟩⟩,⟨⟨Z314,(R (R Z3983 u8 8) u79 79),(R Z7651 u64 64),Z314⟩,⟨Z1381,(R (R Z4850 u8 8) u29 29),Z1381,Z1381⟩,⟨(R u43 Z2251 43),(R (R Z5477 u22 22) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3052,Z6742,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z592 80),(R Z4228 u79 79),(R Z7783 u94 94),(R u80 Z592 80)⟩,⟨Z1589,(R Z4967 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2494 49),(R Z5676 u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6878,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z970,(R Z4528 u29 29),Z970,Z970⟩,⟨Z1853,(R (R Z5225 u79 79) u87 87),Z1853,Z1853⟩,⟨Z2645,Z5809,Z2645,Z2645⟩,⟨Z3517,(R (R Z7030 u64 64) u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R (R Z7460 u64 64) u94 94),(R u65 Z116 65)⟩,⟨Z1210,(R (R (R Z4773 u8 8) u29 29) u79 79),Z1210,Z1210⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5380 u20 20),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2916,Z6526,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z388 80),(R Z4014 u8 8),Z7674,(R u80 Z388 80)⟩,⟨Z1408,(R (R Z4872 u8 8) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z5527 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3096,Z6796,Z3096,Z3096⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4272 u20 20) u29 29),(R Z7807 u64 64),(R u109 Z663 109)⟩,⟨(R u80 Z1657 80),(R Z5006 u29 29),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2516 113),(R Z5710 u29 29),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R Z6942 u70 70),Z3325,Z3325⟩⟩,⟨⟨Z1023,Z4555,Z1023,Z1023⟩,⟨Z1887,(R (R Z5261 u29 29) u79 79),Z1887,Z1887⟩,⟨(R Z2679 u120 120),(R Z5869 u120 120),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3560,Z7087,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3830,Z7505,(R (R Z167 u8 8) u20 20)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z4795 u8 8) u20 20) u120 120),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2202,(R (R (R Z5420 u22 22) u29 29) u87 87),Z2202,Z2202⟩,⟨Z2973,Z6630,Z2973,Z2973⟩⟩,⟨⟨Z463,(R Z4040 u8 8),(R Z7737 u94 94),Z463⟩,⟨Z1448,(R (R Z4921 u20 20) u79 79),Z1448,Z1448⟩,⟨(R u109 Z2327 109),(R Z5552 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z6833,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u80 Z820 80),(R Z4331 u22 22),(R Z7839 u64 64),(R u80 Z820 80)⟩,⟨Z1731,Z5037,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z5740 u29 29),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3378,(R Z6978 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z1040,Z4584,Z1040,Z1040⟩,⟨(R u38 Z1962 38),(R Z5293 u79 79),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2725 113),(R Z6074 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3616,Z7130,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33202 ok33202)
