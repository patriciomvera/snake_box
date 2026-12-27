import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 127554691580040) (lf 113254932676638) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912455614601) (lf 1071972721200316458) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 8781695095570539806740) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454313395251101828) (lf 13086752826) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458745999) (lf 8855392010868080934952) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 8560036922513145774088) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762365821102) (lf 936856480001851428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 114358941237384) (lf 79173159174160) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802505339063) (lf 109957605818426) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827033) (lf 882796790993436684) (lf 1827033) (lf 1827033)) (node (lf 15638143161) (lf 8560145027595900534826) (lf 15638143161) (lf 15638143161))) (node (node (lf 4362330129) (lf 918817891968090136) (lf 4362330129) (lf 4362330129)) (node (lf 69823216672799) (lf 1144030862041153620) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 936826793187639310) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 8560172053591711318066) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 1080976068271767582) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 1044957721042681906) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 801734195516096548) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 116561319559252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 7600977387255553949740) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750363153) (lf 8560090965708674318344) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312604388730732592) (lf 9002776811174164250662) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876933) (lf 8855355968876922372112) (lf 10268876933) (lf 10268876933)) (node (lf 3825655849) (lf 109957605818432) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 101158828245004) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 846777889042399280) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 954846692208443416) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362543153) (lf 14160363532) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 8781496933888400261134) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 7674701319752812838968) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 139646433460254) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344237589254090412032012) (lf 1099005866588143720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 127550328537124) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431687) (lf 79169132412944) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852204083) (lf 95665833639982) (lf 7852204083) (lf 7852204083)) (node (lf 941365585509941392) (lf 9003056017858387312648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880243) (lf 7674674288259443916838) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 900803493189894168) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1080980466318344256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 855785088431357964) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 936853181466918960) (lf 3252619) (lf 3252619))) (node (node (lf 127005875298439) (lf 94562295316510) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 14160363556) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1098959680723779604) (lf 15906676933) (lf 15906676933)) (node (lf 3408201) (lf 7231979464182001549372) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92918464454791) (lf 112163272884254) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637904994319) (lf 1144006672785031208) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197556239) (lf 6936615357632695353352) (lf 61028197556239) (lf 61028197556239)) (node (lf 110621361578709332299202606) (lf 1062950674377408548) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 26939175854089) (lf 774698307187736592) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852040213) (lf 1144014369366474806) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771093) (lf 93461307228172) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 855777391849898026) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080595979) (lf 6715398552731947221016) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 1144024264971386952) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1044942872669356044) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 1099005860212703280) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 954863182198259742) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 134155384815652) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 8707664924895688933396) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 9003056047545201262654) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 8322023454) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 122608163455024) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 91262686642212) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 112163272884288) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 94562295431212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 8781415865796572561416) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1044949469739221028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812127763) (lf 927820693310537744) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 112156629106746) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 1098969576328445964) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 8560226092389193351210) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509764625) (lf 1080947480969347096) (lf 6509764625) (lf 6509764625)) (node (lf 12819284142) (lf 122604673597448) (lf 12819284142) (lf 12819284142)) (node (lf 843843) (lf 7674611224670521081870) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 9002947954557074407474) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 113256140750878) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1004417078461595704) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 882798990016725028) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 13087244384) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 94566322274348) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 8560117987306438590472) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192074449) (lf 855775192826642470) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954846693886673028) (lf 954842292282884112) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 927853678659469376) (lf 4362543129) (lf 4362543129)) (node (lf 1777877) (lf 114354578391052) (lf 1777877) (lf 1777877)) (node (lf 14093884494345342271550) (lf 1044936275599491120) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120685952419553314) (lf 774711497837576222) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 122608297689100) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9003083042754686468110) (lf 7047258181) (lf 7047258181)) (node (lf 3162431) (lf 9002866893062316474424) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11208302727) (lf 107212047908880) (lf 11208302727) (lf 11208302727)) (node (lf 12617883818) (lf 783718698434543656) (lf 12617883818) (lf 12617883818)) (node (lf 130305886871749) (lf 765686706262343688) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 828760191729549348) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783705509597364358) (lf 954842291477135376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3422855189) (lf 95665833902126) (lf 3422855189) (lf 3422855189)) (node (lf 696403) (lf 801718802353078284) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 7231979452087373643814) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462601) (lf 83569326407704) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 8322285632) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827019) (lf 1098979471933243404) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 1098982770468175920) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981128999046) (lf 819750793317302302) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7822338331541218279556) (lf 116010825220132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 7010528441314304147476) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 7674728343549600366652) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110512261111943) (lf 131954482479134) (lf 110512261111943) (lf 110512261111943)) (node (lf 61027123585067) (lf 954855485616947240) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 7674512142180183867400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058031) (lf 882808885621522468) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 783705506442493968) (lf 1140957193) (lf 1140957193)) (node (lf 11363716799950965997588) (lf 1080963973644025910) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8117540287063797563540) (lf 103358119837708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 1098971775351783466) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845205) (lf 783709904489005080) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956087) (lf 9371873843126332932172) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369933) (lf 1062963868517138444) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 7010591508201761865778) (lf 3490079) (lf 3490079))) (node (node (lf 31338833158153) (lf 1144014369366392862) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1004403883113906214) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 7674674278363839266836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490135) (lf 8707908152260916215888) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 129204227498123) (lf 954873077803057182) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311039013001) (lf 129756532932656) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 855775192826560548) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 6442999872) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 927836086473326636) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 855758700152225800) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 1071984262045827108) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 79173159223312) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1144027563506122810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 846770192460890124) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 846774590507466800) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 7600959361861928157208) (lf 319523) (lf 319523)) (node (lf 139650796011694) (lf 1004403881100640264) (lf 139650796011694) (lf 139650796011694)) (node (lf 1925349) (lf 936826793187737614) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 8781713126461723738162) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 116554675683358) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 1099000916973879352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 1071950177184858148) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 43432789794827) (lf 684626312090026000) (lf 43432789794827) (lf 43432789794827)) (node (lf 12215279762) (lf 95661807058990) (lf 12215279762) (lf 12215279762)) (node (lf 132505178595529) (lf 7674692286165279014920) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177937) (lf 1062940778772693030) (lf 16175177937) (lf 16175177937))) (node (node (lf 3691241495) (lf 1080943083728535568) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 112158508154944) (lf 12416639129) (lf 12416639129)) (node (lf 1777817) (lf 134148203610124) (lf 1777817) (lf 1777817)) (node (lf 17114816703) (lf 855787287454646320) (lf 17114816703) (lf 17114816703))) (node (node (lf 96218610196615) (lf 92363272028190) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 122605478903828) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 801722100888141844) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 8781587028970692018232) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 107212585041944) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9371729708147047514152) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 846751500762972168) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826572574767) (lf 936846584397053988) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837190414786694) (lf 1143993478645268496) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4094107669) (lf 100063880101942) (lf 4094107669) (lf 4094107669)) (node (lf 1990867) (lf 936826793187459084) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 8781532975879558823974) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 828746454143238280) (lf 6715371531134182948888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 7600977402648716738632) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1044938474622779404) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 1071964470836232240) (lf 3195149) (lf 3195149))) (node (node (lf 31338833174565) (lf 95663954444318) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 122608297689124) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 882786895388868628) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 9002947960054632546364) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001325701) (lf 107213926957100) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105904807) (lf 1144006672785080360) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 846751500763168776) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 1071960072789655588) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 819734301314039824) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 112155286831162) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 127550328438796) (lf 974937) (lf 974937)) (node (lf 2007273) (lf 8560090984400371990570) (lf 2007273) (lf 2007273))) (node (node (lf 120958896783508) (lf 819738699360550936) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576148527) (lf 1144026463994642508) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 1071986461069115404) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 9002839868166017318962) (lf 3309861) (lf 3309861))) (node (node (lf 57728186064937) (lf 113254932627486) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 116009885630506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 7010609506107596963860) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490139) (lf 8781713156148537688168) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 128654404575370) (lf 1144024264971190302) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560226109437932765320) (lf 1004403883919212594) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 1062940778772611108) (lf 16846282987) (lf 16846282987))) (node (node (lf 909820593553129611) (lf 918844288233209928) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737416605737) (lf 94566322012204) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1062924286098276360) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 1099009158747635748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704425477) (lf 8855337954478412857360) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651826838) (lf 139646433230906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 1044928579017981964) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675216444) (lf 1044932977064558640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2751766533) (lf 918817893310365720) (lf 2751766533) (lf 2751766533)) (node (lf 4362592305) (lf 1044957718224109576) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 7674674275065304383502) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 7674692312553558081592) (lf 3408183) (lf 3408183)))) (node (node (node (lf 107762072748165) (lf 3539325) (lf 107762072748165) (lf 107762072748165)) (node (lf 33538393350157) (lf 131948912312350) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 1044957721847988286) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 103358119936036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81605370723245044590043142) (lf 774698303697960976) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 133053122240658) (lf 918829986595995694) (lf 133053122240658) (lf 133053122240658)) (node (lf 114912724066449) (lf 8781505937789120135176) (lf 114912724066449) (lf 114912724066449)) (node (lf 111830139851395719213236274) (lf 7010564480006927826982) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282175639) (lf 783709901133430808) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 1080977167783411776) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 1044932977064558604) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 1062952873400696880) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774343) (lf 1080956277062172702) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 122606686879780) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 882786895388770324) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 9003056044246666379320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134925950983) (lf 107214597963806) (lf 40134925950983) (lf 40134925950983)) (node (lf 61026184060971) (lf 9371765736944066543656) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472298815684) (lf 1098953083653816328) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438094895) (lf 846777889042399268) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1140973581) (lf 756683908678221840) (lf 1140973581) (lf 1140973581)) (node (lf 7852204053) (lf 954863182198341686) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632900) (lf 882786895388639244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023667) (lf 9003083055948826001446) (lf 2023667) (lf 2023667))) (node (node (lf 972878684850667656) (lf 756688306724732952) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548460) (lf 8855365006862502707272) (lf 1548460) (lf 1548460)) (node (lf 2056347) (lf 1044939574134423564) (lf 2056347) (lf 2056347)) (node (lf 3211535) (lf 1071971067906097200) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663433) (lf 100059853537310) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 127558314950692) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1098959680723877908) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 8560226103384309628990) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110512261177481) (lf 107214598045750) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 9371846801737359360040) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297806) (lf 1071931485487136776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 1044939574134423588) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44533509398537) (lf 9371765723749927010320) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957911) (lf 131948912050234) (lf 101717107957911) (lf 101717107957911)) (node (lf 974919) (lf 91262686642188) (lf 974919) (lf 974919)) (node (lf 16443449529) (lf 8560118005998136262698) (lf 16443449529) (lf 16443449529))) (node (node (lf 86441664369572064459407374) (lf 954846689523875864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 1144027563506270286) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 828740400520134670) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 7674701316454277955634) (lf 3309863) (lf 3309863))) (node (node (lf 128105521160359) (lf 8321974302) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 1004407181917274154) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 9002866873271107174420) (lf 132506789388489) (lf 132506789388489)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 1044936279962468488) (lf 116553870213150) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1098994318964588586) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145129) (lf 8781713109969049321492) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793297612932) (lf 6442926115) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780147877691534) (lf 1080956277062631464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 765686706665242632) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762097385646) (lf 1044942872669356068) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114358941237384) (lf 1143993478645497872) (lf 114358941237384) (lf 114358941237384)) (node (lf 101717107859607) (lf 1080973869248479290) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777863) (lf 1044926379994693644) (lf 1777863) (lf 1777863)) (node (lf 1108019664322756792) (lf 8781505956480817807402) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6509813777) (lf 927825091357048856) (lf 6509813777) (lf 6509813777)) (node (lf 69823216607263) (lf 131949717749856) (lf 69823216607263) (lf 69823216607263)) (node (lf 843877) (lf 1062927584633061390) (lf 843877) (lf 843877)) (node (lf 3309867) (lf 8781532982476628590642) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 112158508154910) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1098994319501459506) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 828755793682972708) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483274) (lf 131954482479200) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91880723694654925561987088) (lf 918828888426643500) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843385361) (lf 6936804508817045258248) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194349) (lf 801731996492890150) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295441557) (lf 9371864802941729341456) (lf 14295441557) (lf 14295441557)) (node (lf 3825655833) (lf 1080973869248479296) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 103358119936012) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 855785088431358000) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30239321546759) (lf 1080947480969609240) (lf 30239321546759) (lf 30239321546759)) (node (lf 11806208975238779568176) (lf 14965669900) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1089999768121016514) (lf 7231979438893234110478) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473723) (lf 8560145035292481929272) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 774711499179786280) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 1099005867393450088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152652) (lf 129749620228132) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113811198713999) (lf 900799095143383056) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094058533) (lf 1144009971319963694) (lf 4094058533) (lf 4094058533)) (node (lf 1080978823360118928) (lf 78067741605900) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16846315699) (lf 8560118003799113007142) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 918817891967811608) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 116556554731584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 882806686598234124) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1044939574134423600) (lf 3293443) (lf 3293443))) (node (node (lf 819750800968704134) (lf 954857684640038942) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377247941) (lf 14965669924) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 6789149498030877360148) (lf 16443547845) (lf 16443547845)) (node (lf 3424585) (lf 7674701321951836094524) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110510650499207) (lf 113262784528414) (lf 110510650499207) (lf 110510650499207)) (node (lf 61027123601455) (lf 900812289283194920) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 7010402333927667777544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090831) (lf 1071957873766367268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898505) (lf 6715398548333900709904) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363464596172407341076) (lf 900819987475267638) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134705007206549) (lf 3221520396) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 936842186350526506) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959676955) (lf 783709901938868248) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 927853679867445324) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 1071964470836232204) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 1071986461069115440) (lf 3359007) (lf 3359007))) (node (node (lf 31339370061861) (lf 100062001020958) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 950352991003951142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 9002812830075578630164) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 8781713133058793504830) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 139646432968734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 122608297689136) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 801731996492808228) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 113262784528448) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 94564442914860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 801715503818473480) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1062963868517138468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 954842291477413904) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322675) (lf 1144026463994478650) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 93461709930508) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 8781695107665167712298) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092313) (lf 83571205734424) (lf 6510092313) (lf 6510092313)) (node (lf 17047216310) (lf 1004393985495842824) (lf 17047216310) (lf 17047216310)) (node (lf 843811) (lf 828740400520232974) (lf 843811) (lf 843811)) (node (lf 3244337) (lf 8707908135768241799218) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 1080977167783411742) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 1044957721445335096) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 936842186350477348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 139651063988320) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959873587) (lf 819750793585803310) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 9002839845076273135624) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194321) (lf 882796790993518630) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 1080943082923098128) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 954875276826345536) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 127550328537100) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 1062950674377408560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 783718697226534942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 950352989393338382) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 747678904554389524) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 107212048171024) (lf 13355786375) (lf 13355786375)) (node (lf 15839109290) (lf 7600842277067709333544) (lf 15839109290) (lf 15839109290)) (node (lf 130306155323589) (lf 74770012012552) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 846774590507466788) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927820697673220230) (lf 79171279896592) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852154917) (lf 1144009971320225838) (lf 7852154917) (lf 7852154917)) (node (lf 942163) (lf 828740400519954444) (lf 942163) (lf 942163)) (node (lf 7852564565) (lf 8560145025396877279270) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094446217) (lf 1080947480969068568) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124077) (lf 139646433230912) (lf 4094124077) (lf 4094124077)) (node (lf 2056415) (lf 855787287454646284) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 936856480001851440) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981531652230) (lf 95661404307486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412634141899923931268) (lf 122607894986788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 801722100888240148) (lf 7986864231) (lf 7986864231)) (node (lf 3457357) (lf 8560172059089269456956) (lf 3457357) (lf 3457357)))) (node (node (node (lf 84122371432581) (lf 13087244318) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810447) (lf 92365419708456) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 747672307484622856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 936852081955274788) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175837705) (lf 8855220860888101011472) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 100063880413238) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 104457765683212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023669) (lf 6789203553321033809962) (lf 2023669) (lf 2023669))) (node (node (lf 14832607381) (lf 783709906368053272) (lf 14832607381) (lf 14832607381)) (node (lf 35738356146207) (lf 954875277631717452) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 1098992666072973324) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 7674674294856513683506) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999397) (lf 4295442462) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1044951123167608870) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960348811304) (lf 8707691946493453205524) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359067) (lf 8781695128555888640080) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 95669055742090) (lf 109957605818398) (lf 95669055742090) (lf 95669055742090)) (node (lf 128107132035209) (lf 130856044576816) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 882796790993436708) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 13087014976) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622097) (lf 954857684640202796) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 882780298319101960) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 1099005860212703268) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1143993478645547024) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 116554675683386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 855777391849848844) (lf 1826967) (lf 1826967)) (node (lf 139654823035114) (lf 855781789896425520) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 352291) (lf 900803494800850968) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 950373879711924232) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 1062927584633159694) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 9003074055346641010738) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 1080980466318344222) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 950363987596787772) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1098971775351734308) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43433863667727) (lf 684626312492679184) (lf 43433863667727) (lf 43433863667727)) (node (lf 16241836211) (lf 95663954542638) (lf 16241836211) (lf 16241836211)) (node (lf 114912858284177) (lf 8560136001704948105224) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175145169) (lf 1071947978161651750) (lf 16175145169) (lf 16175145169))) (node (node (lf 3691175943) (lf 1143993478646038544) (lf 3691175943) (lf 3691175943)) (node (lf 12416524441) (lf 1144026463994478656) (lf 12416524441) (lf 12416524441)) (node (lf 761931) (lf 828760191729549324) (lf 761931) (lf 761931)) (node (lf 17114783983) (lf 882808885621522480) (lf 17114783983) (lf 17114783983))) (node (node (lf 127005338443943) (lf 927833887449874462) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128261) (lf 950352989795991572) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 828743699055018004) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 9002947957855609290808) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 1080971123154092056) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 819747495453573160) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697860) (lf 855758700151930888) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856700463) (lf 1044932977064558628) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837190347636870) (lf 6420223621556246741008) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7852236857) (lf 1144014369366425654) (lf 7852236857) (lf 7852236857)) (node (lf 1728659) (lf 1062927584632881164) (lf 1728659) (lf 1728659)) (node (lf 7986896951) (lf 8560226090190170095654) (lf 7986896951) (lf 7986896951))) (node (node (lf 972861642219094152) (lf 756688304577249304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 918844281589432392) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1062952873400696844) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 1098986069003108400) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 1080959575597105182) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 116012436029476) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1044916484390125588) (lf 16577798375) (lf 16577798375)) (node (lf 3490127) (lf 8781695117560772362300) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110511187370117) (lf 107213927219244) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 7822320299542938452008) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 882780298319003656) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 1098981670956531748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44533509398541) (lf 7600878292670588829712) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 113254932676666) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 129749620129804) (lf 729111) (lf 729111)) (node (lf 2007257) (lf 9002812842170206535722) (lf 2007257) (lf 2007257))) (node (node (lf 14765490330) (lf 819738701508034584) (lf 14765490330) (lf 14765490330)) (node (lf 34638576148511) (lf 8855392031758801862734) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 9002677718788222386190) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 7010609522600271380530) (lf 3326245) (lf 3326245))) (node (node (lf 57727649128457) (lf 116553870163998) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 950357389318963242) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 7674692292762348781588) (lf 15638257865) (lf 15638257865)) (node (lf 3318163) (lf 9003083092232709718120) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 128654538793098) (lf 927853678659469342) (lf 128654538793098) (lf 128654538793098)) (node (lf 8560262138234951729288) (lf 1004407182454145074) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1071947978161569828) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 109964249792584) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416572945) (lf 7527172396562072010796) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 1071931485487235080) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 765703199339659302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 9371846788543219826704) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 918844280247222336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 1062942977795899404) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020088513050138345532) (lf 1062947375842476080) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6778331173) (lf 927825092565123096) (lf 6778331173) (lf 6778331173)) (node (lf 35738222010417) (lf 14160265228) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 8560117990604973473806) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 8560136028093227171896) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 8322285598) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162573) (lf 1099000917376532542) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 104457765781540) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96216999387275) (lf 783705503086919696) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094107699) (lf 954858784151830574) (lf 4094107699) (lf 4094107699)) (node (lf 132505178579089) (lf 8560226073697495678984) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577896691) (lf 8560090982201348735014) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 819738698689265688) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 113258019799104) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 1062947375842476044) (lf 1007643) (lf 1007643)) (node (lf 2089201) (lf 1071960072789655600) (lf 2089201) (lf 2089201))) (node (node (lf 100617059360903) (lf 92367298560030) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 116009885581348) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 936830091722522644) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 8781713129760258621496) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134925950981) (lf 13086703646) (lf 40134925950981) (lf 40134925950981)) (node (lf 34637904994343) (lf 92363272175656) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 639585916293333000) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 855785088431357988) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 26939175854093) (lf 8855193839290336739344) (lf 26939175854093) (lf 26939175854093)) (node (lf 4093943829) (lf 100062001102902) (lf 4093943829) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 1062930883167813644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089207) (lf 801734195516145706) (lf 2089207) (lf 2089207))) (node (node (lf 972878684850651272) (lf 8855193843688383250456) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 954873078608461896) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1062953972912341004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 1098992666072973360) (lf 3244303) (lf 3244303))) (node (node (lf 57727649128487) (lf 900819985864507422) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 130856044576804) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 9002947961154144174142) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261243017) (lf 107214598307894) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971407) (lf 7822347321140702724136) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125265038) (lf 747672308155727880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1062953972912341028) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5436219409) (lf 79169132642320) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669491) (lf 8322023482) (lf 135802102669491) (lf 135802102669491)) (node (lf 581655) (lf 801731996492808204) (lf 581655) (lf 581655)) (node (lf 1908953) (lf 9002839863767970807850) (lf 1908953) (lf 1908953))) (node (node (lf 2080579601) (lf 83569326637080) (lf 2080579601) (lf 2080579601)) (node (lf 69823216705567) (lf 1080977168588996686) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 846754799298052110) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 8707718984583891894322) (lf 3326247) (lf 3326247))) (node (node (lf 128104447402121) (lf 139646432919582) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 950367284923760682) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 7674728321559367811092) (lf 132506789388457) (lf 132506789388457)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 127555698237576) (lf 6442975262) (lf 127555698237576) (lf 127555698237576)) (node (lf 128107132035269) (lf 122607894986800) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 9003074038853966594068) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399558) (lf 13087014970) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071961176664260774) (lf 92367299018792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 7010528434717234380808) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372022478413690945710) (lf 1071964470836232228) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13959831694) (lf 900799095143661584) (lf 13959831694) (lf 13959831694)) (node (lf 135802102669479) (lf 109959484866618) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 1062940778772611084) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 9002866885365735079978) (lf 2056315) (lf 2056315))) (node (node (lf 6510092319) (lf 954846689523925016) (lf 6510092319) (lf 6510092319)) (node (lf 96114251527134608856891438) (lf 139646433460320) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876645) (lf 1071934784022020110) (lf 876645) (lf 876645)) (node (lf 3326251) (lf 8560226096787239862322) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 1144026463994478622) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291179273090748661770) (lf 1099000916571226162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 846770192460890148) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797121270128132100) (lf 8322285603) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91882494582086001678942224) (lf 927836087681400876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 7010591485112017682440) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107217) (lf 828753594659766310) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235077) (lf 927820694518611984) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 109959484866624) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 104457765781516) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 882806686598234160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 56628540153895) (lf 83571205996568) (lf 56628540153895) (lf 56628540153895)) (node (lf 565315) (lf 116011093688332) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 7674701296663068655630) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 8707718987882426777656) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 774711501327269928) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114897932) (lf 639585914816921608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 130849266073636) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113811198697611) (lf 918813493921300496) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094058517) (lf 954858784957300782) (lf 4094058517) (lf 4094058517)) (node (lf 1080978823360086160) (lf 765690004797243404) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056519836713138) (lf 9002839861568947552294) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 927825091356770328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 1144030862041055296) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 936849882931986444) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1062953972912341040) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531660455) (lf 94564442800158) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 116010422517796) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8560036929110215540756) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 8560145037491505184828) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92919001325703) (lf 116561319460894) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841409253391) (lf 918826688061112360) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 7674485120582419595272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090799) (lf 1098979471933243428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473615) (lf 783705503892357136) (lf 3288473615) (lf 3288473615)) (node (lf 11363716799950966112292) (lf 918834385984782390) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134704470204565) (lf 97859890610188) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1044928579018031146) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 783709902341521432) (lf 1269907) (lf 1269907)) (node (lf 35738356211759) (lf 8855365009061525962828) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 1098986069003108364) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1099009158747635760) (lf 3408159) (lf 3408159))) (node (node (lf 26940786647049) (lf 1080963973643681822) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 91265035534374) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 6936804515414115024916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359063) (lf 9003074061943710777406) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 96218878664843) (lf 918844280247222302) (lf 96218878664843) (lf 96218878664843)) (node (lf 128106595131529) (lf 127557509644336) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 828753594659684388) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 116561319460928) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622121) (lf 900814488306450476) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 828737101985349640) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 1071971067906097188) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 79171280175120) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 113256140750906) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 801734195516096524) (lf 1728663) (lf 1728663)) (node (lf 8255266875) (lf 9003056036550084984874) (lf 8255266875) (lf 8255266875))) (node (node (lf 6510092305) (lf 1143997876692058136) (lf 6510092305) (lf 6510092305)) (node (lf 17047216302) (lf 950352988990685192) (lf 17047216302) (lf 17047216302)) (node (lf 106994141370981130044981282) (lf 846754799298150414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326257) (lf 8781695112063214223410) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898317) (lf 113258019799070) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772278987) (lf 1071979319209607224) (lf 15772278987) (lf 15772278987)) (node (lf 68726792429645) (lf 1044928579017981988) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43432789811215) (lf 684626310210977808) (lf 43432789811215) (lf 43432789811215)) (node (lf 7717969971) (lf 819750793988456494) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595533) (lf 7010609499510527197192) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 936839987327270950) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080579607) (lf 79173159485456) (lf 2080579607) (lf 2080579607)) (node (lf 101717107875993) (lf 112156629106752) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777865) (lf 129749620228108) (lf 1777865) (lf 1777865)) (node (lf 17114816759) (lf 1071957873766367280) (lf 17114816759) (lf 17114816759))) (node (node (lf 88859811120682653817520134) (lf 819747494782369822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 765693303332306964) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 8781532985775163473976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 107212584501272) (lf 10134610055) (lf 10134610055)) (node (lf 129754989961386) (lf 783718700582027304) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306960662733) (lf 801715503818178568) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 855781789896425508) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 1080943082922557456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852154901) (lf 100059853570102) (lf 7852154901) (lf 7852154901)) (node (lf 1745107) (lf 846754799297871884) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 9002866883166711824422) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 83571205455896) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107771) (lf 131949717749824) (lf 8389107771) (lf 8389107771)) (node (lf 1826971) (lf 882808885621522444) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 1044942872669356080) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 95661806960670) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 116011093688356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 828743699055116308) (lf 7449927751) (lf 7449927751)) (node (lf 3490125) (lf 8560226102284798001212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 92918464454789) (lf 139651063988254) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637770711055) (lf 1080956277062369320) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 74770012209160) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735727) (lf 1044938474622779428) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361882121) (lf 9371729694952907980816) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 1144014369366736950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 107756703219724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023657) (lf 7231925411090868355114) (lf 2023657) (lf 2023657))) (node (node (lf 12617728148) (lf 9371729699350954491928) (lf 12617728148) (lf 12617728148)) (node (lf 69823350956079) (lf 1080976068271931468) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 1071984262045827084) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 8560118010396182773810) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 109955995090974) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1044957720237375526) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960214593576) (lf 8781478922788425629716) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391835) (lf 9003056057440805912656) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 128654538801323) (lf 1080973869248479262) (lf 128654538801323) (lf 128654538801323)) (node (lf 8560262142083443769540) (lf 130856849883184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 936839987327189028) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 131954482479168) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446959) (lf 94564442964012) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 936823494652854280) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1071986461069115428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704425491) (lf 7527172381168909221904) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 131948912312378) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 882798990016725004) (lf 2023623) (lf 2023623)) (node (lf 14020088513050675347548) (lf 882803388063301680) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 8855337958876459368472) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 1004417075240370184) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 1098956382188994574) (lf 1876163) (lf 1876163)) (node (lf 3506485) (lf 7010609525898806263864) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 116556554731550) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 1004407183125233724) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 97859890708516) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81605370723237347941498886) (lf 684626314640162832) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 133053122240658) (lf 1144009971319914542) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595473) (lf 7231979435594699227144) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 1098969576328527910) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893331) (lf 756688302966554648) (lf 10268893331) (lf 10268893331)) (node (lf 101717040758936) (lf 954876376337989696) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007709) (lf 882803388063301644) (lf 1007709) (lf 1007709)) (node (lf 17114783935) (lf 936852081955274800) (lf 17114783935) (lf 17114783935))) (node (node (lf 100616656707719) (lf 954855485616750622) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 1004407180440879124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 846758097832935444) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 107213926793246) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994347) (lf 7600878305864728363048) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062970472298815690) (lf 882780298318807048) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438324303) (lf 1062947375842476068) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 756683906128085008) (lf 1187857) (lf 1187857)) (node (lf 3825508373) (lf 900819985864589366) (lf 3825508373) (lf 3825508373)) (node (lf 1744981) (lf 81366276538380) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 8781587019075087368230) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850667668) (lf 7379454317788934766616) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723839311917) (lf 8855355999663247949896) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 1071960072789655564) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 1044949469739221040) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241189) (lf 1144009971319816222) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181895) (lf 122609505796132) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 1062930883168043028) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 7674728344649111994430) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92919001391241) (lf 107214061174830) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384971431) (lf 900812290893873192) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297862) (lf 936823494652755976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 882809985133166628) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 819734303461523472) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 116553870213178) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 130849265975308) (lf 680007) (lf 680007)) (node (lf 2007225) (lf 7231952432688632627242) (lf 2007225) (lf 2007225))) (node (node (lf 14765490324) (lf 819738703387082776) (lf 14765490324) (lf 14765490324)) (node (lf 69823216705591) (lf 1080977167783559246) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 747675606019506190) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 7674692309255023198258) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999369) (lf 6442926110) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527523827993837576) (lf 950360687853895722) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257833) (lf 9002857866071852417044) (lf 15638257833) (lf 15638257833)) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 954875276826345502) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 950373882530496562) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1098969576328445988) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 112163273048140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446953) (lf 7600959372857044434988) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418129) (lf 1098953083654111240) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 6567806593440074252326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108257235091) (lf 7600977371862391160848) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 927851479636181056) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1098971775351734284) (lf 6510288981) (lf 6510288981)) (node (lf 114852565098911132447113276) (lf 1071954575231434800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 8855364980474223640600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575929) (lf 14965571596) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 9002839848374808018958) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 9002857885863061717048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 139646433230878) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1098994321514725456) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 107756703318052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431691) (lf 819734300642754576) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825623077) (lf 95663954591790) (lf 3825623077) (lf 3825623077)) (node (lf 132505178546321) (lf 8781587002582412951560) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846332147) (lf 8781451911086266007590) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 83566776270872) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 1144027563506122816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608356753915930) (lf 1071954575231434764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2081008) (lf 1098981670956531760) (lf 2081008) (lf 2081008))) (node (node (lf 127005875364007) (lf 1144006672784883742) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 122606955348004) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1062930883167944724) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 9003074058645175894072) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 13086752798) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189316623) (lf 927833887450021928) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 6272532570977943535624) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 936849882931986468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898509) (lf 756683910557270032) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852236837) (lf 1080963973643763766) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632852) (lf 1098959680723648524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 828755793683021866) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 774702703086764056) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1080973869248675912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 1071961172301299724) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 1062977062656868400) (lf 3293455) (lf 3293455))) (node (node (lf 31338833174537) (lf 918834384642424862) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 130856849883172) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 7010564470111323176980) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 8707908142365311565886) (lf 3424597) (lf 3424597)))) (node (node (node (lf 6198790635083801870468) (lf 4295442467) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105872015) (lf 927833890537193512) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092016033906830) (lf 6789149491433807593480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017710) (lf 1071961172301299748) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114908697059465) (lf 79171280125968) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091751) (lf 139646432968762) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 846767993437601804) (lf 974871) (lf 974871)) (node (lf 1908921) (lf 7674692304856976687146) (lf 1908921) (lf 1908921))) (node (node (lf 4362330137) (lf 83571205685272) (lf 4362330137) (lf 4362330137)) (node (lf 34638307647519) (lf 1080980466318442580) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321745) (lf 855761998687010830) (lf 6510321745) (lf 6510321745)) (node (lf 3162411) (lf 8781505960878864318514) (lf 3162411) (lf 3162411))) (node (node (lf 101166412513416) (lf 109955995140126) (lf 101166412513416) (lf 101166412513416)) (node (lf 110514274869385) (lf 950373881993625642) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 9002947938064399990804) (lf 15638241481) (lf 15638241481)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3342691) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 131948912050206) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 116011093688368) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 765703198936973348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 109964249595968) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071952929991475342) (lf 819749696624312364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523155985) (lf 7674611221371986198536) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 1098986069003108388) (lf 1974385) (lf 1974385))) (node (node (lf 13959831688) (lf 918813493921579024) (lf 13959831688) (lf 13959831688)) (node (lf 105015642841255) (lf 927853678659469370) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1071947978161569804) (lf 1777815) (lf 1777815)) (node (lf 8523849851) (lf 8560172049193664806954) (lf 8523849851) (lf 8523849851))) (node (node (lf 4362280977) (lf 83569326686232) (lf 4362280977) (lf 4362280977)) (node (lf 140200551833775) (lf 116007603830792) (lf 140200551833775) (lf 140200551833775)) (node (lf 876647) (lf 6936723447322287325198) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 8781587025672157134898) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 954876376337989662) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893214411) (lf 1004407182856798264) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930661) (lf 855777391849848868) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797121270329483268) (lf 8322285635) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91882494649641645356941328) (lf 954857685445673004) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 101553901283135817486237712) (lf 7674674271766769500168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194345) (lf 846767993437683750) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295408773) (lf 8855364976076177129488) (lf 14295408773) (lf 14295408773)) (node (lf 4362543145) (lf 1144024264971190336) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 107756703318028) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 936849882931986480) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88858040197222780681601030) (lf 1143997876692320280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 122608163454988) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9002947934765865107470) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 8781505964177399201848) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 107212047630352) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 6715398561528040243240) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323595) (lf 74769206706184) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 134148203610148) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113811198697607) (lf 927820693310259216) (lf 113811198697607) (lf 113811198697607)) (node (lf 7852236851) (lf 1080959575597514798) (lf 7852236851) (lf 7852236851)) (node (lf 1080978823225868432) (lf 78068546912268) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007157) (lf 8560136018197622521894) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 954846689523646488) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575931) (lf 131948912312384) (lf 4362575931) (lf 4362575931)) (node (lf 1810587) (lf 1044936275599491084) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 1071961172301299760) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583082487942) (lf 94566321848350) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670172896167502018) (lf 122607492284452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 6789167512429386874900) (lf 7449944167) (lf 7449944167)) (node (lf 3195211) (lf 9002866895261339729980) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110511187370119) (lf 13087014942) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 927833887450071080) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 666607514862911496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 855787287454646308) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398543) (lf 783705504295010320) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363716799950966112276) (lf 954863183003811894) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406084) (lf 101158828146700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 1062942977795948586) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 7822203197156533583896) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 927853681746493516) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 1044949469739221004) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 6936804531906789441586) (lf 3473695) (lf 3473695))) (node (node (lf 57727649128485) (lf 100063880069150) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 122606686961702) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040680) (lf 7010591491709087449108) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424599) (lf 9002947964452679057476) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 927851479636181022) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668971721) (lf 127558314950704) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 846767993437601828) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 6442975267) (lf 2885804043) (lf 2885804043)) (node (lf 26941189333009) (lf 918828887084367916) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412305) (lf 846751500763267080) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 1098992666072973348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1080943082922835984) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 1080977167783411770) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827015) (lf 828755793682972684) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 828760191729549360) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 7527172385566955733016) (lf 303139) (lf 303139)) (node (lf 139650796011694) (lf 122604673695752) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892581) (lf 855761998687109134) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 9003056040948131495986) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 1144027563506122782) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893197963) (lf 1098994319904112696) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 1062942977795899428) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 6715299469142098378768) (lf 43433863553039) (lf 43433863553039)) (node (lf 133602945163411) (lf 7600878309163263246382) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858316945) (lf 7231970428395444469768) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 1044926379994775590) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691192343) (lf 1143993478645809168) (lf 3691192343) (lf 3691192343)) (node (lf 12416639145) (lf 1080976068271767616) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 130849266073612) (lf 14564270233) (lf 14564270233)) (node (lf 17114816751) (lf 1098979471933243440) (lf 17114816751) (lf 17114816751))) (node (node (lf 100617059377319) (lf 92362869375006) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 116008409137172) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 81367081975828) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 8560226100085774745656) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 107212584779800) (lf 11208351879) (lf 11208351879)) (node (lf 15839232173) (lf 8855220874082240544808) (lf 15839232173) (lf 15839232173)) (node (lf 130306960629957) (lf 828737101985054728) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 882803388063301668) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837190414786698) (lf 79173158944784) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094107685) (lf 100062001053750) (lf 4094107685) (lf 4094107685)) (node (lf 1728707) (lf 855761998686830604) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 8560172046994641551398) (lf 16443547861) (lf 16443547861))) (node (node (lf 119309428007061) (lf 1143997876691779608) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723570860077) (lf 139646433460288) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 936852081955274764) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 1062957271447273520) (lf 3178765) (lf 3178765))) (node (node (lf 26940786663461) (lf 954858784151683102) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 122608163455012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 855765297221992468) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 8781587031169715273788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110510650499205) (lf 107213658783784) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 92367298756648) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 828737101985251336) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 1062952873400696868) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3288473613) (lf 819734300911386640) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 109955995140154) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729159) (lf 114354578292748) (lf 729159) (lf 729159)) (node (lf 2023609) (lf 7674647268860702900266) (lf 2023609) (lf 2023609))) (node (node (lf 14765211796) (lf 819738698957897752) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 112158508318796) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 1099005860212703244) (lf 1810637) (lf 1810637)) (node (lf 3227941) (lf 8707691962986127622194) (lf 3227941) (lf 3227941))) (node (node (lf 31339370061833) (lf 112155286781982) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 93464058789930) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 9002839851673342902292) (lf 16175145191) (lf 16175145191)) (node (lf 3473755) (lf 8781713142954398154832) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438154) (lf 109959484866590) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7969930299079227113608) (lf 950360688390766642) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 1044926379994693668) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 13087244352) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688721) (lf 1080958476085624876) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535388905489) (lf 1044909887320358920) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695729) (lf 1099008059235991588) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704458261) (lf 900799096754339856) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 8322285626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 936842186350477324) (lf 1630359) (lf 1630359)) (node (lf 14020088513050675347516) (lf 936846584397054000) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3020234789) (lf 7600977376260437671960) (lf 3020234789) (lf 3020234789)) (node (lf 4362592313) (lf 1044951121154342920) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 9002812826777043746830) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 7231970454783723536440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 1144030862041055262) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 950367286265937982) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 101158828245028) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723245044590043146) (lf 756683904920043536) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16241811602) (lf 900815587818078254) (lf 16241811602) (lf 16241811602)) (node (lf 132505178579145) (lf 7674701293364533772296) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852679219) (lf 6789203551122010554406) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 774702701744472088) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 113256140750912) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 936846584397053964) (lf 761883) (lf 761883)) (node (lf 17114718399) (lf 1044938474622779440) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005875314855) (lf 92365419511838) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 1004417076045676564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 855765297221894164) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 8781695115361749106744) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 107214061027358) (lf 1122313) (lf 1122313)) (node (lf 26941189349391) (lf 819747497601056808) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464516) (lf 936823494652559368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291535) (lf 1098976173398310948) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9346855575561) (lf 756683906530738192) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204069) (lf 918834384642506806) (lf 7852204069) (lf 7852204069)) (node (lf 64327135043605) (lf 828743699054886924) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 9003056034351061729318) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822186296669536392) (lf 7600815246673852039192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107757) (lf 927851480844189768) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 936853181466918924) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 1062963868517138480) (lf 3162383) (lf 3162383))) (node (node (lf 31339370061863) (lf 100059450884126) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 127557509644324) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1071938082557001748) (lf 15638257831) (lf 15638257831)) (node (lf 3342673) (lf 8781532989073698357310) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110511187435657) (lf 107214061436974) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904783) (lf 900812292772921384) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 1044909887320260616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452463) (lf 936853181466918948) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 819734305340571664) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 6442975290) (lf 101717107957927) (lf 101717107957927)) (node (lf 974931) (lf 134148203511820) (lf 974931) (lf 974931)) (node (lf 16443580601) (lf 7674674290458467172394) (lf 16443580601) (lf 16443580601))) (node (node (lf 4228112399) (lf 83567179153432) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 113258019946574) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 78068547092494) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 9002857882564526833714) (lf 3227943) (lf 3227943))) (node (node (lf 101716168335497) (lf 131948912001054) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 950363986388828202) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145189) (lf 7674701299961603538964) (lf 16175145189) (lf 16175145189)) (lf 3408225)))) (node (node (node (node (lf 873778601320824964) (lf 3482023) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26941055131685) (lf 112156629106718) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 1044951123972915250) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 93461709930532) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797105876965343236) (lf 113262784675918) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695639569) (lf 900814489917128748) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192777) (lf 7674647250169005228040) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 8560054953404329705510) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295408787) (lf 918813495263854608) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 954873077803057216) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 97859890708492) (lf 5973385289) (lf 5973385289)) (node (lf 14020088509751603462204) (lf 1098976173398310960) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368103) (lf 954846690329395224) (lf 1368103) (lf 1368103)) (node (lf 4362575921) (lf 116009885581324) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 7674692289463813898254) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 7231979461982978293816) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 33538124849165) (lf 131949717749790) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 1099000918584492112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 114354578391076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387271) (lf 79168729759760) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825623061) (lf 1080959575597252654) (lf 3825623061) (lf 3825623061)) (node (lf 1080978823360118984) (lf 9002947931467330224136) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443662515) (lf 7010591501604692099110) (lf 16443662515) (lf 16443662515))) (node (node (lf 819738705199775878) (lf 83567178924056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558541550665770) (lf 116554675683392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827037) (lf 1098976173398310924) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 882809985133166640) (lf 3227907) (lf 3227907))) (node (node (lf 127005338427527) (lf 94561892663326) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377215173) (lf 5570428964) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 1071938082556903444) (lf 16443613413) (lf 16443613413)) (node (lf 3375433) (lf 9003083065844430651448) (lf 3375433) (lf 3375433)))) (node (node (node (lf 84122371432583) (lf 109964249595934) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060967) (lf 92365419659304) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 639585917098639368) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567638062) (lf 1044936275599491108) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1140973577) (lf 774698305040252944) (lf 1140973577) (lf 1140973577)) (node (lf 7852236821) (lf 100063880151094) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726246480931749908) (lf 91262015537164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023607) (lf 846770192460939306) (lf 2023607) (lf 2023607))) (node (node (lf 2080595987) (lf 774702705234247704) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244527) (lf 109959485063240) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 1098982770468175884) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 1071984262045827120) (lf 3326223) (lf 3326223))) (node (node (lf 57728185999399) (lf 927841584031383582) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 134154579509284) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 7674647256766074994708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 8781695118660283990078) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7379382255801213173892) (lf 4496818234) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384938639) (lf 954855486422417448) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 1098982770468175908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731948680) (lf 1080943082922786832) (lf 9731948680) (lf 9731948680)) (node (lf 105015777091735) (lf 927851479636181050) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038938879508502) (lf 855775192826560524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1777849) (lf 8707709972986590625834) (lf 1777849) (lf 1777849))) (node (node (lf 6509813785) (lf 900803493190172696) (lf 6509813785) (lf 6509813785)) (node (lf 69823216672815) (lf 116556554829908) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288977) (lf 882783596853886990) (lf 6510288977) (lf 6510288977)) (node (lf 3195179) (lf 9002866889763781591090) (lf 3195179) (lf 3195179))) (node (node (lf 127555698237606) (lf 112155286831134) (lf 127555698237606) (lf 127555698237606)) (node (lf 128107132035271) (lf 1044951123436044330) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 8707908119275567382548) (lf 15638241449) (lf 15638241449)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p26109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a5487a895ca20b044c880510386b205ca880c56f02dd43f687f8a91083a106c25c83af21fa2a3a87fc3d70966107287ec62921f7108c21f50f98066020c87bc015025143d60bf89c0a1e714640aa50f18af20f5c28d50ef85b20b8472c44038806146a3e6c7ff0f991f063f0883688830f4c22083f30f821f223edc13902ad0fc63ed83f0a1db12f403b81530a2e1072872c48921c943ae84683a28f87209c3e150e989022a8a41dc83d0aea20ec39250e78e1615d41ba86d50e491efe3e787be89b7132426d50e587a60fda3a1c0090fe61d0a871c5b90b45421628b81528fc31ffc3f047cf907a1f3a179c4f309e20bca273c4cd09cd401e2669084903b207c40e4ecd85963c4a75cceb91d9a0b2c70841f59d5e07d480350e1905e1eba86fc5170a2a0c5286ec4270ab50c4e200851a86230c4428c8312a1b7048c09c852b02a9436603b9012a1af40540b750d580d6017c00f50d382c64342816c4cd20594346178879986821e643cfc8310f3d433e26483b109b143363838a448f2f20f43cb50a9a15205423f2c83d0fca13fa865c6e10dca168a815c4cd20551ece3da87b2a193210c3e8c81f0fa1431e291849f0b014316019805f202a05ca861c4b508f54306178879b904e1e6a521c6dd0db2168a4d4c9a914854236846883aa17f1c4438785a2a17b134438786c489d713342b584eaa177133427544e78772139a85cc56f095e109c22850b78b72191285ac4cd09cd1ff63ff87fc810f0f6c28d4085810a002c04346738ce619dc2d150b38e120d2438c50b185563dca857c53102a942b619182f0a1570d3438c50a980be429e0359014a11f14c484750a586a64222851c7f5214320f441d509f8aea1b541b48724948b15d436a83810e4926a64d481851489427636a83692125426e090811b003d20be418882e8fbb1f7438c88271065426615582e68fb71f6c3e0c8310f81425e1558340a12b209c3ee50938aea1c1c8448725212320bc418883e8ec31f6c4188760a01f403c417508f827205523b4c7ff0ed1423641e87aca11704e43738314a1131c1c38c419d80620672843c5270ada13a2842c56b077213a23bac05d0eea20a43a450838c3a19f2840c5a70bcd41862ee9060a0ff41fc18290478a361774823507f838a417e36e905ea0fb1674644507b8b2e41e602481c6a0ef41cc65381a7193e31d416586f5197d41d610e8644a0e7069c64f82bd18e9413e827876ca0e302542ad500582724012824c5310db61c0a0d3c1a7194e31d416a82d7209141be026851aa0db04341585069811e099410550638a5a1814381504780aa071a80fc129197b15b40b94c87a06a1daa63fc6bf05691eee3f987ba98d3035404e4c658b72190a62bd04b0ed52e560ea8c7e9727174c2d1480787b6007a3bec08d0149069e64a8c75034e073c63f81cd05ee079c65d85d70392014c02a801517262e5483182b48573005415c41a7834e0bdc63441a7992a31fc0d3825104ba407c12f9046834f325463a818f034e20a43b59069100e1df40ce480798ea16d465f8c750b56201a3bec02918ad069e63f8c95034e31a20d4c08b01b602720d3c77d0eea31d40c782eb0352069c2c385cf000a010465e8c6520d2082c643906b8c3a09ec822506998ea08d462b4c69856231d40868c6905661afc1708cbea0cf1a1c32141a998ea063c17582f718fe073c0d450658a4e146a831c6c10e02146a830c0550391417e2ee851a8c3700dc30d480d904a203282ec6110c891e06828809c8ea320ac3a847638f021d043b1505b8eea20a43c382a2a0b3171c34885e6889f113c224855aa0af014428d43cf87520f3a82ac0550a35414e02781c6a0a31d44827c82b0f1141360e181c50026165c10d504b90521dd2824cc69197232fa403c6f719751dde07780a08e831d043bb47458f0a16343a28806a08f32f4632861d208b024410d50438756014423985d907c54106321903f8c2618542ad503d82d6156a81dc32f05651dfe415877ea07340d43a750378c2e086281ac8290ef91166295815888a711642a18452a06710ac22a5031802a0f6c094852f083940be40a87558fe61d52816c527205715b427550298ea61ee641287b88edf20943b750278c42025c10c4cb9821a192e35f82b68c8f191c2c8864a8ec7064c02082650355034641e8762819f033c00980d09913059415b4c85807a17240d54c83a02a007c086816e84ab320c12a8c9104d2326a12ac25904aa32e2641cc831912098c642502582ce025c2ad50238122408630b821a8d0b176c30886848f8b207c3e2501f98fe32541298c86a03b076c0e78c76a01715e4805501b84ea4062204c40907f6146a80cc61d0cfd107e20f869b0d323ed220fcf290d2a3caa20cc41f0a06106230dc3a909ca170c1e746198c3618642ad50178a5e055a80ac16502ce007a809c52f02b140463fb85ed90621f6a2f5c5ed0b0617aa807c8310fed110621184408fa710bc23e472d8af6146c396855a8e8f1d1c3e9500d8af20f5c21384ab08ed402e1eb847aa0131b0c15b500798f632340ef8c968d07187410d46818d06165c34050058662400e298815882b71ba42d1415182b6141c0a85001812a08627ffc27f03953ff618f835d05560bc27fdc2ab068e0b9a7fcc10d05693fde0c7819c9feb3fd4014802318a93fd6676802118e5) (q (ReplayFast.packedGroup 6 0x7a0b6c16d0a8e05d28d5c7090e3146a62f491a78fda1dca8d2c70b1075468e2838517083546861ef80c108ed467e2d58c579fee315c0d5519d858e0bc28cdc7bd076925f625e810692eb25d4155897ca33311c426144678846119a8cbc2ab1efd465612790230491464e38486290e3546460b282b0a24f449c0bc417182ca05c28c7c7e9106d463638887388f2b13743ca82e6a31734c41148ee8a3131dbc3a951878c5e1c6a84cc7952131461625e84189dbf46148c491871dbe08fc6855189843e08d41198d10a30f089c1148d22a30b461471c8ce3045a387a8c2d18519c208e47125185844608846745183843e08d468e5181821604fa87bc00b21ed45fe0068019025145f60548178a2f700dc1e750a38e52428c2c0440f8aca13721ffc40f07fe146a8bcc5d50ba6146a8bbc55f09b945d628e85210a3e264a8b9c2ab11e945c60c9821f033920ee41d8580872315ec1c8516f821a04a28b6c3b109b545ae3e09088a2d31b047fc51678ade05ca3cac7e10f2942661a69098a1831b5486088408eff1dfc3c4516580f60cb409c9012a0370f04093901a907720ec3fa51638a5a180420a51618bae072a21fc51f087d457e048801ea24f449c234515d85a60b4426e466b8cd611d28adc6c90f7545660d781fea15718442d147bb8e1242aa2c6c58d0f760ed28abc27f0cfd455681483b48f7b1ef43b946718cea19c42d151538b820f2a8a8c6f502a1453e1f1851aa29b20b438a514b8e121f9a898c3410f4f1e9c41c495d8856115a25bc4b712ba048c2b69130a2930f5c23a5147827205628a2c13702a544ee13d9018a18701dc0a84a9988461f9a54ac6d90d892a4e2ab84549523170c1e648df87a63fea25bc4b7152a430c46f8a98951f157c28e849307622082546c0c1003d237e0898a8d1526157c28e895d227613742f687f70b0211fc25084890926237c5488a8f0242450e2b790b9084e45061e685c108a944ee3648a929fff013c7ff50c3896e2a3454a8a930abe147454c9141151e124c1d885810fee17b48615103866601d40a850c38d92136254bc6d522212a262ff85a29383109c23e44b7952a2a244ae84b700ee2702438c51902b120463e887fa896f2a4c2af851d153212dc40890c30bda1fdc43884bd1383237c0c189c090e32a3c4ae852f1526157c28e8601083a0f5c54884830b0120464e08811097a2a5a408c95d0a5e054c28b8601083912de4ae8871096e15bc8a086010242204480a910295132a2454950fd8db20aca54bc18311bd2a2654a8a9721fa237c252855f0a3a2a642c087f70bda20bc8619141151e18a489d87150e122a228a0c56f226144fe09b910ea27b0f5c261513b8d922a6287ec95d00ee43f423f8106a1fb2a5c54c895d00ee14bc2af851d0b021fdc3e485ed2186054c0a885170dfa43f2861c1132185443625c910ca27301240ff513789b244d63e08714a267208c102513186b205d2897c567022e430a896c1b70dd2177a895c5270d9e0efc85a5129808a01fa893c7d10ecd021e0268086a24b1c1c39144298852168a891c5a3085a198c23a5121806601fa88fc42b08a144761e984648fd7179c3f5880aa23716fc3224813827a204a88cc079020d445e80884d8a22b15bc86b47cb80f214b430290fe887f0ec426d843f0f961f7a889c46921921c9a410c4db0bda1fdc2c043f18aca0ec41f884da8e8f1d1c41051118e0e1c92642cc85083543be2e183caa1db109c23a504f8ca611a2153cff7209e0a9a863c56d02dd430e36484dca0d3186433f47438e861632818c5bd079540760d783189ff7108c2314c858a2a1c0a41ec037079520c6328837f0e5120ae223855a90531b7c381482787ae1052412c083104700cc01a84e8903f04f440cc04b0a350f0e1e190b4902704ec00f4811801640c2402c52f21d9200e18f8ffa85bf0b7c87747ff8af2430a0cec5b703391fce0c890688fe3076480e47b583c232120d5c1910355082e0c9820a876b0e941da43b7874a0eda232c57308c9137626484dc89b3132426c44df8992137a2c0c5710b011c962ba872482f315dc0bc47278aea1c9a391c5750e451cae2ba872a88d715cc23544698ae611a2231c57308c5119e2b984668f4f1ed43d347e98ffe1fa239fc7ff0e7d002641280088fd720ac3f54425905610923dbc82b0f6d1db6415876c8fdf20ac40947cb903e1f2a35cc8270d7113fe41384fe8f27209c3c947c790621f1a3e4c8310f911e4641887908fcf20f43f3479d907a1e723d5c7ab10311fb63d588108faf1eac3eb47bd8f561ef23aec7f30eb91d363f9874c8f5320a43d4475790521d5a35cc8230d711636402858c8fd7200c2c6453d8fde14f23f4c7f10a791f9e3f5853c8f8f1fb429e44ff8fce13fa39fc7e909fd10963e3842480131cfc00441ad8b9206440d6508f8ae2431a273c5270ad6139a394c5750e51421e198908ea03713348434c9f8bb6406a3e9c5790fa50f1e1d483c6879b0ea41e646c589a21b12276c4cd09d913a626684e888630eb421843c987520f221e5c3a9079511de2bc847687c70eac1f144798af211e223ac57908e911ee2bc847a88fb15e423e47398af61ce20d3c1a7193d42f637090bca21f007c84d813502a5443603b8106877b0ef4228510b806a1142884c52d0c021c0a883c4b9020d43d61ec851a92bb) (ReplayFast.packedGroup 6 0x20c2265c2d923f9109626586b8874f0e9c21252698af64a5a925c55f24d10cfe2e1833ea13f1c1c84f51f584a2492a897c04723e9447e2b7911e833b1484897418f831e067294dc6c10b3a166433f86c30e711fee847849f0ff620743505065899a419294cc04b07fa0f8a94bc4cf075614c436d851aa52b0d248c9529380ea181a948c3a9075a15bc25d84508fbb1b243ee84dc8e3f15a438f834502d94a3e29491b69bb715b46ed528d905e4222945c4b925014a2610d82489fd33fa47aa868d1fd54a1e25c8450a4fb36c46f782bd1b811fc663d927d0fe2385c0f28c80a50b468c80952839a2209048e352738dce49ca6edc52b1bb54a061d483ab00ee14bc20b466b896a0eb41d5866aa4ff12f403e527d98f6325c72081d31d5d458e1d483ab22c549ee29492798ada13a293bc52909d149d629884cf07561b7c939c1390a3549c60c18848a4df05fc42e4fa782fa219a7becfa71cfa0af47be526d91120ec4446526b817a10bc23b52698a3a160289ac567226a1372544c4b1104d0cfe27283cc867b0cfc29d833c8e2f17d454445358e2e14d438f51eb812218748f55267892e2c82334c1831165199633486650b4549961c681af062d498e0bf8982a4c3002c00680d2a4bf2d2492eca0902fe262a3dac17f12a506460c887b4a4a3012403e4b8f971e494292dd1a70bcd49660c2895f831624d249bc18b126d14460be818512bd1406288857b0a021cf43568702a4af0bf41c74bcf85fa2e9e2eb81c497472f3c5d18ba704662e725e7d257178608e45e75257846a08fc604525590de4352924c6030e7948961b7836313dd30163a687709733088c8f84b91841e0834929922503912e3e5c78b9903ca2f625c7c1e724912e265c88b89178607a45c74b8983de078c5c44b91980a2f2c0f28b90a4a7166c0df801ea4a32f0c5c781ed181d493e0248045050d48b650183b113f92fa62bd922d17d2488490ed21d14152fa6916857b13b22b845f3c37b15992ee65dc8c05178607445f34bb9a49e2ee40f18be8a49f075c0e78bcaa49b01240e4524ba432492c1c1837913d5492e2bd8a0b06ee2bf291dd23b139949260f98b88a48f2d240c18a08a48b176c0e2523f809e070a90cd219247d490e1c18afc97172e2c5f38b8f03a62f0a5c5cb8b039e07645c44b8b971607945dc52418c1618ca91fc57b247e2ad41b789caa47f15ec1b0836313a948f64e68abd247705fc4b252278bae489a91bcc2b246e48f460281d103d248ea91bcc2b039a2f0c5e581d703de2ee491b8b88a47b07340e781e303ca2fa491b8b90a47707346158be7246e2e3a91cc049038548de02492358bae071a52cca59246a2ee40f38beca46b076c0e78bd894b32f0c60781d517cd292e91a8a4a937b48dc4de837d14b148de1c1837f135948d62bc80af015626ca919c3e5097d48c62918b1ea45b48b4917c36f06d20d8c4eb522d8af648b4569836113d148b62bd835d06ce27ea915d189013948a62bd873ca44f071c912c0170b4529c61bd8a70a4470d8c4de522187020dd44f5521f8af62ac44e6837b1585482e01e920aa43b0dcc57e521b8bb6071a90cc57b06da0dac1af89faa42f15e490ac04501a5484e307820aa4231a442e385e8a41f13948bd520d808209bc9054a6186de2982905c5cf0355482634391dca40f18e42d152058b9206aa901d0a10e4d292e2bc89ab015a292a900c5db20a547fe07791f0a3f7013c0694c2ba3f630ac60281e7179547f616882d51ce547ee8fd8c0f03d62f0a8fdc1e303e22f627dcce651f72079c7974fe19cf20b5c7f042ef83e207ac72342ed85de13f417651f983ce07b464651f78a5a14c404151f5828a46028f9c02b076a40a404f51a98b8e46a28f8c08d0efd46a62d591a923dd455e30885db0d4a11c48ab51ef80523fda8f6c3cb006a08123bfc60f04b20a943bf820aa3d709ec10b51e9811a094c10551e78cb21c9a8f2c17f030a26128f0d1e11bd239741648f6a96b32d645aa848916c9478e16a82bf1c6947868f08ddf05aa39428f0c2bd057e36ea5a8c49916a1477e242848b16a52d46246849f16a12d66241849316b147763088642a3b7011c0a28e248ccf199c1ee8474a3b310342de8035079932162968c84a3af148c2448580a3ab148c8e9c5630b01474625a86b4a39f25fc273898088c7210c42287d10ffa118c2778580a39b14ac035812502a5472e09190c69e73348c71c82431e7147262ff87029dff00d42de840d0795376e09184e898f731ec0f381db03e631aa63dcddb03da075463d4ddb9bb631b26a8ceff1cda354411a8f369dff3bfc695823319e13bfe11f82391c81389601980829a233bfc7128d11045633a2712c2311c493bfe6a98e6f04523bfa8e3d1c7045a08fc71751c79a36089c67951c583aa076c71c495b92b605fc4dc51c383aa076c71d4cd9805a00c40148cd8a00339ac6a782351e6938961218e249bc740042ad4ddb83c238226d8cddb1bc6395c16c8db09bc70b5c16a8de29bb73dc46ed82e11c9147068e08ce5043e347a8e0c229044638d28dfcd0d1db608d47104fff8bb63ffa8dec5610b0146ee2b084990b0146e62b084930b0146de2b690b48ca319447a350078a4e401a8dac615086105d62b6812702e946ce2dc8200997b405465e51b1817602fc00f51af82ce05948d6c06d00c2))) (q (q (ReplayFast.packedGroup 6 0x4b5a9bed38d26fa2c8a9c6c49f27194ed629484eaa7670e0c8f3526b896649aa2f8c5f90be12b361bb8acc8be317c42d153b189764d129d7c42b01314eb62b1871aa74b4e9448284a516454eae22b8453084e13129d4c139065a49929d3c34b15f54e96250849f121d4e8e2b19088a7431234579539f818612bc9cec42708f14e6e807871aa733157c26c5349884e4d2423e5397837a0a1286ec57921b913a61e284e8a5a30314968469d8c9a1a723dbc7b710154e5621384ab22914e4e1eb87fea6fb127c9be4cbb99763a240e98ed2a72346c407f538f8176426a9c6c48d16394e2e2ab816ea7130f7428d52e78ac24b9a965c12302a121c624c92ca8a0b1414438538795ea0dcc56c53859ffe080a9c1c079220d4e060d781fca6ff127c24c8b1aa6fb122459c537b8b820f3a9bcc17f12fd4dde1d8899ea6eb155c8a0433f806e0cfa555c36715554dce3d5877a94c30d84530537189d243bc85d5143895e450a9b7c0ff020e12cc0694ad386de2b4a905c1d924154bde09e92f6a6db05f44c947ff818619bc3ff536b8c7e093a9b4c3d309020fca9b3c04f0391449e2e085bf21691d1e24583d30166194c3a34b0f89160f4c059912695870ddc5614b0382fe260257fcaff093e12245874aff95fe1234581420982c61c2410450a9a15244029b2c075020d442e2b387dc8f4f15bc2ab910b202918ae2ab817284130ddc104834f0c560d0c3d3871aa24f0ddc3299126a09f0f4c827535586ae4d52996c567265941be028906ea6c70d0c3d38718a6c3120c579535f820a041c05d8045003d4d7629784b908394d6e25d8106a2834504228516180ea056410281fd026e4582932d26506292aae1b58aaaa6b312ec0825357884e12bc22a471f905e1c7a9aac62b0a69237e24088dea6a719cc9975351835e1b9c1c38318a69f0ee46ed534d82fa26629a5d0f7224145168e5852b0246376c0b38165078a007c86a9144a69314242ad48078772149c4038063082d4b86970882ca68f0a541d1534586b24d0e31f84548e8f1a7c3a38468a5ef1b9c97b446d88da146a821d0430a352f9e1c08be6a667108c999534185362a0a99fc82302ad4cf62e083c6a44314bc091901b2442376c1d4933ca5530f5c25992a8a67b40548e5533b8ad242ca99cc7410ea54cde0d78200a66b18842185333890e1192403c3ab100d4cc63a8874aa65f1b9c1c38738a65b045c3ee532b8e0e1c2457e5329853a256294fc423253d461e2b491868eeb0a7452b4191832200f43ba5327a64e2b1c14e8a4ca64f0a3414a8a8295970dbc1b58aca8dcb1b9439c5325835e256295ac48501664ad2991c683088a4c860b3855a8a7b1f4429e531fa63e2bdc1b78b18a63f0d841bd8b4a92e705f44b9531d82fa25ea288c511096d4c6e1bb8abca63305f44d351319f3a0b6c73247bba2621eea98bc17d16914c5612593138d62041a988d1a302a54c3e82f81c8a5e7163c979530d875a10bc84d4fe19fc23e8a985c0c3097d4c2609c8318a60f0c6418886e3056d25f603b897ca60b0f2401b816ca60709dc81153018b22164c38952ff821a0ada97ec3df0a354bee0e181c500a6417a97ccfa302ee366a299c1c700a60c52222c0970435110e2218533088940b6816837b06e62bb2816cb1907022b3a276c4ed205940c62029030a5ef06ec18d52bf8b82185432146198ab6186495f52f58c2e190a979c5970c854bc638487dca5df1af438952ed815a11927ddc311063204ec15b4fb59e563ed43488fba86170c2c184851aa29b1c248a5914ca5d71c243838b1889db16fc2e084eca5d3164c2ce8642a29715dc8a552e78846120c32c84630e514b9632c80af08cd4b8e02280bb2565085630b8214a5c303440bc52df8186402a546c0bd15194b760618104a5b71ac408252d9a5b20dec1c18ab2a5b32c641bb8acaa5af0f7c23e502da05a0f2c27652d58ada156a969c66f018611e2832c57907ae4192968c0c7003d44e689c8204a59f0f642ef51878e12461a966c6370b4544e689c807ea30f0d3c8c352cb89062ce289ec41b227a1062964c70710754b1e5a38a0702fe2622962c5c122f549ae1eb926aa22f124c1d891170b014b0e23c847d07ae131a960c5bf231b47748c68642a57f19e421849198926246295ec6c7243f14ac90f52bb9046054a569c36706c22b4a917d22f13d227ea95cc3a321c214d295bc653256a1d1c34e52b58ca6119a959c11f024e007a958c16702e54abe35986b11eb94ab66ed852b21de487a89fc507227d43ce28290f2a55715142ac816ea10b059c21780989e630414355828889af37c47e084d71f8d0e5e2819084872b0e541ce839707423cc21cac3951e460e7c7ca439587320e5479049e986c227a2954c41d082e4a9e2de83cea54b0614951c18d119d24a60c0892c919323240c0818d14612326464818512514a8624e8499090a24923cfc83f0f3e0d0294fc4c90aca1f1a864c7292192119a8a5c163229547366ed921f239a43ba94ec13900ea0cb40ac501d870e1b9c09c832d20394a5e06287d2a44304dc0338152a43f048c815447b818619e423d516d8aca45b24f4c35d06c627a28fed1fd0302061445a51fd9292063445651938ad2464a1f8c51f07e147e61b49220a3eb47d490f51e9844647a25accb5116b1477e24691de906307ac8fc46b98daa) (ReplayFast.packedGroup 6 0x197c2c38660a59b16542cf8642a55b18f49664f778c164ab20adc6bf1ce6192c7dd801d02b5183630691e89a1f158c7bb915a8f7f3484673821f1a1d11961e983b108464da43df8464a8c31b248bb545f8d921e52097c3750daa04baa2ec8430fa2237aa2dc1d11e5142b625c8104825f439c420879b025e0aac8565459831a12da4e3c9c7096d463e294902a89f713ec0bc4fffa31e464a6cdc82d2529095e77c8f2904a6095c7618fff1b35453e82a914e9d8b1b7c28d4eb79d8a38341658eb68f3304c43cc54579c1a0b2475b4aa98ace2aa2a2ac13702b13b06a2a8f271d82073c72e5455a8aa38fc0eb8e14a8ab07440f18eaca8a7323463e81cf18dd5146089816ca89f1e5c7fe53ed81164fb2a26c5990dd20adc18a46e18dc20aca84cc6c9022e06741919098a8973b0c0f38ea49553147c26e49c7938e2aa2220c3b10881271e0c289c6a1d3079c70850d1806604a23ccc2ab02c60d3486847618f320bb20a1c761028542c61ae90b0a1a71b540988367068e1c2c54dc2ab21a51ede3db848921d11ede54f8483153517962d483e90d1e0ed43db85e4a55b1a2c2e7845f016a19743d5875e80ff101c956807ea8934bfc644816ea88f0f9403f544580ea110a956d2ad07911ef63de818ea88744840b7543da87a45b2221c5312885026e04d862f08850bce17984dca123424439351138cb2444aa21c33302b151062f692bea87f1b7c18b543d8fb21f3c46f543b80a604faa1cc6db20c550de8bc860695d31b34367867295bb0ec47a547dd8ace147c3ee49e595d22b740c289e4a86b1c24264918f22b550ce29690f08ecf15842418766a86344fc0ac5221a28a488495643bd8aae151c25c83bca85f14b420e542d8ade18ac22b542b91a629340c189aaa7db03a404e42678b9e183c13393eca8533fd470a81e119753fd60f68cba804b00947fa46e5838a49143725249a4921c0a6f1d0270c2e378aa13c34706a627e29ffc37327fd509614387370505508e4fb82ab13c9508636493fea83f04840b7541d8d123042a0dc62925712aae555941913ae0d7c4e4541986ba0d944e54f459e863d1c3448f44814b40a4052541781be036462552738af649caa0ac85d2029504e09b881895570d8455554118392052482f540f8462387aa06c40100960f8a898cc5f01d2331a818cab1139a0dcc55646198af61cbc30c45d3897640c2204c5d322f2102472cc52907993796091816c85bf379416f91309c930b7472442c7858e0aea725ce5905820b5c7254e599cb20b2c7b346638cc6452283fd2fb060641faa05c5b1048647baa04c25f0cb9501e09c8314a80b163c2eb86d10e0546f680791bc9217232448554039972421aa00c1c7009240123cfc2ab0f3e439a3b3c6590846118c8f344f58eca1d9c3e387d109ea11aa3ddc7090f754ffe38482ab069a1eea9fdc28d03424fec1d153fd8666418a9fdc7ad0f2e0bb29fcc353063e0e8a809c13700ce404a31dc63b0b451fce41193708b1b0e942c647638ec61fca829c2730bae414a9fbc5bd07994fd62cb8606a7e7175c93353f18c7e114a933d0610392014c28d51c7a4ce2432688c013001a0202122c14b02d908be68891c7048a08bc67053ef8d164902602c025180a01729f6c1ab000a082a403c4b92036401c1dc911f023e201c95952f18ace4bc29f5c629052a4ada8e6c52b244245148e653e985ea0ac289ec907118a061448f4abf957e44f42635173a2e623f2334d1fd127e19a44c353e787b2106a55fc52d098d23ae475829b053e2afa475c8eb053a239a9f2c2b120da043c0a95303869a4f0a95dc48d0932286a602cc05031d2e3e97d81c50bae2e3a7cec20503fe01240e54f77906e1ff492542138122084a7b8c52b024a4aea739c6bf0565395e0b1813106e605e2256c56f084e12b49a14241849e4c0c124423b848208ea15dc2bb1cae3ddc1678f7085770aec73982bd1f390aee15d82c31cc94f16090816c9e73020c19a86df0dfe207a737c1e723dd3366020825d035500be66c8e6f19aa00bc6764e6f804e00ac6dc4db39c6e397c0ed8e0c9aa736cc1668e64848309047378233046a354a737c2411a5a08fc79c42418482090c11b8d22847739bc11d8ce3048a3ce211dc23b278939be7218cf3047239ba8a7d05f229d4f8e35e93010da1209e255882690771b5441d53e1899a134436853df8dce1ce29eec66f273d4f6e007800b056a16640e453d9809a014428d814f0a5243da9ebc2b1056600542cc81ca9bdf03549d28b2109462d1a6f2cde51bde0b746d953d58ace4f4e36493d18fba13c48494533862216643718532a71b031c9c6500da01a4e5413f828106314d4e85f9352a73317f42f990be96232c441bd836116792c46579836f162148be026918087871b3c29483c295a72b4c91751778a3a45da95fc51d2731486622492bea2db147c8b651f5a43247d2222c6210889495603a9254997b05d465e44418902110294ac56925294f3e1b99096a79b1afc36853cba3b200d41e685c30e054f2635986ad08a541ce2f983d90829329e8398ca6a78f0cbc38147fb8bc61fea9e2c23d19d14d563649354a787158c28e87dca51b4a343fb53c1803a004409453bf8e2e08129dec5bf0da14eee38a82d30e353646383871a99a333440758d90a773134c26882b4a76f1c1c393538d884e)) (q (ReplayFast.packedGroup 6 0x2f8c2c1858997fe042437e8bf48b072fc4118821d173e092c8ab8c010d2246a21d3c231074e092a2bfc005013912a61258230894f097c90543f583ca1a6c1f785ea874f13341f283ed17f6112c99e426f846208740848bf51fee16d42d58c030dee2ffa11ec4cd09a608de0a590d0846304245fa82310dea300a118cbf1046208d45cf423197e204245fa84d109a61bf45ff81e713520cbc15a82cb17e508ae26884cf0b7242aa112c6110cfd07d62a9854102dd074e01d80e100b9042626882d5057a2ecc97f8bf2813f154c2a081728087134426982b6807f1acc35686a7043a346c0fa803f1a5a3d8c7ab8d9301ba117c0218f4f013e390c7739027016b15bc22a409f8116094477f8c99007602d43ad87411c863b9c1388eb103a64832021c6a70d5a1acc68d81f5007e364c7ab8f6308be34b406e821d075e10e49e48e431dce409c23c8105123900fe0fa86b3007e34a41218e3e807f07d43568d1b007e331c1218d76807f07d43538687007e34bc1218e44807f0944112803f19f209c4115403f88be182c12885e106b608c4121843b01160374021875b0eb21d7c11b87ef074e1f5c3d5883f108212a4253823d0cba197c3e185710b0616242c585cd0b9618c42b18707013e13fc3e3803f02120024015802107e9027e5f2827117dd010e06e808b0876117c05a80b70002010c01f8bbf04de027c40b426f8876182c32e865f0b06172c137823d0faa027e3a8809e84df15dc39f88450876444431888150eaa027a11ec57f095108de30587590ebe1fbc3d5865d0cbe160c2e591110c61089622f860b0b9e089406e826e844b338c0e886fd1a4107d635386ad0d66346c1288687043a0894138823d0c1208dc0fa8cc319ea337c073860b08be409c2e78479219d173e2e7920d26e61972304cd691ae2341466980e708be173c020821d19e6073c90687790ef61d743d580b5281202243048218847b089413886a70d5a1acc68d8251043a08d411e8e191b063a2c74a80410116037422f9027016a11e43ad8741241a433e14c8105121138be3bc875d0169089635682249a3709dc685c2251a1634b47738e429a1708ac773940e8457342c1158ce2844b089411a823d044638ba112c22519e6087c68d4225844a08dc6704e4b8a4244d26fac5bf27c137062c785910cf92d5625084a516a936d626692d496a7147c86744cb8ade450216fc2df093a126448b42df922a12945a940c981220322163c2df1b82132c6da82d71be90aee1638e4b0575219600a801901910b1e16388649eef4eac2634dc185be132c16782d31b813b761f2915284df0104137808b1eed2e4e3718b9290ef0c1c13e93d690eb21d414982a1158d21d6474829512551efe3df88751c6e088c7114875846a08a476e485790ee215c43a503182262a3a42bc18510ad3fee55590309d4b00c475240f781ee3fea869c4b90cc1415618f90d29cdf0d9ca0c4c2d846a39ba403cc2d100d36c62b08db0979f16dc82a486f8ac221ba331c2f50565009602b8024885b10b433141f983f22f3a943c38725ed4a0e04b9334878715ac1e1466b8cd6193a8b0d29d22c1187630e9322a503121495b52018af24d2221fc565087d456e2b3915a97cf0dbc5f3505580620eda1c8c3910396014c82a519b837a0c62773c24304523b9a757c56f0ada0f3a752c5b72336063a704c27f24013206640918928153206014843b01ba0282088c1110c9531f60ec81d728a513a62b584e883eb38fc11e8cee83bf077c0fa8e3f03b63a220fac1d5039e3d520efced31d5a079c70a41dd83ba077c0fa81f103de32020efc1dd18fa3a940f98ec283bb07740ef81d903b632a20efc1dd191a078479441dd83ae077c0ee8c969b6738249408db303ae077c7204e099c12512c0f181eb1d5d38267068e0903e2385a940c1cf03aa516a493c483124d49c62ce85910da13fee07a80e91a512216938889290b7159c1a994668c9f216c32788849023120c2b084f109f216044088ffa90b7193c42d81851101445e296841a9dc73bf477182331c5540f629391b690a7062c4294fff8e1215cc2118ffe9ccb06140c6884690c306144304e4989764fc2587c163161d36c628e91169aa739946d882c10596354a616c3a9075a21262b792868c9f193c42e88490c9e213c0bf889290df15a4454422fa50608ba435c0eb1731219615d88651c92392a432c2bb05a6392a431c16920792126431864f109221740c1889290c7193c431889711260ea443288892516221c2448ddb1a1e2232432c8930752376c44684831a1d193e94088651f4e218c2b988510c9e108c454856902c60ea46ed94351141193e4329281113a193c451929110970604425464f90ca0ea47d388511bb62284940816306c2193c43d886b1151193e343853110c6167c2d084cf003a0eac2cd927324ea0cc436f88ab0cf6193c15b8c2d27520c9c43754678d924272a10c325053a0e8a940c86510cd21ae2b3942090cb218ca328865030a21aa432c563075206140c688471bb62194a3388370ffa475c925885f08fe4a02a33c3a91bb6456c43254659f4e06144265163897a458a7d3c18b1f4d49f6384888a913f0aac1ae8f68911714841a9932c90c7227c445818510c539966d8927d057e0b2473254638226421a9b4c5510a96146a872c52321c9198603781068cbf) (ReplayFast.packedGroup 6 0x4b4e4d2931714754b0e30f8712a45b48b44ff44e389c640fa95bc7072525466e91b90468dd31ba48cd50eb86fe2a5a864d307289a071a526ca4d11b20a5c5414cbf98ea32fc16581a6953312c454c9064815f196424380af21911d7e374875e9dc7204c8324acb959643ac51e48e591ca3b8a527c00d256d1186230899a8e8b1d1410542938526293a95bc42b22814aa624293ea8f330dcc3cc43758e160dd240bc5a5102d090e04582428fdf008c3f74c2d8b5630b2903c52b240d10b6258842c95370dcc54d479f8b325012204c58f08111e66384879886eb0dd43cf4ff580ae3fd294fc05728514a4e290932ca2471ba454cc5150dc6448a472c35d06ca2392392c725153140ce25d9032a52315e43749388a51711bc28d520d88464832944d0bf0e714946a2690788e4b13dc3924ffb86ca3fec84f524987fa02020dac13d036a0c5a920c29525713da67d48e5b05963da2909c93d06be24e223ac64f096a11d2908c4bb26854836240911ca41743549c85207824a13a28f3c3331509478e1509340a38342f433951a98dbe14a426691a9062946fe36f8529065e49228dec65928ba479a8d8c4cd224e41028d4c31b065e41fa8cec639251141ce25c90728c8b40fc32244658a3e120423251858c9e46c254cc5731531454e03b84bd285d43fe3008077230943ce36e86d9255943ae1b6836f13a1438e18f832714ad246e249891aa1a3180454446b986da0a5435c831f21d5433e36f9406a157411c18b508d826e017c0ac442993da0ec44f743bb9e26114c22a83bb0851413e8f38c99107d3fee8468a5085e71eb43d787970bda0bca7d2d16b09b93dce0db81fe9e2719049034efd87a612041f84d69891635a2773c5c1083117962e385e493570a5414e89aa8ce719e432786729dc723bc1af88e28f2b0a8414e88d88f1f0aac40187950f1e13cc278944e9d631c243ee4e9593f20d744f34609863e182257fcaff162a2bfc5808aff09162c324cac48913293a2e2f1869e9cbf17642ed851b0dfe0c62721c63f0d6938662978077255137c625a92d29bcf4b0c2614dc38d1e3cda3aec5630e120d343ae460986ba0d1c15583a30c120d026c1c401098935de2a2855508a135c603b92929ad302cc8274b73891e2dca31dc6350c75346e23e864e849b18e4107824c96d71b6c39c4b2b86f6058c3858d1a943b28745b58b2a9a370d343cf4b9780ee2e5a5b5c18516d50c3e186830f229d1c5638386d502620e04522883f108220bc3cd87150e364eec8ce4951870602cc88947bd8f7a2f3a191c32306520c7c4a8432394a60c8c4a94aa5a8ae370a550cde71cb60b247b442279dc62a941138aa0954b2a947354bc585c23c7a5d7cbaf178a0b345ef4bb1978e2ec41668be09a0b47048df4cd98f7e33645684cf3a47e48e407f4cd9857a0b045fd4cd38a86151c04c4b538cca0a12552cee3044238fa550cefd043e3cd223ac3ab075a11d43274a9d8aca2d4a3dbc7b7154a2a842498a9c8ccb19bc32786649807300c96c89d106f228f264cc573253d3206157831a98074b644fa4c01a60e0c6408690f297ff0b647a44bfd9ef63e941608fe497f733dc1118e3297ef01ec302820497eb417c8bc8db297e72fcc5fa8dcd05923c3a5fac2d5057a372a5f9ce3723c636ba5f8c2c117892f8e0218be297df3ea46f382e11cb52f965f28f228eb72fbc3ad8ddc97df0af415f8db697cb3d241608f1297c704442ad4bbf884610fa070c0f901c233425ddc5d72801291e38786bb0e7126f67ca8e67137a0b5c16a8fc7197237c24decf951cce0af47b945cb937a172c5234bb380d605420f7c56b0a5242d20f4cbb303d207bc7204bb39e52079472f4bab815e444a5cfc56b12b92e5e29790fe91a714a4414483b86d220ea44fc31f113d19a633488d3172e06240bdc17b14092e5e334818711a52e367cd8f2907263e8a121c24319012b365558ffb159a0dc41be89ea959b2b344ec4ad195a22e3478f82bd1c8d2e3616b82c11c692b467978e3705963c3a528c327051a0e8a4d4c6290a69234e33488d3031605f446548d3921a05fc46048178d1249023f7c5ab03da3fda3ebc57b0af21a020c8c02103211f560c589388f8f14a428d47ab85fe146a3c2ca4f094a234a3c1c27301fd1dee16392ff05751d8619082ab06e206843b04779893246f48c947778c522d1a3afc1b706311d769cd85808eb70b547264759801e020237bca570556297a32fc5a3037a3eea32ec5d907c5196e1b0836715a118c6193829b1e4118263ce87ac8bd30cc484545cf80ea08122e6c2770425172e52883811355162607982a4899f134426785888b17162c0f381e5172d162e5c381f317ad162630b90e284c7076c131458383b64ce413144a984ba416a253c60f07ea1a442e387850f56196a1fac25924250e9e12c860f04161e0c3aa8776821304245dd426f83ee4942131c5c919b108c601a937a83f316ac0ea85c90bd104260848bf503f208f40fa422b87ca02120fccbf1171a008c118821d02122fd40f2826f0ed61dcc3b6904b0fda1e241d38bfd01f208ac6008693094e0a945f1825104c62fdc0fc8bff0b560fbc908422b971a0e9c5fe802303ca09bc3b987ed04560fd45ff422b8ba208ac25443a7971a160c1d385888b072e3401181e504de1dc43a681d317562e7c075805d007a)))) (q (q (ReplayFast.packedGroup 6 0x1b24554437fa1ea22ec1bf88e291db23e4468837d11d90f5629683d4a307100ca1b50f58702238a860c5030a2e056247fc18911fd3d1e3848f4682e341b40b882b0a09b126c87a4f47869a4a4a54dc70b0daa2a6a563d2e9056509ae0d08ea9209a491491f8ee11e8e09ac6c748e980de03fc08384b324c10a3e14788e9053e2b1a839c52109b90a3e147829112550ae60e281c30b320ae2471c8e3070622f2798c131070243048664b8fa4722e3a1d6c64f01860eb23acc0bb041a3cc20abc75902ad1ba6374935289cf0ee4273907309721b341dd4759802a1d6287ac4a514410eb62ca83aca02312644a146578f3e071a099c657026532be2528cae9673123c59c4f598dfa1fc2201c6ed080526769258655a02245da27fc6891eb10f5636e90f4826719543a1813307aa13fa4cac99d091a26524cec99d093e2642867c51d28bd2fde0d982752511087e0ea91a680ff00d403f41f9843e07e248cc0db12310e9e11183a696b30ccc5fb4b5196a22d6216fc0d505bd406613d9018a0e714b48394ffb8662433a72fc6dd1cbd1e3e1a3878e97772eec5d3479f8dba1e7a0f0c3531ff506460f0819097f7460c5fd44a784b2129a858c347216131f60cf8c7ca8db3b7c81b823aa8d7124c482546989122ca29afc63f09762a4a6f8c18111f9198625e866126bd11866f88460a8cf12d496e5457830a515a49bc185126d517690f88c8a8b7062c0bf8a0a86f30d8c1bc4661897a1982a2bc18b127925861ae835f12c148c628e9230a89f060c47d544b89a219ca834c56f21ba41a2a14c18b1299505e5a48a0903062442669ccd302dd4a1690f8b3e9fff15a47ff527d929627dc93e8a329ba3045c6e8516b892a2b7284bc163212d110628f84408f8315a48b5419d8e3a1f040ce516b8762147c364916b09b1026e04d883695a71b7c09c8331062d1f6e56987daa2df159ca1444cba20245bc2ab800b099548760248082a2df1e9c8805131841a421238dc03322dd10fe2b4916d087e425429c88330e35311630d928481cb0394a0b913081cb03d407280ef18890de61bd8379139947ee048827323f5313e07580f91aad2f9e5f380ef01ea314a538c9b114e2296a5f3cd2501d23242570d44b01de03d462747db8fb6487457047db97ce1f6aa26c98d12ee0dec49f544b991a03a469051f9a4d63b8a3edd1f913b11f3619887da81371f3404d5435a326287254cca99107d4546416915a953320bc97b47aba43e048c8a8430186021eaa1dfc3bf153111062b2844081ef03dc64a80f1189542762b4909ca85315a450e4fa58ace3e92a0cc0e701e631129a4c0ed198d46f63838383237936265008a0b0cb2273221dc43b2691345e1f68fe68b4b10ec2d24cc59b12345c0718cc49b13035c0768d88995f12644834b57995e2d5a5aac30316a95046490892aa81f47dc07f5083809214c4a084b1da106124c2418b1ca817121c24d8b3696b32d645ae8b6d09022dd2a04d2f30cfd3f2608782b096af3f3465883ed1f91256e4ad8a8296a32d445ab5405a8125014a055409a8123332a05cd8d01ba3cd2a04cd2301ce353aa03c0332712476c87b801500961f1c2a6901ea80b03cc06d8d9e979b2f3460382351749029ea0294071e6a029c658540781da03cc64754059a46029c62850839642120459b405d8066017271cc5db04ea420a68dcd1b1c72323c0f68f36a7e30f9426350198ba211c480c53438106037e023881881b3036466680df18a12a4e2a38a928efb15bc9ab43ad8b420eb4339877c9f9749ec3684cb385ae3f4216fc4a305bd18ae2b7862b08a932be6598fcb07de32ba659c3e907d632ca06cc0d901d231828d3c5c90b56179c8d391ee8fdf16ac0f6925b0fdd1f1e26687c691d751043fb48db80260034041429385264d0c475828f121d0a4e46d829314d94fbe835810496232c4450053ed94d6060c4d840a781f203ac6a740a390260c5a001c0a30006029a9cdc09120af032c9cd9056953704c454d53eba1ee47da02ed0f700f90086010805ca777059409453a9810202142989412a737013406551e9a06a099a68dcd1b18e207cc7364d1b83ce07946594c7f85ee31fa3bec3ab1a350f2e1f283ca845308a43be4817812a459a40ac77d231247ba3bec0290ef916162c291e8874f02341d345a58b4a205c9a4881500061d540515389829638920d5c2530355008e011922b0fdd4dde81a83f483f3079c12985ab0b9207e4404880b20961db40d580011fed2d56182851a922b2454493c49b16a924864938920a6634fb499881d29c5f022c71751998d4a46629b9c02b01e610e48aad155014d38be06e91f2814b00ac05283b49233022c13180411c5d245648a849912314d362a1862aa3e70fa48f95349814e40bc9f751f3887216a48f94647843a191a48ac921093e2452773c64318ca3b9a9a1c28d11d54d0656d8abd034229aa260c3e50981478e9938a6b168e0a4455e47958f2a478c5a3829f14d51e5649587951219446625e9118a3bf187c8224b57a3be2d5c24a8b62a67308346695335892a247a996caf715b6261c0978b4aa64726649bb8992a62f0cbc8ac4429885227ca207c1170a42103a983c617088a41c410d52f78ad2364296cc9ff0c522822585d2d916660d8458552d986de0dec5785039a0720fd23bbc77716594b56596934d143d) (q (ReplayFast.packedGroup 6 0x2c8459b848b168d19c6008851717e61bc437586cd1b6607fc2ef872f15d219c46da91e3202a4df409b92588bb300442668bf50f8e417c1ee85d907c207fc57f90151b6a1cc414291e326fa227c4f2848d14a9217627484cd10ba217e82f831690bb00442b6813d21ad21662df93cc90af07349b7485581e62e62429d3a51bde2432428c851179230bc1658c1690a321445f88bde90a30af416b8c2289c737d427193bc909f14c4381484d99ea1a44678484ba0520eda423ce830d223a123ffc7ff1a920b2c69947ff857a0b5c69f47bf9dd6388c1648dc68e5734145f987bf057a0afc39547b78f6e3bec15e8ef28f6f0b5c1658eea8e7f12dc1ac8ede8e5736b41118cd483230fb40c846d18b3a3f2a35cc2bf1a7519f626382df23c119ae294927b26e219461fe87c68c9f30a416a8bb68b430b5c1708dea8b3f14fc2a6816e8b372f4c5ea855a8b2b394474782c11cb911d666c8d04875711d41d58595090e123c5b64595a82211d69508475091a124448f4475a54224741d6c4a516c50eae5ba892109362d921d4cbfb2316391a1bec6c91b61092e12584b686db487c4854329843a0d6214cc327032e0a6471b422f86a6427210bc1370dd61bd4a098158803b004419980750a62440c47c938f01fd006e008915e802f0044298908d02a2429c0b74011908e24543278579075200442d0801d042e224c4448017109e49d46ed82b51c322234443926d151e36c417082cd1c9d005e00b8217112a006c42389151112224c1a2852511021de444b4217845e0df41179465042e215c14a822f108e2454327889d10a20ca41d593c111420db408b889b1b9a14b425986fd21e90eae4238915113a16542cf801707524a3c45486430c521bd4795436d90a20ea49e088a107623742117c21710ae211c48a80170c9e0ea40088ddb1c320db4451889b113a228414a822f22d50db600b83ab108e245432780110752376c70c857924ea085c42b8295045e0e241b68499093e22621b6c1851e820d9442c422f842e215c14a864f0af249d4117847107121eda117c64f0af249d410b83890b2a16841d48ddb045e1b4493486db003a193c2bc9275056a085c39c8aab2556051c5f2422f8c9e15e493a821710ae006c00b859f0b3619f41c7822f08ea0db41d582950ca10eae0c28868845f0d1400b88a311561ae443d4217908e0eb400b873c8037006c4238017122a4b3200dc24f108e005c2cf801b045e085c1d6873c86fb005c44a88531145005e1be801724de224a1bec01711261cac00b83ab0c9e211c3ff88570cd612d42bc83a9122a1cfc93a8ddb071e21e4444926d09263f541be885c8e7f005c427472b802e211c8b18886802f211c8b180171136061442f4017908e19ac00b88ab08eb061443640179f4e0eac32788470ffe215c1b6801708ea245443044759f4e0eac32788470ffe215c1b680170a4611d4326857910de124c0c290a3109a1b5493a885887cf148c8dc40178aea0eac32788470ffe215c23a864d0cd612d42bc83a9003a006c2cd801710a2219c93a8ddb122a212c43d885503960e3c450889d02621cac26483b10a3e21147648fd50e7e06841f392551969212e38388a88453462411448479096211c49b885c9097212c442423b847612da4dfce351c8e0b346d74937831a219a425ce65109522e645c8f0f073e3d9a45cc3a1073a3c4242ac87b0daa22aa3dbc59b002e072c42b859f0036086c5668ee11d5209946c7422f845e12da288c51113962ad41b78ab08a2314441b592428a2327ec1b689ea896f12dc28887b728b222e225bc9bf126e144425b818506b2215249bc511126e12da4dfc511096e06144e389c306b226fc384945126052a1e0b4844e938b0cbc9c048e18f722f3a42ac17510aa4882439c17524411ede25b81850a2327143db85108f8b461407f47b786b205b409189c3023604840898fa911c221cc2988a870272401436f805700ee431454f853f0a8215bc28f851b15460f441d8916d0fbe1f141f9847f0f6e2a340824a87938a05b409189c31f5223844398a871fde43142ae89c70d923fa45454fef950e14c40b6811b02423ea4470887315164f9425b90b127220e227d4cfa9096d3fa60b193fe9f5306044e24f639cb60b747d44aa78ac64b224e1caa71386061425b4ccb99961a627abc3fd0816146a55bcd99093e2bbc55b837713f9366657b931b14091a2e27f8f551eba1a2c7af44ff89fe1a543478f6289ff13fc7ab46999fd21a4c34c8ff099971a4434d8fee997732ec06d80e71a8932ee6cc80f319952e5694f8cbb172a31d2928c597252210c2600c13924a23002092c52b024a4cfa721c4bb1c85300609c8c010621139e2b584e6a8e3176c704907901fd4ce629291d29d174ce4958429185223a2aa37c9f51e8e28c29b7cb8f1b65028e007801d021a028a8ced19d049d46160619184a66b164410d4a4d933602cc4b44915875242e432748ed80f24dba16fc2df122a245c99a892a86ff0dfc476428f851e2932493ca9d15c50b7e49382df16ba125c5b64ee3a0ca04ec80d8ee325a244c2771d01b1dc5517e3849302a8ab51448b654379a1e242a725c6c9022e392a949cb2b11f94a2648581132785498692587f70bda5182922c1ff0f3e3e72163c2bb20da0b1a8d3c10b0a3543d61d583a9082923e6032945491c7) (ReplayFast.packedGroup 6 0x15c648f87c68ad7177c289445d8ad6199c22e84bb0c7615c222ec56b0c6a199c22e85718ae205fc0c2898a8ae325340c58a0888bb15bc25d889508ba044c0b785572689117622e8a0913ce28d418f855f0f1e27e222ec571030a2d3c59d8adf16861b541c08131099214748bb87d90bda42843f287f70e52117492546678ad612ec1a28b8514764b4c9b28b49150a0c9c31d8aeb15362c5a31dc8950ade04e48028331210e436402f8a4f10dd18d610a856b94462dbc0c28b30842b15ac10a43a9965a2c2450f8b7102fa415457290871331085625a84270cce1df431d84d1095a46842b793dd0af2085408383a90f4e4f8c2ad456b884e15ac5ba84cd096a46849ee85790efa42e431a83c50b4608542ad92ef07512f9629491b097bf1f1c87b4bcf907a40aa4c4c989129606144954a6d865629b2545c531109e20a487e421d843a417225bca8b096d2f2689884b697573a2c25b4b93843a51b21ddc3bb096d2e4672184b68eb31d6425b44e789ce12da5c1d19d096d2df68ca84b696eb484425b4b6da6be12da49bc937096d248649084b68c8b0874322424d849a12da5b2c21d1bc52d7610e90b68b9b08742e64b47843a40da48ac915096d2c5672484b6895b12b425b4213843a084a120c241096d2ba69b584b69587087488d4a83a62a12da10ac21d042928e65c884b6946708748f549a3843a409a31cc639096d091e12384b6841f083c25b420d841a12da108c211096d18de31b84b68c7f18fc25b4649843a192210cc21d0431190632084b68c7b18f425b4249849212da392d0a10e4924ae51c8a3313ca2ba458a82ab17061c245618b47063e0d4c0b1817d030218241a089a312561e843ce801d0f261e6c4168a8305da456c0e78b7d257a0b92574cae9146627945c18b47162a2d7451c4b63910a40aa5aec7090302058c0be892b0c12268ca22932695d328cc4f28b83168e2c547e4870914720e240b1817d113e18244d18333264d28ce58a8b830e122d1c1a98a39030205f449589a302720cc4843889d21b228ca561cb4706ba2c52519cb5d02261f745be49f7968e14c41928183121e27dc2b688a110461eaa4fbc325168e2d342b18b410d9228cc84389f69467044ca2f8af893ef27947f48af886df159c364836f0e0e4f423f1c79f24990c9650381a194720684574873d137228fc0d085310fc628e41928a330ada1eac41188a115850c9651f835313ca0c9436489f728460d748ad882d106620e43cb87930f660bb417281cf07451f8e51c8563070e407484385e91372044c09182a9064e0d4c8678a32834328fc51c81a1210e044c0918a3328be27da0d0c9d3147228fc29889e506ca1f8c0c688cd220626e40d0832506a629443d6879728460bb23f1c9d306ca28e4089812314660d4ca30818d0fc623343d98a5113720ccc8b0473f84921cfa574c01d158706344664ab58e0e0d4c9ea40af890e02bc27c8baa9557247c3814aa38a06145c28a90aa8f6f1edc7108e330582388a54fd04b23d12a3636f8813063121ce383870b162d004600888729517004477143bb80220eea273c01109cd197e008865e94ab004496846e980221ba2521c01126a51986008866093f700445fb44cb8022132a4e3c01123f10efe00883be93870044891495b8022482a49bc01121e524860088f128c77004431d491f8022290a48ec0111725245600892ac91f300448d648ab802250c2454c0111519228e0088ae89143004491045f1802217c244ec0112399226e00893989133004488a4897802242a244ac0112289224e00891ae8f4f00443d3488d80224b8a444c011277d221e008913e910b004495948138022204a38bc0110e2d22060088cbc90f70044887487980224352437c011213521b600890ca90d3004485f48678022320a2d1c0112029144e00885a2803f004400f450d8bda51521acc7371b810b1ea0081c483af00440eb82c70a32144c28685071f920d646a9873d048e044c0b58169217a219c568903f0e0616e463287170b4617cc2eb91db1d6e2b8463e88690e62218c2278447236e041c3ca890b11aa517c46e48699d6e2b441428f690732096c52441d7802221a416385190a2614342838fc91aa61cf4085816b02d242f4568903f10ce1c0c2dc87170b460c8c2eb941f028a03fc8c2838903ad21a639e80110a0e146416388670e0616e428b85130a1a3f241ac8ad11aa642f40b58169208240fc78987170be6175c1918137243e426c2158a4f10c61314398929703af2b347be8eb90742097c0eb8a4890cf004430885190a0e1cbc38185b90ba2168c7e486c4849f3c8479782dd1c6d08ee127823a8e231c446598e6a8e230b3c1698e8e86470c8c1908327065625c2338c3e50c0d17661bc8ac314150f064de8f6305a60b3c73f415b802215b489384cd24f6486439e9229078239cc3258be302761c4439890bf20be056a1e0c0110ada449c9148359048e1bc4375873d24f61b3426685d917e64bcc8ee918d236219c41e09353210e42ac8f1830d1b66256c33e885d8f6a26c233ec18513550f062b684cd0712499c143885d0782208c33e930b020d2176008856d099a4dc404390148ce300442b68205226619ac02390148bb3004493d844b23c213a480386f124521bac39e92190d9a15b489382471e262fcc42e85d90ce2014c86b4861a6fa))) (q (q (ReplayFast.packedGroup 6 0x8348c28885020a03fc0dd85d314b2207a0d2c56d0c7e4d649ad8b6d20660114442816e83471c242b48725105a4cea0cbc17d003a0b941b0816323fa2694384873b134e0d144cf81a509921b242b3915b212620b427e80d12142452c0bc87270842118201fc1a3003b007401f82e703f624ac00e803f032e487c57384c905ca0d841a28aeb0e120ba42b3915b105a20dc8a587e1084209f43ee836f09be2b8c57683af0db621249fe8ae521c62e0452b427d803a00fc0cb921f15ce2bac17281fb22b620e43d9834506c2058c17485670f7624ac08982bf22061dd41d141fb832e487c0fd856f09764ec49ad897d26b2024c02f886f099507ee00e803f032e487c57381fb0d922baa0fdc01d007e065c90f8ae715ca15940fd909512fa249a0fdc833007e0b9400e834523562baa0cbc6f50de200fc00e82e703f6065c495803f003a01dc03a8ae321c6295c2f1829d1e5107ee01f82e5003a0d140c088f5259643040a88ae702262bac38487dd15c64d7462241978e76065c00e803f15da0d14965815115ce044c1b78aea832f00fc172838b06c200740c088f500ee01d403588a115c62a448718a5715ce3e7c72d83b1032e2c54572403f84fa500c1f981fb070e1cf41f981fb070e0cc436f884f055a401413e830705ca010c3018601007e17dc2f7824b041a083c28982af10f2421c90f8345022604849d48bb9150a29fc7588a7484fb0fcc0fd8387066204e436f831704e209f4427847504960ab6356873c84fb0cc480283f303f604e436f831704e2012413e82ad0a621b1c8438169024621bc9d7908501321524210914f00ee0ca4125862312520b948b7914d09922322156c54f0aa60264437872b1aa637d412541fb87e6401419881390dbe14c41c6857b0e760ab418b804903f648d485581c71052163c9f041fba00a04e436f8331062e0124495857b0a62511403d81fb10ea20a45f987310e6e21bc1858c131bea5074606430b861e10bc43142ad87e60e342bd90050dbe14c4021830b103e0ab4038807b07ee402415b801f0b320f8c2178863210d0ab639d857b200a0cc409c86df055a0fde08d9086855b010c298864b055a0ada1f9d005066204e436f853105ca0d847fd831900860fcc3ec804907ee411c8648c2710ca0c9c5d68a4b11b10fde09c83310dbe0c648028ffb0a6207eca01882887e70fcc09c83310dbe0c640d78ffb0e7a15ec17143f382720cc436f8319035e06ec1948ffb210e40144378cb90eb2442468843a9952644021b3c2fd050d0bce1a292f085d31b1c364921f15cd0b9e0c088f485cb061400e8acf03360d1458b82e516320cc484390db02260dbc58942e583360074567833121b6066c39d82e5003a2b3c19885310dce15ec09c9005210e0b9c65c83170f3e41e494e8df085cf0074567819b066214c409c884f030223f4a22908d246a0b8c18b42e58336007456786e70af640741c385e905c7010c1988531027240148438cb925fe0ab6427859323050696565834502fa267c4b489a503021b242b38707116a4224849882d106e20e427890a10fc21ecc9d984d914a2266c4ac82150f964c8a0d1c01d12e5066e0c2931c803b061400e419986da22c200ec01d0cd206640b182ab003a0ca418f8367068a066c495817d134a1c243cc834109e213e430487a10f4a1e7414e87930f861da441689591cae464c8ad80a91332267c08280ff0ade201c23f80571126264c0b783f302261ef4171419b8e760ea20ccc01d26390466a0f811b005b052c3e2401d87520ca40988367068a06641558181005a229c452892d112a2dfc00e8a85034a0ba47fe86d70da6046436582e702c603443ce8e57067a0d04047870d0e8904660168199063e0d9c0988181125a007454282ab0752058c17482ed03463ff436986d7112a2dfc45288a7068a0ab43d687af01a21e743c88e57067a0d0440182e5011e1c3408c811503361d0a156c34505590ba61a2879705cf1eb4156d42117e9069618f834527f50076175801d288a0ccc1c48b74805b0c7c1b3819902c60aac19483450e121e64304834109e213e436b87a10f4a1e743c987c30f361da441682ed1cae456c054804104ba069440182e50a6a00b40e785b118ad06963638bf1243e041456280ff08fe007402b807714fe2d6c0ed83f683330ea45fa82eb06ce0c7c1d48b17030223f45fb8b09112a2c4c2b386c9110604c41a28bfb14be0a74a1092b90f5a1ebc312862701a220bc38c81990a76044c0bc9101015205940b3887901fd06663d785ed0f22159c364834505e6069417482e709be2aa40cc82ad0b192fee00e833315660e2414a8f2297ef2c5c44a8b130d920d1439d892b0c522e0495c8a5f052a00745594bf58e7624aa5c0c29d2835225690f856d02461bd400b43a9863e0d145c08a9b030a2c5c42d818102fa2c4c47e897b243e048c44a86c7045e0ea25c0c367068a061458c8b850556058c384817d068206044d387a50f3a24bc3b4882d1cae02a48ad8b8101fe01ac4504bf18cd21b1c364945c96eb3f2444f4b718af614c49f093cd24e63fec1c38aa28b87170c9e593e11ead2a66123939712291f962b390888fb314c41989087200a4a7408d8c008e534af448544e9824e13a234cca9921cd1a2e0708cd101ae34a2333c18b131118ee9c584568c6b1a2c66586970d31) (ReplayFast.packedGroup 6 0x12de1fb847f0936120c2b089111212402c8a480a9084223041a288fb0e124eb441680d12296395c26488f11216270c25b456581460f141fb863f165a241c0c189fe87ef14ec1fb88528a7714ec486849d125514ee24d8499121d0fde1fb842f272a13e66578b2e885f11d459c890e87ef24ac596939508e90f1605183c507ee10bc596863f273e21845a48807221a2bdc27acb3f1e8e261a217c3c507ee028c00e8a1f147627d431f939f0e120d0c403910d1462222c4a443f787ee00741e280a308fe091c51d89f5085e041c00e924f00de01dc2d189491e8e28c4082888d218d10be23f83c507ee0074509848125ba0c2a1fbc47f07ee4b7458e43f7878a028c23f83f71256121496f8b3687ef0f14311834527262d2459b85690e762d2c38392f7105a2bdc502816306f61c921e2c0a3078a0fdc2498499090611fc217801d142a4b7c515442f8926126423f887125be2c8a1fbc3c50926120c23f83f7085e4b7458e817f12fa260a217ca01272627f21fbc01d0316041408380c3141e01dc4a243c588fe0f1431f83f713fe062c4a1897d020a2834061848914350fde1e2863f003a05fc4c0897d28ce51a458d43c588fe0fdc08280c306860f145038a21147e201c886927c878b030c1a1801d078a44340d243f788fe123408280c306860fdc00e83f315e62cec403910d166a3d1c4c143f7891a0fdc51689f1100e44345138f4712890c5e18b84a50942285218bc8c3093e2332051c317014619bc39e4317814619343118345062e10bc27a84f909062cec59e932b25ee20b4588920289f313d41a28af116662cc438593ad105a27fc8508b0b0e4d13d600e84f50906288c51283450e0e4eb441690a1244a1c9a27ac34509f22d9c5b48b070ac613d227cc01d068a15845168a2f13e213d638384f4885f028c18b864d0c460d14174842f166e2ddc5868b790ad24bac27ac36321223642217c0a3062e10bc495864d08fe121c21184f9163a2d2457b890d265615a45028163263e041405484f502f204b44be898689eb15cc27a44f98c46007451e8873147600741a292f7105a4284393836313e910be308868725e619ea18bc63f0e7a028e308847f0cf219b439987370e5e0c5c33991dd085e132c1a184f90145139e4db801d14d5028e2b78105020e434c9c1827f008a02ec8c284e71132219c37a86f1014636cc52b8a5f113e29aa27cc6790cda1cdc39786110e660c5c8ee8673085e15ec265834308fe443424681070ade14b4268807900de018c3d3844f223e139c37a86f10d7e105486f90611b6626cc0bf895689cf219c36244cb88ea007423084a5091a231a23ac475166e12444864475894a1234484446186161244173442f89a215ec230856f085e14a436690bb150e42d2217c92b099611d42738989085e27da273c92b1e8e23fa265cb7b091e24c223acb7312151186311834309ce10bc57c8b4d13ee2d043848e4b131110be00e81a1085d0c5e23f86410b8216fc18b8b51075601dc81e83f3003a0fdc217d27d147d0fde95d83f687e70f141f983f785d2121418543f390e2123459443c5925621c4597434390c200741a1892b142a1224515434386860c2c2458a128687127c2468a0e862f19047738b50861728a400e8b3685d3287c00e8b2c85cf232c00e890c85cb23244858a0303062cfa13ec9491296127c4a041fb9c3a36ac1668e0a834b24ac0bf898883472c0c5964197928e062c5184099831a22fa01fd45713e900760c2817d003a19a40cb892b003a26941728709007e1b7c0b18361068a068c4cf84c90d92159c8ad87bb105a20e415480d10f3a452c3d983430842081c0d281fb062e04ac09d8179015209f41d1829d01fe256447c8893013109f61a28327057e256488580ff00f245d20fdc2e522b620e43d9882d01a20d141b081630d92159c3dd8709007e00740fd83a3064e0afc4ac910b035e13cc8ba81790f9629320fdc295053a4c944b441a5868a0c7419793290745068e172801d134a065c495803f0dbe058c1b081a3034a15e408380ff095e02a423789990f8e4a5409592e0834b00744cd81a5034614a40cb810701fe11fc05481fb12d202ec44290c724f2168c80d83c5097d07ee00e899b0a5213340cb892b134a0b943848329007e1b7c1b0829525522664273899307a62c3c3a39113025617842f189a712b215ec197914f040506960d18197125600fc36f801d027a03fc05f805112d21f1c14a86530fae30520d1c529099a065c01f86df034648a440f41a38ada14a441182e5065200744d28709032e24ac0b18361068a168c0b78885034606948428207048e0d0c9ab879d1b3626620d2c56d05ca0ca429488230b4605bc44281a3003a269438481971256058c1b08345133604140d284e7275e264c103820d068625a43d187d11ad106964958345133212fc03c840712b24a3c19386c71701068e2948197125600744d28329007e02a407e80bd111a266c4b492a9052a2664273911f1326236c2728747065e17844144197865200fc36f801d02fa47f40cb84cd0ada14a40d281a3133615e425a8107020a208c40f80bd138e22149b841a3803a05f44d282e5065247f40cb81a5133215a4294856d099a0d840b1803f0e121cec4d386df068a1c940d187ad105a1b1c6c890bb216a46fc3118127023e2564528824b12d2)) (q (ReplayFast.packedGroup 6 0x49fa037c0a300de478437a820a80df082c02e80a3048e186c0378cef1c5638fc74080ef011a1a8c015809d20723a32037c05d04161ab405184310e7611a437a806f0ed245643ed838b1ef20af47d044698246017412386691506223408244319e2e0af437a8f268417017435680a300ba094412384310d0e11a47478cef1c5638fc744808d01de0a943c58787101a40d41058587210110c605181df00ba1cec25b81130d0e0944123854308620bf4351828906621c94334888d1505155608286688a871f6c1c5858e894f33bc7158e3f1d123a3404684a688d3138c23485038aca3d6a271cd6b059634da234c02901de0a943c5876f1fee30b42e9443195a21edc2ca87ff00de023401480ef0f020a92037c1e303ce3eba02ec06f0dfa1cf4218806f00ba11a405182470e4215ec37a84b709c62f4c6778e2b1c7e3a2404684a71d1a1cbc43144e3814611a402e806f0dea1bfc37784b70af610c4271814702960cc4199907702d605a4091876908c23fd4830936889c7028c234805d00de1bd42bd84b7022605ac0b491b10e4910c602e84690146150c2a785490aae41042df873d096e155c2a1854f0a9201bc97980a30dde1bfc5f2843102960cc4199926708f71fc43b444318aae15542a7854322fe1864997879080df017423480a323c205ac0b484e300de153c2a48615208216fc39e86db17ca213c381917f0cd2140c23d843080df138c8f0816902d6044c03786430b7e2b4439e88510a02218c36d8be5109e1cc43a1858f0b9f0e6439a406fa3c205a40b592e90c2601bc39e44e3a3c205a40b592e918ca1cf4309861500df15ec271846080bb4ba4234805d18ca184c30a806f082205a439e857b10c6138c428406f8dfa017602e806f06662d642e784c680df017403784690146091c36b47258e861dd236bc73d0db61b5c1428289231a4b040d787250b8240f43c846d78e7a15ec1c386d70dea1bfc3c8902b0ada05a45f247918eea00741e291e502fe25dc687898a8eeb1cd43a2893d128e253468789488e8f1cd43a2893d128e2534a2f89488daf15ec9748411022605ac0b48be5277a50e436b87350e8a25044a38943151e25223a2c18b0e891cd65048747127d1b5e00e83c502fe1caa02ec06f25e64ba4234824700ba0a2414386d70e0a104439e87350af60e1c0e4906100a62f7a382c2fd06691b5e037824700ba0a1c144853125e61cf439a857b070e499c926854f01fe379a02ec06f25d211a402e870508220cc423492e900ba1c9403787050a5e104497980a326ce1cf437a86ef0af6487c3b487f10dae10040a480730986146c2698a548ed3139c3b4801d14de29a46878a5a8ed326ec4da8d0f135d1c169748705066a1042382d2ab265e1cf2208cd530de6056c9de405d88221c94037805d017602fc07e8885258a4ba49de8113068a1cf46428335265e1c143a18759129a25249e189468eb31d140c58a090e8f27ac7a38a028e8b51bc51d4743803a1cac0bf8af7167e2d2429082f28e5725dc4c5898528be261a373c4e707ee17a600e87b487ef26ec4da89af1e8e24d202ec169098615e41fb92c500ba2afa208c11b0242461452a84c285033c1c9078f0c80df4bcc23482470c22477463285c10b7e01bc8ab82810e4a11c48cc80bb017e03f433d85e923460a0c6429117066a21bc1cb42838dce0c6a037d2f3048e01bc39e8679097e130c39b828301fe01e4926406f88d2091c8ee85bf25e601bc39e816925e615ec3738679097e130c1fb80ff281a00cc03b84110252134c8d3406f9aa6167c395873d0e6e4a1c33c8283097e1bfc26180ff281a01bc5aa84d3003d1cae0b38cd28e4b4c2c263470d8ba2175c14246cb8d9639fc1668e4c8d970b841648f7e8c4b37746db82cb1bf111a656380a3048e4ba464492ff218e216431282b70276003c00c80152556167c97980430e7a1b7c52193df210e16e432686790d9640ec17b86ff0506146c82b80a907a211a436bc1df01fa1fc2234c4e70da611a43e787f5249647944da46d394fa255c52e8f4714f51b2e8438fbb10524d4413f940f0cd1189e0f981e88c4b0e1c39e45e9850a46cc8ee44b7896e3a3c72882cd1b7512de25b8f89059237f22e9c5b51fd9166e7b58e5d05963eca2c7cfdb1cee0b2c7bc458d9c7e3d6c16b8f268acb0b2c78b43c5878a2d2225bc2cb05c2377a230c55b0b3630741658c3c87ef15b429391b0878b2bdc4c38adb21322cfa051c4b70aca0ba42c6856507ee00741e280a30c7e24ac2518461272a284a2c6c565078a0b9a2b2c4b707ee00741e28565031a132c462863f1199159625b83f7003a0f140518565062e4e5482688c48acb12dc1fb801d078a18fc0c688c4896f0fdc00e83c5014611fc25b8565093616348059149018e150c2ab818b115a4c340b7458d8aca120c24d83f7003a0f144634565878a0b9c24e892b0e7612744958487061612dc1fb801d014611fc3118345201645241eb80c50a9e28ec51e85691b2220b485089370a5a18048689433285e427c01a881313c512de1fb801d078a12dc2b28497142515961e283f705ce12de00e849b0926230a1fbc3c50aca0fdc8e3849b28d50fde2b280a3078a0fdc31e847f0c4612dc4868b490c02121c59b900b22920f5c062854f140a2bdc49b852d0e764344a19942f169600d44098b2b15b5) (ReplayFast.packedGroup 6 0xf6c43781b3248a215c19186d304520a1c246807184fe01c2143c6f723c63c3a13fc667125506ce2bd90ab11da19a20d7c6c125fd01c65a68b4115f201c44c4419d84020cd2051c1070cd101c638483450d92159c0ce405d839a0074146867d13a500e602e8071035e112c01c80a3029600cc0d9812903df1bd40f741b3807205a403880a3047a052c02e81af088e1134320863f048e0054085873d0dfe1cb42bd82870802218c890873101fa0a22051c0710072028c0a7831904fe01740d78447089618fc123811b02421f140d9892109a20bbc262841b0a1e218c387873c85df048408d938d14aa421443741b3a7ce13141ee8a551381028e13f80a3074e0bbc0d993370ed106ce01c827f00e2017431f833520da08040d989210dea42f439e42ef84fe01740d7844b00e20bbc19a820103de06cc366892085df0c6413f805d035e112c03880390c72190431f824706ce247c0f785290d9a24840de85df27ce0f841ee82ef09890e9e13f805d035e112c03881cd0fe20cd40de8921074e1b340f743a78072044c0518724863306bc01c805d0c8218fc143873c85df02ec44242e38af211b2143c4470af619cc33b886909a2218a13fc6fd00e106be03886fd00ba18fc39e805d0c8215ec01c81af00e2028c12386f50dfe470485e892104fe15443988285037a417c0a3810b063109fe2bd81690ade044c230854f08924a3c392814b028e417c03741af807201c402e86390c7e028c123856f02d2010c65c92ff20da166436182f70a02437433d86fd0af61bfc19781df089e42d43b440718072017431f84330146094412381af04fe0a1c65c8070850f0a1c114ce5d1e4e351477b82291f5d0a1e1438cef1c7e3a2407783a103e2000c82882a2850f0af478b8d371dde3e14114c229185909fe02e863f0e7a017401c81690c721904123857b10da09fc6fa86f309da1c3c43487310e5e4ef414482850cbe472c08f804f027e417a13fc05d0c8218e401c81af10da112c08980a3251e213c39241af8de2017431f80390c8210cc051824700e21edc568873d238242f4490870d035e16543ff8029074e06fe7d882bd1f0d06be39e857b10a205a439884ec80e305a408992ff20da1b0c360873d008615ec22781ef0e4a4074171403980ba18e4320863f01461cf42bd80390dfa1bc46a985870086112c22381af09da46448438070835f21b438787310cbe0aca038c56f0cd205bca2488492322059c2cc8607070e06bc9c0806d151900e602e86410c7218fc39e886d0af6028c01c81bf1bea1bcc0ad93bd279a166435e91e117e613b4225844705de01c409c838706224564997872504fe1da425b8287057e07c47294287850e396a25bc2d503ce0b247b6407182ca1bcc18c821702a2168c03887690fc636ca18cc669027e002c02387c485df42bc28d866921722124a06914f00dd06fe2b7873d0af6354c2c3884f276a1c0c02184470a0e06fc39883872322156a0dfcd53008615ec0df86c30e72156c8c8831922b209fc3b4872505de0b541708fb885df12dc16c82ef1d2512de5f78e37050f35e40bb85ce837f1ba4159403980ba190431c863f0e7a21b405182470dea1bfc9da8039070e06fc25b828528960a1a25bc2f7037a42f44904287870e15ec14286770cf2470417c851b281a01ba0dfc05d00720cbc37a93b5014612dc17b81df0ed100e602e863f0dfe1bd432086390e7a21b42bd8247050e1cbc33986770cf247042689191089e13b40df827f24ce4ebc0fb81b10072106400f810f229d13b6226882a837f017431f873d0af61904143867309a21cbc37a91c12322113c33c86770dfe18e443684330146091c1588fc90ade005428d855b07c6111c1f281df037e33bc7158e891d1e3a0404685a7014906fe75281bf1bf50a1e02e863f0dea4ed437f86410c721cf4436857b0146091c2e98285050e1cc4037861309da12dc23780fd1b05184e30985df0a3624847e48a948c27142426885df1241174e02e856f0ba6154c0b745d380ba18fc39e856f0dfe1bd4320863910da15ec2e985170bba4184490886903ee2a5439c919110ee48042ad844f229e111c20c45d380ba15bc31f86ff0dea190431c873d10da15ec051851b1f9242f425b8921089606cc19a9083026a05bc01c816724a513b68c8910088f74624001406f840211ea02ec05d0d4601ba0dfc2e11fcd01be276806f048e140483681be8a030bdc17a8284837f0174358805d00de06fc39d86bf014615920dfc4ed00de017431e80a3048e2454331870d16a60a2454c81bf0bba06cc9dc83351ff20ad49ed85310032043c82f853f0af2032c8a9937110b21ac45ea8bb705c230fa276c06f00ba18f42768501279a1afc29489150cca24dc3568cb91ce615b40de92cf0fe5150e3278bd48a0301bc02e80a30d62161c08682b709da091c02e86a301461ac42c3806f0a02150a2c3c5871b763a3c16c8e5c8b0f161c6fe82d71bd1161e16a82e11f6515963ed838b1fb637dc1708e768a87493c0868033003e1b0c268906d10c6024c1448307050d13b602e86ad00de0aa402e863d0146081435886a3034e24dc27693cd0d7e245465c8e730c9649ec0de800f259e43ba276c7030b1a14a4313876888d315b4158906d001e13b2037c05d0d6201ba1b3c367051110c6019927f1c49082e01993890296))))) (q (q (q (ReplayFast.packedGroup 6 0xe4135832f0dfe1cf42bd86ef027a0c6c0ebc1f520fd04f619886690c461bd437f902b00e209a439e86ef027604f4143828904fa0c6439a8759032e24f44a4851d03ad09f655b801d04f90a1e95588e90e72007c44c861124d65022135c06f00ba1bd412b826900722b32134c6cb0c49095e037805d00721cf4955826b23220acc134825684d71cf42bd86ef0dfe010c19882f905ea4f7c28d86111cbe19fc17184730aa9095e159825725d109a62b792e8834348ac616415ba4563fda066c2f7057101be0ad906d019a044c02e80390dfa1bd41348333029601bc0d089f704d60a1c56d8af716920a3c15586c91e3d0a1e14388fb28be2442143c0e5094a48fc7ac8a5b1a1e29ba135ca6912161fc491f80e483431bf4199814b00de00740d0826b02962b341c48be705cd09ae00e818d11ca22f41c488b7135609ac45d406f99e6041c23f806e84d3056c83680cd0226017418e80390c460a1c18382ef00ba0c7401c8623068a2624179897b12d226944b0826885e700e428e836512d60bcc4b143659312017419a81cd063a0d1414a837107460d941af896e86e3157c28e87af0f6217b43fe946109b646ec84789751d4a38d2183c34505de26244cf896712f226841af82950e120e8c87093ac85df00743a242878e560f140bf873484d31b249204229803a235a0f7c58523dd056e0ad805d066219a20adc0cd02260174198815b046e041c0cec47f0e49056e066805d066243dc36f832f0072134c085815b08fe1cf437e86ff0af641fc28d806f08024e220adc10b09a60cc48bf90f70dbe0cbc0838105271250cc90a40cd82d605a402e80cd0a52449c266873d0dea15ec434928f089e2f92066c05d0dfa166497f86dd25e6048c0b5816900ba00e412380cd2432112c27283b90e7a1c842bd8db50e5e1cc40ad81ef033a145c87685df060608a44308aff04d22f9c143892b122e122c492426986ba23941af89e509222aba114c58f094e138c28180ef073223c447d837111cd067629484cd20be46a40ce41efa886012c02387c682b7047c0938123099a041c1778f390b1e0cbc56640cda5e607bc02ec0cd02b6048c02e866882b714a40ad902a80bb0354066856d0a52449c266873d0db615ec01c824702d2049c08f8be5207e201c1778229060e13b4225872f0e1e21a494786f1070a03f41348889003a4c9c4d5805d13710e169d780ff110a012402585de84d303342b6873d0af605a45f284cd207e0c1c225928f0de2047c27690090a52449c434870f0e621cbc25780d5100e049c1778229086600e412380fd1112478c134885d04fe095491d4269819a4a3c3788529099a135439e86db0af61c8401c824706460bac42f812b07ba09a40f189b114ce292452d8b0f14c509a61de884d0056000c3a9874f0f721ea41db85a91ca639e47168e91067609a41c243dd94da26221dec847258d0c1e40385290db615ec0838105008a2214712842b223e36d419f870f0e2e1c0a177c47f068622a40824229819a15b439e857b02d22f9426a822905de112c19f858c85df03342b6873d0af605a45f28433023e135494786f10c960bbc71e8e4119c616a4015884b00050bbe15e8f191e2a07ac3de422988663c9c71b8d210896000c79288e10ea5075e1af896b0eba25a2066c22900862164066873d0db600e40eb82ef25d20adc1598015003204ec18383a788fe0d9e392877506330074187817f022e2cfa187c985131625dc6878986860f19a42c3810501a650cc13e801d034a068c9bf849516410bbe066822910b200e40eb86690e7a19042b7910128920bbc2258107020a01143d342ef8b3246442ab884921720d0c94d830705de181c44981fc85df07fc6d9876884ff07a431381ed1c6d095e021838905664a6c38790dc83af14c484381d702a908a6066873d0072091c6a984111bea1bc437986bd25d2095c334824700721cf40668d531bea1bc437984110d7a1664974822904ae15bc36d857b04fe0bbc10281ff112641a486e830f148d0bbe2bd8aa3215614cc18687371b661da423f90ed068509fe6a98df517e600e41c4924510ae1b941918acd0ed22a947d18d411cb61a6c10f42578ade421c00b8bf30db60e249228857159a1ce48f18257052508a6066841125d2354c35e86f30de216fc6fa8bf30e7a1b6c01c824704522d648868b7123c60a4c1c48857159a1ce412bc7690eb61e1434d82568453104497486db1aa637d42bd856f02de19a485683bd010e2262066c039048e0334114804310a108a61238039019a05ac0b4873d0db615ec81f827f0a5a1c0c2dc8c650be6226c114851321ee45fc54a886721a619a213fc2470072033413f853102260a263a1872504fb1d6413e42878316265213fc73d0af605a40b5903f0db61c0c2dc8c65045243dc8bf827f25fe41b436188670b324374019860725360c3c0fe427f8e7a15ec81f86db0e0631942dc90bd0a261c5c2eb917903ae3eec39890dd09da0d0c7608768845316e439e857b023606cc21588630e6221a4804908b03ae45e20d9c12110de504c45540cd82d605a439e86db0af6188c6fa85bf0de21bcc42c93bd0d7a41042cc844f21ba218c2768433085606cc066821710dd033608990f707c6146c08581290066081408381c7019a36cc072890b11b2237446a851d05e506ce36d84150a2e) (q (ReplayFast.packedGroup 6 0x41411e804503de1bfc14792c5110a0e3403780891a260a9e3bf8d5c851f052c0f385ab251e45fc90b820b00020a1c82c80311ac5082e0fb907e83df1cec02e409d8142079c06a81bf0b5601c402e863f0d0e00e4123802923de0a9c3b88755013a022404686b1150604140228399110a4b1435181090b56079c8f787730fda1a1c49b86ff043e179c82c81ef0b8a3c0c17e839083d341640f741bf836e02842d5824715a21ffc3db81e7005247bc04687710eaa31a40db82470f6e2b443ff808d014216ac0f391ef0ed640d41fa807100ba00e42d581e723de1dcc3f685e10c7a18fc34389370e06213c884821f0bce14a441e85c5269643dc0f78205038d06de05085e100e2017431f86870072091c30d81e904161ac435186f50de606fc17980d5058e0a3c0db8ffb02464912163c05d0c7e186c2d585e10d0e00e416383410b8a17742f387ef082a202c042876d23de31521a0c915038e1b3487b42c780720b1c091879e836f091c02e868700e218fc30d81e90d461bd405086b1037e0bcc06a86f30e76082c2f08039051e0d040db838e8683017401c812d1f390a3e102803300ba18fc30d9139151210541ec850f122a1b3414742f385e60af47d68d431dea2e6479242f39e2a3e0c69a8b991dd906fe2d5818f0ee61fb42f585e707d2171c0df42a5990e0fd2105c1e900ba01c431f861b014216ac34382470002179c10590590b9207be35886a31daa341c1838ed0835738948ed8818800316ac404880b20961db40c791ef1fee07bc6808d15000217240d5428f9bea4ef48bf86bd236a218a105c6870bce17ac2e385c91d663aac35283e91d5907be0c791ef1a4d07a602e893700e218fc30d8df50142178401c8247039a079c0ea81e91d5636cc3f88a591d3633e437c814b0066023419a881f041601f40ef80d523e507a60f381cd03d21be483f8b8f05fa47d460541e9839a178491b8831051e0c52050c07100ba00e405082ef054a07341798df503de48dc147831503d232a40f18c96862b18fc30d863d0c6e00cc83c85990bba4ef48fb857123b61ac420a41ef83de1be483f42f3839a0bcc1a082cb1eda308460f8f1920fe079418a8ca0868307346208f611f72310c0f2907f19820c56019804923ed0a96177805d054a0c5416583410d623fb21a0c2ef054a0c541658d6f1ec2091c786805d0d0e03cc5cc86a31fe50c5615282ef00ba091c7c78d391e323bc42da8029011a3fdc3b5903507ea1a8c7c642f3857a0b5c7c742a585de01c402e863f048e186c37a82f3057a34e47c08f191de20a94046818f0d4a1dac9bb8f8c85e73ca47d58d471df2063c04683070ed63ebc81a86a507ea3eda152cf851a723e041838f18851f014c02482050502417c82386bb12290a0600a800b09c214c409441ef8af6495c8fa8c38814b42f43629369071a1c0418a40a180ba1ab4147807100ba18fc12380a11e3234ac77282cb057a3d84794861b1e9a16dc21c881500ba18fc30d8f4d1a56091c772808d181e30340e687f102960cd449b86f9103e4e241f280a481430a3c038805d0c7e091c0f78beb17da3aec6818e9f05960af401480f3011a3b5c761861b1d9e16dc21c8307014207343f8875302961ee419a83b5126e1be440f83e5271107be147807100ba18f431f8687048e073c17980f3060e0a0412982a50f161e1c3b7903503dd0a0677882cb05010c1e079843908f6063a179c1cf00e2017431f82471a7234641658d6f0c3635848b8876b153e1a8c6b6428f80ba0bbc14786b11acd0bbe356805c851f0174311828f255e3d52147c05d048e0bbc0e7828e85df01743588ed2851f1a1c35886a31e1247fc7f5425987d20962143c5ab1fee1dcc3f685e70bd617241f48d0084b316a49b9407180ba1ac4038412d9ff61cec1c6407180ba24dc03886c70c7e00e41238623068a0a1c096825913d628244ff87090ac61c7441b87e1051e421c334893f020e04142078045140615b429490c710465052147c9eb13b21cec34c8a0a84b3188c363812d068a060c0bf8259120e260455c8af116624d9484381630e1229943b08ad684b31b1c31183450ac20a3c8438389159a1cec3ad825915f62d3c54d8ade84b31b1c311834526561c74416879d214209641718a4515f90b8e1a2909684b30964556428f8ac205fc1a2866912ee49744b2810502c61c241bb80a90e3a20b406890a102f213f439d9111131904b61a28a0505d22bdc5a48d990ad2058c384871d105a03443ce834105562b6c8438669130e0414096917c850f1cec00e838d050e272c2888258850f0e3400e8287051e09644e8428f850e0e3400e8623051e421c37a8259113e272212cc75b0d461bd45f987bf04b23df2147c18b071a0a1c3ad801d0d8e0d14334894f127225344a18107020a08bc38592b912761d9c14686f5128a24d493280bd027623e2143cacd18060de41af908728b625b2073c0e701ba312a13ec0e30d1503e666880f9269108a611488b684af14fc28d413d831604f44c78489132d04f62498483132101c602e80390e760e34134806f8a2217641bc835f003a275202ec0390c46017403782570e7a1bf437f86f5205604f439b826b07120cc4197807123c619f492e87350e860c648f286930d361b247f9426b937e07d60fa8dcb059637620fac2c9178904f602e825700de) (ReplayFast.packedGroup 6 0x39c0708c5e81f309f407c41b98122006c4098c80836f1ae466d40e181c250620d0c0ff0cd104ee36f884e81e703cc13b8273062103ce22291df10c50296195832713ee2622050c0a105ae0af461240a197c20b045e340718ffe01c204ecc3105962f2a047cbd118360af461340398eb62a82013c02700723cac78d82bf1ba900e601c805d057e375c3448dd280bb3ca43448f2c80733c743448f18804f009c34686971c023e3415f8fb6804f3ed401382bf1bfe1a4470140279f161a447c840078d1a1a5c7854001813a017431b800700021afc052873b0e26245442c85291bea0bbc31f8039048e15b4739864b00de005400c813b24a24a445f180d3175a2fe45da8ba917a230e4605808f01b6009c0d0409d800e32e40004021865e3dca000c2ef000e000401083331515008600081cd014a0bbc003805d0c7a18fc31b86870072091c49b873b00de00840ff82051556418c9eb86b10d46141c29491ed0ebe2454157871b0cd206dc2c38bef01aa23e4044809d17fe373a04ec0a1054d008601c805d014a1cec0378001039a0bbc003863f0d0e091c197906d27ae11a41008231005e06dc01082c7013a1ac42b2409d813a02860798b99014106de6e48f0505c2389a050cfd7060e39f204ecd59050e33aa046c333109d00860dc8f4280030294003805d0c7a18dc351800110da023439c400180ba24dc05282ef000e18f431f803900de000415c82f71516442404e8fe1001f003c0f881eb1c75003e72d81e71e45000601c806f00ba1a8c35880a505de1a1c12380011e023d0c7ec8ecb1cf235647ef81cf10a9000601c806f00ba24dc35186b1014a0bbc003863f0d0e091c0dc81b70142213c198921f20da0ac42b2800f26f600bc01085ab000207040f44021804233aa0e0c21f050d06e66928e3b043e3aa2050c03900de017435186b1014a18f431f8687048e06dc04e83e50bd6202c050876d185a344c0fc8cfe813b02742948bcf251d06de0ed90e8813b0274273876907ee124c00e8a64814b07bc052419394b629bca2f8a6881d745ec99e8231202d020e1f28082814b00e41c6409d868a29cc53b8a79256e2552046c5450d865122038cce5058233da003c05d011a091c01c805d013a06dc00380eb032601c431e8637039a029431381b90066012491c831523ee20a20dccc7703e231ba052c1cd244e48d45d384d100aa014c48e80a50502466a0c9c6870af615e45ce9237177a1a145ee88550d622f52075c1b7013a00e407581930af6495c8fa8bd081d7001c0db809d00e20174343824709a2042411e8b871736245407585db0bae2f6c2c58b9883271bd40c941959d0a0fb463c4193800e06dc04e807100ba18f431f86870072091c35886ad0d461bfc105907f039a0ccc19781b9039617142ee942f107a064c7448cf11c5a21547484193832600847158e8d10d631d20c9ccf719ea33b46728ce10b4e1adc30783a5032a1faa010c25901e638a48f88e84800f06dc04e807100ba18fc3438039048e2f045e18ce31c3e38d40c986b10d5a1a8c71f8e411c8a171c30781c1038a391c2d386b70dfe082c83f8c6d039a0fbc07687eb0bce001c407874d0041071602e863f00e2027467186b11c7e1ab472086a31c8a1bd40e0cad10c3638f401584390bc906de02e86ad038206dc6d941c1813a07046788e4101de091c716805d0d0e2e643518e90836f02740e08e171c82091c716825300e233c4729805d007207343f881b70066052c0e2833b1cf20bfc49b8bd917ae1ac437a8f391d123a4c1f28f571d0616cc9b941c59562258c0c58ab28383070404e803903de0e3403781c3a38638420e0c05d011b027439d805d0d0e00e4123838d00de38ec7138ceb0d460234077877f1cf906fe4348738836f07346d987f102960cd2050c7ed0f1a028470d8e311d1a33d412985888143028470a8e0710aa337a050c7ed0f1a202481a904b04ce097c67085891c55027602e80390142178404e826f036e1fc410081bf04521cec1c785cb17cd06fe04e8669066206fa0dbc1bf0072095414781b70662070a0dbc28f037e01c412a814f028e09bc04e81b701420174027805501ca071418281c126d21b1448a41c580ba1a1c01c81c50e7617141c7837f04521fbc0f38c90851f06fc199825584de06fc0db80a100e20174343803904aa06e40e685ab065e072c2e287ef0bce202c3b691ef051d06e631e863700aa014c87b81b9122a2a542a5857084ab09bc0db80a10bc201c402e863d0c7e095402a90f7251e14a441e86b10839095602e81bf0e0a09bc04e81b701421a1c01c82472436071c2e287ef04aa0a9464e82cb19150a9601c81e7285509be04e81bf00e200cc0a5826f037e01c40a58033013a028402e8687048e0bcc0f382fd05960b1c15285c9043e34f4686860f03f21d8c1f2912919910a9675e8e9d054a33ea17ec0a105e601c40db805d0c7a18fc34382470d460bf47508d091db20a9604682a518590bf60f385ab05fa063c8f78d651a3a20f41f281f885fb172492d42f3836e02842d58247058e0bf41658ee91a623d941798eb485fb16ac7518f1d1a3e3b6c179c1d5153e1dac8f742c78d46017204ec09d036e017401c873b071a01bc7668f48851f31641658c4c813b01c404e80a103ce03540df81b700ba18fc3438039048e1ac43518a8309c6))) (q (q (ReplayFast.packedGroup 6 0x24441b888fb121a1c241778668814b4eac1e24097812e19a404b81570b760ca4000824b022616f4052928f0bfa0a22052c5910d6617e42fd8107020a389405f9044812f055c04b811b024216ec90f80190dfa2b4404e885106520004125816b0df61bb42ff85f70bfa42340d9873d003608341fb810501fe2eec398872f08fe476ca1f8769159a3df47b48bfd0d1a029204bc157024216ec90f80190dfa2b4403880ef013a21441948001049605ac2de86fb0dda17fc2fb85fd275222ac7bb8a4f02b2025c106822901920fcc14941578b76006437e8d52821f40444a4402f930e00744a440198652010c00080190e761bf437686fb0af61bc40ab810f22f2146c121824b034205a4129918f0376161c33480d5020e4764201802f08220a2416a841a834300041258169231e06ec0d04169808615ec086816902d640242ad932f0889094e02883ff08de0f8a121c3290df600640ab86fd0de20acc83686c3231e06ec1ee83890002092c13b81a083c72bdc5a48f47167d043e0878fc9061240249ef41578df61bf419480190dda1cdc397815703761bc48c78001046241ac0d041bb82aa04e47e441a18cd20e9c0824157808600042bd906d02d6218c11883f7088a41ac0d98275151a00cc0d0413d8ade18ea051c32b064e0c3a042c5a302dd006617d83290e7a1bc437d86ed0dfa180c3598601010a463c00c859d041e0acc15b838d002a195c7dd40858652094c0218113021a41b40b5813d041a021490f886f0366048412181bb0a9245045dc812f09ce06340c940858146389404280bf020904f61fa844510c50066156873d0de21bf4359860106a21a9c12980430b0e055c1fa8445043641142ad801908f215bc15890870279055e39e86030dfa1bec37881571f92055415e415782ae0ab439e83290de21bec37686fd0c061acc35385f70c02078c1068587231e17bc28982af0486041c9e593c90279090e43c900482af1cf437d86fd0c061804334908702ad078e2c3918f065212b41e381e30cd2103c0abc2b11f92055a0f1c02f01aa030c208841b05ae0b546ec8d731c0a33740f182428837106c7de8d491f7e16c421d441b8b6a0b842d08ded0876335a208c02f083610446738e631cc216b421d441b99ee3a6474b8e870b5e10ea208c02f05b233546dc8dbd1b7e16cc21d440fa10e4b74334435182ce05a48c8907d1526421c10d85870cd2519c09e42fb855a08c2097c12f05f6248c48d835081f703ec07a8cbe87ef409412543f3853a0fcc65381e50b290fd61c6806f17a2309c16b8c3a87c316648bc92ff10a10c261848fc887bb1ce49ef86e0814304e4a1f409d8142027460c43c5898e0b7c2cd43bf8ade115a1dec529099a4a3c8c78127023e1f148c280df020a22142d18407041a03149d784be870b18741c241a5931224ac0d2818b140d0ede0488230876b04a4a1d87c6874b09cc07f80e5060a007417e419d822619a43e28107023e06721d1c813063504f61d1801d027a284c50f848106150e8e58e8391834627fa1c2c35b27be2b32124c249260e08ea02ac0051809014e02a80531d8a4bea1bfcd5d1ab21a246ad437b8dde141209bc13710dd0de657b818313d504de09b806508850b061608d2886e319a447888fb12220c5448685631fd223021b6c3050cd20db46f2890a86db0db447889131182244459588fa86db24443348139066242bc486811328be23ea1b2ca5525ae007a0fcd3c503f10d4609782fb1266242c687890285e70d441794341831a062c116433b830206344db431582f22442183c9d903062b6a182c12f12250bfe505829b14050bf609788d085f704bc49742f386ae4e9a173c2e7164a0d3457742e786a60d1c58242c7858e2f3411c823f17810a6e36487e4845b0614456822d0e0e0d4c177422d830a158c45e909f107e20bc0bc90a48333154c06f85a282f31b1c364836c825f0b9c1a2857505360664385812f06f6058c1ba88f70ac605fc457822d105a20dc06890a10ffa444439384fd09e213dc326817923a61f9c054845f08fe108423c88f2825f0a6c45e8199068a04bc8738375107e14dc41788ad119e08b61a2822d2355066645f829b11de0e0448082f3053623bc1738345152e20fc41793a30d8e1b240cc42f385ce062c47d429b85ce0a6c47d82f3031622c2179c29b05ce0d14480870705dd0a6e14d82e70e160d1417988c102fe0bbc45942f38e160b9c1a2801d031622b4177c331210e436c944429b92220074467422da2b61ca2111c11328bd0886110829b053e2d02110ca6905422a02084c10904462e941108ba0844708b41118c06858f0b1c5e6407180e21ffc67342c7974208cc5cd42c19e6a08fc71f42bf846633b215ec38b0fb641b41918bee8573404c43742a78c2e41d2152c0df00f90a3e0b691670066168a0fcc56f03f10a1e24190fa850310b4266852720ca4a4437183bf0be22a2213ec65b1d2909be2c886d0804317d4010426789022efa12fc07726b9096612e891884ab0ca400042538d864b0a062c0c51791091e35490188463342c125421f95860002105c2fb22d101ae035805f03f3168c0b941f18296501a0f7c1cd233507a618f878e81b703d423280db08810716383835327a5070631f845281f332ec6908d8b01ba3c9a064c517026e032423b40e7808a006a070c0f920ee) (ReplayFast.packedGroup 6 0x2bdc0588fe906622b6a02cc8370ffa01fc925816702ca11fc43c810680130ca400080730a6200b400c873d13ee03bc364856700121bd4846812f0b4602c40688059015301dc86190d9221a02a202cc05915de1fdc6d885ed15e244148bb40d19a1e517c089889721864dfa058c5670d920d145028af70e123fa456d8139210e436408987dd1641002601689f701de159c36483290a6201cc00c813b027e03442b386c9068a002403b8b9700b617b484a87f71066492c8d593a080b745dc95f8113075e4c42004c5670d9200041a280590fee20bc8d5800913d5016628e908f249646ec58d877d068500262b386c901aa1c6429a91ab0a7218a4577887f10fa296c578849f211e178c3be87f50fee1fe46b78af30f9e17b43e1800321ca44748bb875300b601640588115001103be0398895005a00641a28b3f14062bd42b1870901de2c7c84787f50fee1e7441787190d8e04ec56c938705c504662b78119220103be0168073112a2bd43848b3f0ac6280c00c834500ee2e5c8028b3515b24e1c2468fe905c61b1c3ce813f105a29a40cb94348153051c8d1861b209101fe41b87e1105a42843649177257e044c8439101100a48b403f90cd164e36c4599407f95aa36c456b407380e6281401680a900fe00640778155167e054c56d8123099a15ec2988af71fd215a41748217240e168c8634155805a01cc054807f0e76006407786f512561b6c2bd8a050a620d1426484d50ace49c410f8155027240142e18af702c6456c416883722961f8421083bf0eee0ba47ff8a9d06162c8403d90f10f2a30420aac02d00e602a42b380d1940a034456d40ef8152281409d921f15b62cfc2b380d19fd22bda054c6c70d924a1203fc02d00e62d2c502807f02722b6c5958af680ff01cc5a58a05005a14c41a2807f15b6433441f882f05362cfc90f81230dea055203fcb4b0e0e0d14198908721b6044c59f910b053613c441690a1263e4442039c02d00e61b1c364815680e700b42b1807300fe1cec4fb93a5015203bc06887f681df423c0c1890481a301fc39d802d00e627dc9d280a90ac60d1441791ab289d02a62b1834513fa067c8478a030fee487c41786c7235627aa03fc073005a158c1a2830500fe487c36380a913fa282c250928d23a901fe1828183068a27f417f84a1201e4752039c02d0a6200641a280d101de23044ec813906621b7c802806700e606cc39e81a1024615b46ed934f050219ac03f89ff2816150a0d9c073005a15ec39d8325094a067c50181230ada4d3c33540ef81a200b4298801905d60dc4077873d0ac60d1450581a1243e1b1c844882d2142439c4f541a194060bfc36488370ffa1f8492592bf091e0ebc5448a0081df034439d802d064a0bac1b884a5033e0684194800114064b6490f81230dea39cc4f582ab1ede06dc0778f1a83434d3c501419f9a1e27aa068c0d105d60682068c531003203440c1913d06da23c42b7934f0af61cec36d813902760cc4802908724e2170c15c821f12b903460d0802d00320d1409d86c701521cec4fb853b0c5214d441b87fd2496054c17240a983060c12016d41701522d3c0168a09068a440c8438a6f03822b7a054cb4900321cec4fb94170152123424f8b3b172e2c92054c02d282e421c56f910314de0c8444a8b4314122d241a2924b0fea03443cb879d15f60dcc1558e57067a0bb40548265040e067ca128ac0805b282400c81b30e7627dca0b8b4902462d0c28e81210236044c0168b3123762a3c3fa8b250f9e01dc5cb8b3b256a1f14560402da21a2d240918b430abe048408d8113164a450c8478b3b0fea1fdc3e785ed1ad245dc56086c7005a41220d9ca0900320d1439e8b4f282e06cc56f81bb027e29bc0e0c32115362bea0ddc12316862d24363845d086636c430d90ff164906ce0918b43282e2d2409c813b06621b1c86c845d1b622c920a9c139099a048c2b68ddb21b614ac44e92731ee20cb40a9804b249106860c18370832f01dc12f84b920c22e520b7cca9106231ba0b4d07d043504ee198813a82b3371475d82cd1dad055e90f82e4827f01d41bd808c81f703ec09f8f930592381209fc2e10596378207dce971b7a0b3472a40f38d223f8a052c03f13d502760cb8a02812f139c2f4895f1361023e91189ae80e315ec5f4838b011d00e63ed838b0071006637e80fb065201c404b80190de21bec3768d5310a202740ab80f3014a1cf435986010356041a079c15700321bf4378809d10a20ca400080710496354c37686fb01f617cc1f081ab021603fc079804d027d029685e809d1aa621a4052851282af006437e86f1013a354c04b83290bea180c39e90bd10d2029438b40fb8dfa006437d80fb02d61bc46a940fb80e204bc07d8329012e000484685a302de21bc0ab814500ea092c1db820d020a11fc35987691ae21bc491b83e082af0ca4038812f0b4605bc4378001076e03fa097c121176503ee2b688a10a56208c96540718de21bf403840c98b5e10f4319902f000501c600c80fb217a15ec04b80710be6226c28980c906520064052c00110a2092c310886280e300646a98669243e03ec39d801900e20ca4000816b02424fdc05240fb8cd20ca439e86030c021acc3768019243e032409093f710a2027456881c1275203ec09740c98032354a038c019068a2b4403880ef0742)) (q (ReplayFast.packedGroup 6 0x6423f86b5005a092a01fc329000206941b3847f0752043a017c7430e8d003e0078009012e19a400c802f066a1bbc37f83290002092c01f811302d6014c02c8705060651c4080873d0d6a12d423f84bd23f61c9407f8049104901662228a590fe208f40d5886323be187c082821b080e46dc8bf4053819a010c17c8a5901de1fc201fc0090032003c01786ff066a025c01f805900ba010c17a805300de470c0f38ea880df3b2c0e78f4280bb07d40f381cf02b101662cf81d6807f002419480010032003c01786ff066a025c097803f071a1cdc17a873b04d607ec07d81a503b61a34748403f80320024007802f0dfe04bc8158097007e010c02981c31cf1014e00483292556167c000824b00de0e1439d8058807f09ac0fd826904b6076c1cc81191d2604b44e6402f8652025c6d9866901aa00041258cf328e2014c02e813d01460cac39a8743005e25944c582d90afa00fa02ecfb900ba20a4294812d23ca2cfa02ec8d30e69014e0008db3003a0c9c13f8052801f002404b866901aa006437a8db3001e0074193827f05320004125947100a7014c14680a880a73ca47958c8d1a423cb402e860b20f61694064821b1e4e3c9420388da801f0024363800f005e25944c5893f0ac60ca401fc3450002092c4bb820706ee1c240b19362801f002437a809700320cac09f8a05065200040f1803f0de61bac2668db3246e092c42b8053038e07bc2cb830d208a003c97c413f812e0cac3638669068a49740bf8563065200044f591ab106e1ff499c847f083e04140d283b70d6a1a0c125412d8d9204b44c5413d91a60c8a097c0cd17622ebc83f412d803a05fc0f14119939e007455d40ef81be03ba02cc1a50ade15b4373810f01461c9418c87350eb202744a4894d022a0162087c10f003a0e4424c81e3130d043e3ac810e807f366400e803f06be274208ad213127d04062bd8283235241fc87b855124364f7a077c16b0e364e2432890b481531f544e8409987220ba400e818b128502363068eca80e71424268856a80b710bc23a892a80b314742b183450b02343c40089630f664d1a00bc7332085002600b8008805b1aac9f74017803a006400b802d0e7a0c94039805b1476157c0469103210e26ec02c924b211e123450b8b971459016600e89e7068a0162046c01d254a28ea02dc0730a620074364808d00b602a40778837013103be3fe87e124964afc2658317075e209a04cc01d22b60262054c6c9003a0d1405487f7105e456c4d489ee815314740c691bb2279016e3648531015203bc03b839700b650bc2f6847f0fee492a077c51d0ace1b2426a80ef0fee17b441792bf22b610a2077d08f23762832054c56f2202155c194800108aa04f423f83af11d6492a046c5670d9201cc00e80a9106e20d441c87e1103a1ecc0468a130a3e2a7426c82e9075e095409e408d803a023484389e2811b1b6c00e8345011a232c881807709ce4aac1cb829d2842097ca17835b143e11fc39c86290d39023600e82a127f20d744fa407389aa14c400e8113023601cc3648567011a02a441b87e111c6284c4fa81e913c604ec19891650c96404c7fd8ad301630e1c32b40a9a2b627d2046c01d0a3a5184a2f818d0bda42543fb8833249646ec9aa848d000227c445f877d13dd01ce00e8345147601cc50b808d066202a4951408d803a28ec1a289e7031a233c5cb80a9145a0ccc24689bb2496016640087b300b101ce51d855f0db6423c3fb88010bda1ecc8bb86c7027602344f389bb00b309f4a10402d803a005c26a853100321cec0168059022605ac08d812101de0bf40398a3b142e2a3c51184bb149e450443c886f0a9e1524080837b27b222aa039c3450d92159c039851d22ee3e942f68a1901621fdc10a91d7145d01ce364834500e503be00e834501de04ec363818d147601ce509851f1f4a28f202cc01d00e6016417e40ef803a03bc0c68a3c81df0074068885b031a278a068c18d147501ce00e908700fe02c40398a3b142e279c511851d0abe0da436a8493234a27e2058ca3d148228641be8a2480ff15bc8808557276101ce2b386c9003a0d1442d829b13c6276c41b87c10ffa27748eb821513bd00b639d801d002e00640168059100a0bf202cc01d031a421c51d8a3d10b6278a016c73b003a005c089897d05fa063451d8a3d13ea0d8c55a4017803a00b4192873d0032005c02c88951462158c039807f0d8e1bd40548a1123aa1fdc41790b313e501fe00c801d112a28c4039813b027e27844da829d016201fc8e940b1803a20043d980b080ff007403f80b1a7f20d744f9407f89e213cc00e87ad0f2e3ff44f94073893e12345088b97144d016601688c90e7a15ec29884cd243e048c2b687ab042e208c0424017803a005a016c01d005a005e51a8a3b243e048c2b686f5002e4a9201cc001049500b6016873b00720cc402c40399192487c09186f51ce600e202cd0db119100b639d8019112a007451b87071462158c1a2832913e625f45088523005a0ccc19889b513c207841ba883b139e0574244849328ce046450d402d803a14c44f9908d005a0e2c4f0889f1ce62a2a016c001027601fc8434009803214c40168073112a0ca400080090e7601645a28a0315ea2cac56c813b0662421c846807f997221bc125820d0259016699583450d92159c38c8059140a) (ReplayFast.packedGroup 6 0x6ec0f3825485f30834097406f94d629bc5328a6914b601bc2498d0e85eb4a9449642f183fe09d409742efa0da026205cc0b9164101be0378b1f15de2c94a2f8b2085db2bd41a68b4285d31ab405142e394ae294c0c289ac85b33d0c64883ed1e7d00fe085803e85af15142ac817285ab048408d80c514aa4b5c4374143828641ca017c59127e90006000802e859b00045ab4021800200820bac00102e90926000824882130004084428f80020a3a122c001048901ae000806a859300045d542c780024ac2160c00115d10af6000850c849f000412742bb80020f0215cc0010e210ade00088b8856700049a642b180022e4a157c0010ef50ab60008b8282e300040b8429d80022df214cc00128090a4e0008d1a83e300040f840a78002029a06cc00101b10936000824c851b00043184289800226f2141c00117190a0600090b0844f0004113409f8002027a13fc00128590906000824084fb00041ca426b80023542134c00111010996000901e84bf000467e42558002383a129c0011d8d092e0008fd0848700047e2423d80023f1a11dc0011a9508de0008d4c846700047cb422980023f0210fc0011e6508660008d9e842f00047e7421580023f4a108c0011aa9081e0008da083f7000473841f9800233a20fac0011cd107be0008e6683d3000463841e580023dd20f1c001180d07860008c0883b700047e141d7800237ca0b9c00102e5073e0008cac839700047e641c780023cda0e1c0011f3507060008f3c8377000475341b780023cd20dac0011a9d06ce0008c508357000473541a1800232c20cfc0011b0d06760008f98832f0004691416f8002323a0b6c0011af505ae0008ccc82d30004630415b8002328a0acc0011f29055e0008d8c82ab0d5c1a58b16827f000440b8b46804f000401382ba827b10ac9904135811e0c9c195944c811f29c4530808e826304d400f412f80021cfa096c00122cd046600081f88223185c324410f8002471479b81cf1cd904060008de481f70004a2840f3830a062c192898881df00041a986c91fa1033600080cd2001009e000873f0c2e16fc324856f15860b1c5d1873b004d033600082c1046608e467740738a1601ca064caf726c22bc205cd37913f90046000873b0fb602e45048b4f1692497c56f8afb0262439c36a8163107e2104a0b85ed0f360044155837516860bc428e855f22b902e639d80b9162e2bac51d9055170902e6000873b07161f6c0c2805d254a27e44f385310022509c18f90b1146a30d46198f951ce64f940b88fc920da135c3778f570ade4c1205bc001057502a6000862a8147000411d4099800205b200bc033002d025e0f28c7d1c19025613f816e8127127424d892a811b022c03f408784c205dc1cc89cc80ff00a40ad4071812a05a202cc0bf008a2e2c9cd403f825208dc01b9116807309cc118402f9e6a370c79d402784324bbc4d19070804305b49dd8172803b09d490d40198b26166430340178a524faa007c5732666108c29e400986264ea2003c0b7000a02e2001c7370d01000600483290cd20004007801900721cf40d286db003a4e0c3be834306ce14a427483c3000644049da8899005e224c37a8027036a4e1407f400380120ca401c8669001e00749c180010efa0d0c1b3873d0db60064001832f00b232e427281b5173e2212001c009065200e4334800f003a4e0c000877d06860d9c08f84cd0ade1cf436d857b034a0064001806111f244bc215895d0f8e218c19f865d0e620ef45668f4500421a5c3468fde800700740048329007219a4007938300021df41a183670a5213a426684330e7a1b6c2bd81a501aa006407f819d07122b3491787c7002e01441bf8f4500061d3c81a802107c61a5c2cb904520be0234003402181e63f7200ec0390e7a1b6c2bd8009034a19a40078019004213342b68529003a01e480d912b01fe021c2d190c7110a024c43188690e5e0f541ec912d230100860878366803b002400e8039034a0264314873d0db615ec19486690002003c00c807100fe4a3c37a811f024e092c0ff8205004201241da85dd007d01fe19f83bd00b20e24566906d1fca39ec1658f7a80e315b4007801900fd00e600483290cd200040078019223200e401686b5172211fc1b3856d00e201fe8c792770d9e1bd48f6407180120ca400c80010cd2003c39d8039005a1ad423f83670a5213345c891d12506446403891b7237e20f43ed838b20da4c044318c3b17a20b2c60d407180120ca400c80010cd2003c39d8039005a1ad423f8367023e15b42668cb90dea1b341028021258623e403883f6803b497c00e805c80df2c7c08b897e80bb50a451d402f805e4f3202cc529278d014e2bc928a807f221410681ca804308140ff804922b2008401f917f24e2086a01fc6cd0d9e22141088512805f0444863400f801e002400c8669012e00fc089802f023e049c8c287c5020a014c39e8661086248748ed804b1b66296437787c680a70024334803f022600bc093800f023e1f142668329000215ec36d852901be2214106824a807f002402986f5001e006402c873d034a0ca401f80010ada1b344519449004d016602986f300121bd400780190e7619a403f80970652000402c847f097a0d9c2b687f304960e946d94059820a1ad47048db280a700248c7803f06ce002433483290002)))) (q (q (q (ReplayFast.packedGroup 6 0xb400c8099004e002401f8113009e43e425e810500a209f4017402d804e0024097803f00320264016804f21f2180425e81050d6a408c1398db2809f00640048269008a02c2013c009025e026400c803300be046c00d80b1004d00be0c98a6a804f0064004805f051e01dc01f873d0db60044427802f18ca028a008c0a30b7e0702004c12f007e026400c803300b6013c08d8145029a039c00880270e7a15ec0cc8173025a15049d4800928660a6407c83ab045a08cc1678e3e804f004400c803f009e016c116802705d2213a013c019013200cc097811b01ce0534091803f0c961bc40518db3004e012432b82c9003d004600c8099007e013c08d812300b61bac36d86df0db21cf415a82e5017200443ed838b060e0de43649196809f0264019809f002e013c0d786eb016d00fe00c8245013200cc0978335013e1b7c00b81f1009e018c01f801b0122042c0869433242a47ec13b83a2809f0a94021c54d05cd00fe122809f013200cc08280630802104c134803f04ae008200cc01901ca0264097809100e2030c063886f0cd1006600c80e505ae0264027811b0242053c0a3812f012247ec00d807104ee09ec4ad805b17ce08b40218059200a1b6c3ed40598e720c6c3ed4043a3f6082c021805880e3039409782130539013e334810701ca0b5c097804f20d62dac051806f8d621cf202ec05d24bd006600c80e500a304bc027c5cd04810066051812f0032039404c8051024e01bc0968559009d01be97493bd25fe02da028c12f01ca024400c809901fe221443780210a8a013e835804d96d61cf200cc01901ca04bc04880510016013c0268a8d20060c8a028c0e5025e024404c886f0cd24c4c051401984fa039404c8ae100b6041c028826900de2b8402d805104d2041c0728099025e0244038886f20a6091c051861718ca04b4883855900322dac9de808e80e32b8402d805104d2041c23f827d01ca0264089809110de02545378a6b12a629a43648655267101be25e84bb096a04bc04891fb0d660774437806e80a32b8402d80e50132002c00a804d00a202fc801812f00e2099207fc051001603940278013151a0bba028c00b013203940268051009e005418880ff00b62f9c5f487db20061b6c3e3812881ff0394027831104fa013400a800b230a2b348018311064632947918ebf03b221749a040978f8a19a2047c097011e0aea04bc097026a0aea04bd453012e093a072c0ff01c90ade3c1827301cb039402d42ab8b9207548cf429f8a0e204c9f940f3925603cc4fb425383160e420ddc3ed043d043e08781bb04a508ce02d8795053e060c192422d86764fb20e1c233033a0fa40e14171836e071c1f4821e80bb01740be8171134905e620c82cd00d505c60c2805c82bb250c0c2898082a712f4035405b80b60504334405b8cd205740a982f500b6232c47a9293125d016e334815d00b60bd4116818511a105760a9805b05ea05c42b1830f056e0b7c45e88bf02f20aac1ae87bb02ba04b216fc05b030a05c215bc05b061e1cec0b88101121614740c282f5119a22fc3bc88c4841303eca3041c181464bd409741718e76016c465815311ea0bd40bc88fd22e61c240b18fe90c1215743ca817106660ada034c06900d5054e0a9805b05ea232c3348353210e0cc4089812312160dbc49781c1070e09f20e0c05b02a619a4802908702460bd41a988cb0226242c1b7892f0e7624ac08d83310a6205e443a81c10276082402481190cae44f48b2862900d60b7c21f42098c962b4a0e0c6f10381054e02d818502a6016c10482f482a7016c17a8669030a421c0a981131216517c45f42098682234202dc8fb05ea0c34104805b121a026418a866884130dc447d830d121e0db417a890d0ac61b6c185856f118219a409c833106324034a1993950956239c268867504120eea18cc90d10a6026418ac123286d0c3639d836c86170db4186873b06150c363348315061a421c4784315921a044c3348123062a267448543178ada05ca17ac2f512210c4e1eb806a861f0d1c1a98900861b0bac1b8430b8a7613e4596430984f604ba0e8cfaf03a23b4a182c6b5146608c2181c12d0a8e154c2a6855901462d9409742ff8a5a396217ec07700d50bee28e882084cf099ca1e86891df90b9e29f817285531064035407b80f601aa111c427038b452403541a7834232dc19b81a681634b6c05140a18d0e1cf2035c06b016206140508a1681730e2c13e40b1964a071403589fd0172060c39d8905164e22540588707163e48c41118b1b05522b54843811305ce4f0a154c6c90ac643341c086d50e2a20fc55384372881088e2b7812d09764dd20e2c9fd00d6060c05c8905038a225456a8b1f0446421c3fb81130bda518459241c5964a01ac4fe81c515dd088e591806b163e492c430885326fe02c48a141c58ac6060c4828895163e1b247f440b182420262050c06b030a088a035cb0116be2c8450982fb16420d24509816306c201ac5b0817d132614c444a8b5b0ace1b247f487bb15c60aa4198929d1ff6028484680b080d7284c590936d16420bf448b836320aa2b8c198806b0a8e07145af42fd9642060450942fb8302245a0e2c1730132436c2ae8113038a2d6a035c06b2009088e11188c3031a284a111ca130446284444a82fa8447026411189ec85f7062c4a041bb821e) (ReplayFast.packedGroup 6 0xc6448f873d033215ec398844e80970c7c01a856d05f204fc00a801f0096011c10a8319062e15342b8431f825e085413b80e082070854081831b806a06c6097827301c1040e10a83191d5e04bc13981b1010a0124070c0e1020506c610a83191d5e0be400481b1110a21bc07141bf90da06fa18cc5c10b7a054218ac12f04730adc1184233859e0b746ce4215814608541198239089617040e042338466112c358822a86234aac02642f5929206044c34235856e04ba119c215041608cc11a82f5025d08d610a8235046608c61008008842f095c31e80a282cb155c0b28364801b003411842158146170422583cb02ea095a006c24704ae003499a40e381c60262000c21700021a6c3498214861f017c186c34d00b9047e0dd8268802b005408f8084812f025c072430b923e0662067c06100b5025e04b80ce860f08e4079430583a2144a0eec70303ba146a102c1cd0011056e0ad82050011056e637815b0de20b746554229805606a20e7c1cf07da08a217ec03303310a5e14b82a1069a2b0217dc3391989085e00081cb0d22085a049c0f3012612441d642f5a3f60392179c6ab08e20a72109d1810a3506ce3ed838b047608a421c81da82d3084c02d40dd836603740b442ef9892037462e40e3806e008206bc0e301ad0b9e24b84a116590b9603c805a85630ad480242ad8672017a0ddc1bb01be01aa132c347069a29ba11ec0df0105052e086814b04c9062e15680f282a318d435a80f280bf054402f818b04790a960ec80f2847b08f402f41598ace44da03bc86d00ed017e02f8150814b044c02b815880bf017c052413b8a4636c41d886c707f2178409d408181be146c04081e882fb03cc0ec817c80bf017c0c6837884fb126c104d24b0fee17b410440a5814a25da120c73b01e508f60bf89ea82a7054c07941598a621f32064c66f01e5017e06489eb02b2275c80280c913d605644eb817113e6054402f82b5023227bca318a8e819305440c280c881d302fc07240c981320484089817102a22bd411e824104fa2bc40648a8f10de03a40dd82a5034909f604c8113047a05c457a82b302a215bc096811904fa0a9623f926115f509f6549810308a218fc06083af01e62bcc24682a481930264089815115f6498423f80c9017a040a120c2f3003108f60b88af502a2017c15a8119151e2bc20acc159047a27e20acc35302b108f60c2815082b3056411e8171014908f60c6815082b30c7c0a88159030a27e20acc0a502a20bac120818504fa056473787db02a21cec07982d701322dac089867924c212344f8415982b21bd4364823c84fb05440c282eb07160e2439d8151031a03cc04c811324c2127c2468499056a27c415889ee848305440c289f282fb08e4189824082a327d40a8818115ed05460048af705ca05f44bd833300ea0544072827d026e02ec1c442e595ee029416fc32f0a6201d48a3417d82fa062c4fa42b18562030c08142cd899a016211fc1af062601aa0d2c06b254e08fa03ec0df00f903ce07981a485930c4c23b40d581aa511a040c0d501010afe06a84c0857703549f8429d81aa0a7203ec0d500f908ae06a84c281970354065410781aa08aa067c0d5019d016e083805a820b041402d42138426016a105c20b00b5054e0a9805a80f301e402d42b585fa016a158c4af00b50ab625a805a81fb03f402d406d80da016a061c0c300b50186030805a817f02fc02d40c18182016a02fc05f00b502f605e805a817702ec02d41998a9a0662075c5c101d500fe2a2803e854b157c17d413d8ade04f2143c561050d02061f28080853b0f94262425787ca0f1a129c3e50799091e1f283c880d710740354241882a01aa11fc41700d508e6258806a846b10140354233880e01aa116c3b900d5084e25c806a841712cc03541f1880201aa0f4c3fd00d507761fd806a83b31804035407980f201aa0e8c5f300d5071e206806a8387102c035406780ce01aa0ddc3db00d506e61ec806a835f14b403541338daa04ca0d0c6e30371066e15882ac83270d5400c4171912a016a0aeca31140a0d4c3e0873b1479053e302806a80eb01d402d40ed890e4b92071c0e318a6037463140e381c603b466740d79b4a355c06b8cb68207040c02d401b8462006c07241479d120b747f6414583a23a22031c41900d605140a380631929051e1f483ef1925051620c814500d503fe0a380ff057e349a0a3c23703ea08d410f408f811e326a0a2cf55192e0fac7a6409d813a47944cf817d167d01960328118828712342428b2c827f083c09741359a563d7421e8f4c8253180c8ac411199e2330c1318cde81ff08e411f8e3c81f3261c7a38af681a3491c0c080d081eb14c444392fd10f503a6297806a818f14840a140a58336029205cc1710742070a058d11700d502561ae83731361023e7af83ed1ea101de13889fa80e30acc22840639e960fb47aa40598a5241bc442404f8342086407180d7036900fe2a8854b0ab21912017d2d5004f094c0ae4019814604bc09f8647005e009c358817906060062017c027020e185c3578b5c804f016c01780f5004e016a017c16f036608d40f4402d82de06ec0e3402781d2065a00cc103060a1704088401781c603b40b54009807e026400c8033004e027c00b80090e7a15ec36d80df03324d0c14782650022042c20187028013)) (q (ReplayFast.packedGroup 6 0x7c08680b701461b1c311805d013a147c54791350e0e2d2a032c2df001100fe01f8b37140201940bf898302e2421c8188b3480cb0ac4931403f808a00fc15281af00ca01aca2d82b1131901ae2418561084619644088463224a4b9c1c18a0880cb108c5028b4b16920e0c0598659276e210c3e8846b07a201ac02cc079001100fe24083d3007e1f3c3fa83e7140a2d2c5a4870712a101160c58153008a28145a58b49237a2cda022c15303160f9c3fa87cf007e280400482df24c500fe90688df0166362201ac09705b20e6c0ad828307da3e7a010c1af02f900660058b6e802f0e2c04b400b80fa002c027830303360054022400b80fa028436d803f03360c0c00c800b00e6016433b8679004215bc04c805f056604b405a84510aa6190401b830905fe019400b80d704720ab401a8cc505dd019601b819b003201cc03b929901be0bc4197821280b3066c181800b002a35dc39c402180be066c184800b01c201f40cd80a10cf21b6c0108245010a019402c408580fa019c097405980fa01cc251800b00b24c241718265012a076a02cc07d00e6128c00c800b00b101f618180f280ef041c0e1807c80e301dc08a404f8e6e0282025c183031224fa00cc6fd003101160058070802f013c00b80dc803302a40b4804b027e002c11381690032012c0058073094a055414c401982d200fc054804b027e042400c403f8af6028200cc0a902d216e4025803f01fe017c0058073027a006411184a30199006603980cb008a021400c404b825e05d4005856f056611440b480a10336012c07085d10cf2038a0cdc56f058e066a0bac00b0ade0acc228816900e6071c25181748153002c054413f8b7204fa0bac00b034205d40ce41a18016068472e82dd0de23eca0d0c00b02eb1bc415c40f3858203ca0b4c2e901e5000e343800282cb085c079415d8d0e0aea0a8c687246505360ae80f282931a1c11540938d0e024a094c12901e500463438010807f1a1c01f41458d0e070209fc687054d04c63438220823b1a1c5f241198d0e0892085c6870c8d040e343835881ff1a1c10e40f58d0e38e2071c68722750366343904081ab1a1c63240c38d0e4bca05fc687243101be34392e880cf1a1c64f40518d6203ca026c66d01e5011e30180f2801704bc0058047001201340a78238809b01a414740478ade085413f82c7204100860338118801715bc181821500e602fc14e842708ae190431c8021025a046404c800b008e05341854047804215bc181821500e602fc14e842708ae04640968553058e18e4320806f00160a742bc886d01e90086039804d060615bc10a80bf053a109c22b86390c8215e404c803301aa0f7c023891f0f8e0082026c2d700e602fc06182f300a20132061c073061e036205fc303042a18fc13f4085869e0342039c3030012021405f800900e608d410040bf825a15342a982d70ade092204bc1cf048501de1bb836112c901ce0048073014601dc037408580c20a3a03bc085012e028c09785f5099e09342dc891f0af601dc37e86fb03fa037c14740978ade021409685530a9a15641244085814616e435682a7025d01c62b780708107033407f83e904d50206a13834d141100060008db303fe0992039c00900b6033c14740598bc6051201ad07705f6013a00ac215002a012c02c803506361fc202cc2150096005418c82ff017e01642bd8c2b14b2012437a873d05820f3c17c8b6280b308540258319027e02140398215027e02fc040831905fe037c02c40818632247a02cc097002a085405f831905fe073402c80810a3606e412981710105025e0258015010a36cc05f821506320bfc0e6813f0a2e146402385df012e144c180812f03420a2a04bc1490669021610a80bf063200540618599037a04bc0e682ff012e0124042930e8187085418c8015039a0bfc05f813f123e030c02485130392134428d82f91025030e28b85090bba016205fc215009600540d887f0810b28e40858084812f134c51c812e80b3146c04081e925320f2c061939c8097012c10a8319027e016426684d104a60c1202cc015042a0c640258097017e038c3788b8b027e247c097820d0206094c8c7805901c1040e10a83190096025c09f8015017e07440ec822d0e7a05440df40e3842a0c6400a804b012e02fc09f891f025e083417f81cd038e476426680e30a26040c11e80df02621022081c6fd1771038e2cc82c10ce102fe09f812f041a0bfc0e682150bae09cc28980e10092071c8ec801f0106047436684ea812f012c10a831905fe005409f8eff079e0f2c26681d1012e247c28986cd0dfa07345c481dd05f20a7a04bc04b042a0c641e78eff002a2e2c37686f1231e0be416680e0809700d401b80a3063e1ab418840158206012c1428215012e0c64145800903fe0804122803501ce3abc00a80e2812f085418c810300960a14145820d012e02fc0518099006e221496291d904a605a2042ceaf0109025e04b8215038e029c02f814f04c9025e05181030096017c142820d0516085418c809704ae476412983170c7e00dc28a85d501e619c49558739094627140d387db189e3d0204bc10300960a2c142820d0ada05d40b9810104d200540b28045012d0c5e12b825321da002c065404b8206012c0a8c13f063e085418c803523b2094c1e7815100e6070c31f8151006a) (ReplayFast.packedGroup 6 0x63c3b5904b007607dc67c8041055606b4128826d05d60e24692403b832e0b3c690402d81fe008c03e8d29042a349c1f681ed0416301401e803b19f247ec66340238c2e17840428023019e018a011c0850b5603fc2f08215005a008c0448082804716ac2f0802300fe1fc441882db05860b746338c8b193a043463f4083810a085404580ed0126020a076c6170bc207b43f88c5f04e6086a049c08b000a178407f85ab010a0854016809307da004416e8c9c812703fc1058c0518be015600491fb040100b6149816f005a087c02a807e810b00442d580ff00fa1784042808b00fe073402881d503d60ad41278335035e024c16e82c31d6a0bdc78f409383c2078c0db810f03e22d52042c07d010a055c07e81b6810b01f404282dd1b29021607e82dd1eb501f6042807d0146185c0678e3d0107087c16e82cf1ea61bd4792407d810a020c23f807d012603b45198d931c5e34b2049c5a907d203c403e8085010634b203ec3e90b52021403e80ff01e2024c69740f181e210e401591548127030c1f4847f020604cc23f83e9012600ca099c679002d040e8358103088a0b22067c5c1015d02fe2e080bf019e0712098c39d1e4d02c60928215062602c2027c31302490036027800c80030004006400380060032096c2970019002e005815d001904a6006800b02a10496006800b0291047600582468237002c12b40938016024c006411980160692008c00d00160042013c00b004d00be005802e822b003400581448217002c0a1800c8213099c006410782620032082c00d00160472081c119001903fe005810b001903d6081800c81e70a4400640ed89fe0032075c7fb0019038e005916e81bf03d400640dd8ef2003206cc00d0016036206dc00b2589035600580d50019030e006800b018502fe05f800c80df002c037800c81af4a0400640cf801a002c90440c9a11e0032033c067001902ee348800c81730a8400640b78d12003205ac629001902be0059067001902b600589988157002c59440a980162872052c00b13fd02860058a1e8137002c572409780162cb204ac4950019021634d800c81071a54006407d8d1e003203bc499001901ce24e800c80cb129400640518bc60032026c49f0019011e0058b30808b002c4c040218ca6003200fc69f0019006e14a800c802f028400640158d420032009c00b1445003e005800d0216028a006c013001a0624007800d02f6004a007c01b001b007c0068013031a007c0068013001e1b1c90f818114621b2451d400f8016007c00680130482003c19880151476287c51e83530ad2429441b87e1002e04a414689b6802f002c1208a3d14761c1c50f800d00262b2c4e880af145204040228a9d1461005600f80170019003e120800d002606040058a3b143e28f411789e2801b002c009801511222cb44478a050aee09045a48b4b0ad21c1c006902d15b62a5c36a883f1082210c42285ed105e1f440808b3f0992011c38a86c90536003c3168a9d086e0ecc21a80210fd22cdc0b0815f015a4bb423384ef09ba04cc1628424808f002c1208b4b16922a5c41f882f02022cfc2f68b2d0ad20ebc007c6c90536137c16882c51e610036005813906621b7c006856d02461164092859f0cd50036005801504822d2c5a48707165a15a45028013167e132402f8163263e003455e8047008a2cdc0568c99001e1d9427d40478016017c59f8b49165a004c17383b100a205940268b37057e011a028c0130136461a026c4c90ad24544064914b08420b54843400d80160054502824100be4c7c0b18b3f0dbe0cc409c8b4b16921c1c2988b2d00260944055904f071a2cdc02282e7076200347ea8da3186e014a006c00b01d6003200ac013030628240808a03001601343fc87c30fea42843e7801313fe126c00a89cd0482282c07690eb140227640228a8f014a04ea022c531060e011200ac00b00e627fc00a8a090482282c02680650fed0136005801313fe126c9258101140500560398a09001601cc00a8ddb1406004c13e89fe802b002c00989ff0936158402880151402193402684231022118c50587230e16017a039c1830025019641787070c5e0d5c9d6405b8016158c2b08b3080a3032400a401f80260bd4009801f030624fa023c0db15b9011609c83130af20a94010823f0dbe0cc441487c70b85007e0c680128037061c00940178302004e00480450012011c009801f002e064c0368079014601440358082802f002c01780090482011c009801f06a6006c197805b02a60854032826900be01844f4801680cb002c017801f00260d4c00d805b02a602640898241013a2a3c3e093190299016e0058009065e090401980cf04d205940d9401b8016007c00983530012011c0328033019e09a40b280b88027004c00d805c802702640048013026e017200fc05f0146188c02d801f24be01cc120932c80e71c241a693ad105a20dc3ce87fd00e624fc4b88163279d01ce005933902fe11fc4ff83e7006501ae0058edc80cb0144051405b8012011604c801b002604da00dc00900ea016c04c811b0242014400d403f813203a405d886e803f007c0048047262d007e032923d0016007c4ff80650345007e120803f003e026201fc15300670b94004401f808a016c0898065007e15e4022803300120cbc03085a305ae0acc0828db5017a))) (q (q (ReplayFast.packedGroup 6 0x77c13282f10dfe00aa000c013025e001403980cd041e156400b805f16d609dc13880e105320c3412280a301aa0002002c01700be00145a480090db6002c298852909e9002e5a480230022472408a4005805a14c436d8009013204840028075033200f2002c02d00120ccc00282df00490016004805f000a029c09680f6800b002c0a78004805b00b402f804502fe01c2022c04500be00b40bf898b00460c34144402d8026017c504893f0a4a00b2022c3890012028c197806f008700441574041802602cc06b403d8026060c0688031005d00ee009856101920af43fb402f8096472c5014027813221bc03a80e8803b004c07d81088033002c0274013803a011c009801d0031004e00e8185002500960518115018616e47ce401d805e009c05680270076009400e403b804e040407180a9003a028404c811306a61b2402f87091fd21f74158809a804f02640898027024602a4a2f805e803b026400e802f0089007600e8113007605c409080970152498423f804d035e0ad48608118805f0504017403b814a060c04b40378e061b6c00b402d81020372015c09902e60bf418a40238dde00b4015801d00461bfc37e809906a6010c04f917f21ee002419791810a3600ec0728315006d00ee089847f03e2028c04e802f0c4610fa01bc05301a5008e00e80230dea00ac019803701de027201bc095005d008e00e818d004601cc012c1810141008e1a980b9036d007602186f50dfa1bfc3778023004a00b459f86c9012e15a418e801d0016049400280410626015c4c3809f0a36045c09580c6803b1b2404b8073003a092a016c6f50dfa1bfc37780430059009637a86fd0dfe1bbc0218025005b1334947918f024e0854016811e804b1bd40118189006e00940188984804b1bf40118065004a1fdc8ea8041007a00ea012c3330dea1bf40118189006e02d402d87c9006229a408380eb008200ec1d78025050e2cd2020c245000900ee12282a8806f0194022921f041202a2011c6fd0dea008c01b8097014a0124054803b042a0102024d21f02fe473a020c0a5012e05fc07d804524c20ad4085823f015500ee052928f015205fc07d804524c20ad423f82a8806f008c37786ff0dfa010c37a80370076280c59f817f0056261201ec0a301b6026201dc4cd251e09a410a81ba806f00c401580f880631b2405a8077249649843fb81130e3d00ae1998008800700ac001812e8057051c0e54029806e0472011c6f50052008c0158b3f251e00b4093918e805b01ac051402b812a02d4291875d00bd008e37a802280531b240148097009a0822014c51f016a0ec40ac870900bd009605185c1023602fa011c0a9243e00ba00ec34d00bd001e2df80af00de4ef49f0826f0ada049c06c816703320b340724005801602c2001c05f01fe000c2d5802303ce001404680bb00fa004400e8211036a085411b818f0ed61db482587570f12098c12f800d00ce08ec22d8261000e0d84151401d80060b3c07f80030b56008c0f38005011a01f40128d6b042a0072012c2dd0005007607f80030b56008c0f38005011a0b6c1618cdd1a9234fc6b2810d031e4fa43b68d5f0f120e4c13082a2800b008c00180bb003a009407e8005040e004416e8da8800b009400e80030056007401280fd0046000c0f385ab01fe05ac014807f01120014341825104ea0aac0cf402b80220024036806101fa0b6c16182dd046635cc6cb85a30295009607285e10012080415b9022803b185c2f0801d005a000c03e85e1004a05e4008907705ba345a012c617019d0076001807d001201b400e80e7000601f4012801104960b840eb810d05960792012c2db05860b740088f89021a37f200ec21900220b746d34003804a016430b8025019e008c05d80ff00fa000c7468cef1d02007470a802b00623602015c07d0006008c012805101763a3400e8e150c2e033c74080ff19de00ac0d5827b073e00f412d8e7701ea02ba00ec011009200740fb82b91cb9000e30b8025019e008c05d80ff01fa00240018e8503f6361467a801104523a643a9874104c6386c0fb82d31cc5000e01280fd00a2185c067802301fe00ec00181f51c2635fc1cf825d20b6098a001c05100760104012800900c2008c001839902ee02941d882691405000e020802300c60e7c0f781f904aa09e4001845b04b1018e020802501fa008c07f85e100c6337c254811080c7010401180ff04521d4c3a08263001a3842020c0ff0bc2009400481ff01fa008c0b68cc31aea0e7c015803d04a2096c6be8737065e0e3a01ec2a30f161e243a087510afe481201dc0250012018403a80fd0c2e033c01180df04ea00ec01783b104d2027201dcd7f0e6e021c73a4025804602ec2f08025007608540ca80e522ae08c201dc0250c2e01f463a83ed019e3a02012c6170bc20094016c0cf0551009601180ff0bc208541058055005a019c63d802518b631cc6238c6b006300ac2c181a8804b17840128031198635d401d81911afd00ee128825b000635f2018c1d30e921d2c825875103520442016c0bb1d0a31e46c28cf5005607cc998402380fa17840118e3f042a38f40168c6d07da082c02a80e4805b008c03e8e3f042a38f45e18059001201d4030806d0b460b5c1598db5005e0ec404e4023840a03fc011807d1a5200b462580fd198e085469380310012) (ReplayFast.packedGroup 4 0x4e09a8012809f002c02e404d857a004a025c28100010126a1e8012808f45b4009404587e2004a021c3b1002500fe2b08012807b002c575403b812a004a01cc00b16ed00de0058b7e8067002c542403180162692017c36b0001006e00d8000805b0614000402b80162b22014c00b1469008e0058a3a800b01ec00240198016000c068820a802f048c01440038006004600580d08007002c0158023014600440098017012a000a00bc0130002025400c839f0742005a00cc0130002025400c402b817a030404c886f00b9009600591e700b9008e15982c8803306dc37e8130802f1bf40ce400781824b5a002c001031a06040c389488003006400080170af6017c00280a3000e261c7a38b3f0ada0412003c019014601bc0118101277a0aba002c013000a00640008031030600ba002c05f00321c240008173013215b40898005000e2cfc1a687dc800f004c02f803b0a460bb406e40058012005c002801900461b6c2bd81af0066053c03c8215006e03941018007007100660008005169203440b980090ada2d0c01d807924be00fc0724001800a002c00081670012009c02e400b814601bc0118042800315642ab8017000a04bc0008019024a19e423e827716d500060098005025e000413d829904ea01cc2a380170db6017c08a80a30b72)) (q (ReplayFast.packedGroup 3 0x2c017801b0076007c07985e10066009403a8000800702640898019000a000c027802d02e200e401b8021009100360028017009d000631180050026000405b800d011d002e00c802d002a006400d8041000a00e40018215001600dc0218f4e802b006400d80410046000c10a8029006a001401d800b006e013440d801500a200cc16f804e806b00a401a400b9bb6002a01ac099007a01bc1288ff900be0e240254029805a0062011c02d00710066011803f000a03243fb804f020201340144005800a006409740058012039400280788033028c04880190c2e0354004805500f201a40654001806a0002005c00b25a5) (ReplayFast.packedGroup 2 0x10282013a000c029006200040158011020200dc0028039001e000a002c01d0009000e062802700110006008804f02e2001400181290132044c159800b003200ec01680370002193405b8007008a21bc1e880bd0fa500060028099022605c400c802d006e011c3ef881d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26109 : (runProg 6 (evenMask 217) (s26109,get4 s26109 0) p26109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h79 h81 h82 h88 h90 h93 h96 h112 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s26109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1038 u82 82) u88 88),(R (R Z5270 u79 79) u96 96),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1870,Z6438,Z1870,Z1870⟩,⟨(R u124 Z2671 124),Z7284,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z190,(R (R Z4516 u93 93) u96 96),Z190,Z190⟩,⟨Z1194,Z5404,Z1194,Z1194⟩,⟨Z2050,Z6801,Z2050,Z2050⟩,⟨Z2837,(R Z7468 u82 82),Z2837,Z2837⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4857 u93 93) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1393,(R (R Z5720 u93 93) u112 112),Z1393,Z1393⟩,⟨(R u107 Z2227 107),(R Z6952 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3098 124),Z7607,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z785 16),(R Z5013 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1591,(R Z5856 u112 112),Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R Z7076 u82 82),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3521,Z7713,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1097,(R Z5288 u79 79),Z1097,Z1097⟩,⟨Z1890,Z6516,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7412 u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z270,(R Z4676 u112 112),Z270,Z270⟩,⟨Z1221,Z5481,Z1221,Z1221⟩,⟨Z2067,Z6834,Z2067,Z2067⟩,⟨(R Z2866 u64 64),Z7499,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4879,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1415 26),(R (R Z5756 u96 96) u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2246 43),(R (R Z6972 u70 70) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7643 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z941,(R Z5045 u126 126),Z941,Z941⟩,⟨(R u16 Z1642 16),(R (R Z6054 u70 70) u88 88),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2518 113),Z7142,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,Z7742,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,(R (R Z5312 u79 79) u126 126),Z1113,Z1113⟩,⟨Z1965,Z6682,Z1965,Z1965⟩,⟨Z2779,(R (R Z7429 u82 82) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z333,(R (R Z4774 u79 79) u96 96),Z333,Z333⟩,⟨(R u26 Z1311 26),(R (R Z5549 u96 96) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2097 u112 112),Z6876,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u113 Z2934 113),Z7525,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,(R Z4928 u79 79),Z565,Z565⟩,⟨Z1489,(R Z5775 u96 96),Z1489,Z1489⟩,⟨(R u109 Z2314 109),(R Z6993 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,(R Z7661 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z982,(R (R Z5212 u79 79) u96 96),Z982,Z982⟩,⟨Z1772,(R (R Z6302 u82 82) u88 88),Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z7200 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3653,Z7769,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z173,(R Z4224 u79 79),Z173,Z173⟩,⟨Z1156,(R Z5372 u93 93),Z1156,Z1156⟩,⟨Z2012,Z6739,Z2012,Z2012⟩,⟨Z2812,(R Z7449 u82 82),Z2812,Z2812⟩⟩,⟨⟨Z359,(R Z4808 u112 112),Z359,Z359⟩,⟨(R u26 Z1327 26),(R Z5671 u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2197,(R (R Z6933 u70 70) u82 82),Z2197,Z2197⟩,⟨(R u107 Z3037 107),(R Z7570 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4967,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R Z5810 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R Z7017 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R Z7680 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z999,(R Z5252 u79 79),Z999,Z999⟩,⟨(R u107 Z1830 107),(R Z6344 u82 82),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z7244,Z2628,Z2628⟩,⟨Z3713,Z7810,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R (R Z5275 u79 79) u96 96) u126 126),Z1044,Z1044⟩,⟨Z1877,(R Z6460 u88 88),Z1877,Z1877⟩,⟨Z2681,(R (R Z7399 u82 82) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z194,(R Z4560 u96 96),Z194,Z194⟩,⟨(R Z1198 u88 88),(R (R Z5454 u93 93) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,Z6815,Z2054,Z2054⟩,⟨Z2841,(R Z7474 u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z417 1),(R Z4861 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1398,(R (R Z5727 u93 93) u112 112),Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R Z6957 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),Z7618,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z795 16),(R Z5017 u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R (R Z1619 u79 79) u93 93) u96 96),(R Z5972 u82 82),(R (R (R Z1619 u79 79) u93 93) u96 96),(R (R (R Z1619 u79 79) u93 93) u96 96)⟩,⟨(R u49 Z2497 49),Z7101,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,Z7721,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R Z5293 u79 79) u112 112),Z1101,Z1101⟩,⟨(R u109 Z1924 109),Z6548,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,(R Z7416 u82 82),Z2748,Z2748⟩⟩,⟨⟨Z300,(R (R Z4704 u112 112) u126 126),Z300,Z300⟩,⟨Z1254,(R (R Z5501 u112 112) u126 126),Z1254,Z1254⟩,⟨Z2073,Z6843,Z2073,Z2073⟩,⟨Z2872,(R Z7504 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z509 u90 90),(R Z4889 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1425 26),(R Z5761 u96 96),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6976 u70 70) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3236 u64 64),(R Z7647 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z958,(R Z5193 u79 79),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6072 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z7170,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3606,Z7746,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),(R Z5330 u96 96),(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z1975,(R Z6718 u70 70),Z1975,Z1975⟩,⟨(R Z2785 u126 126),(R Z7434 u82 82),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4778 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u26 Z1315 26),(R (R Z5579 u112 112) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6890 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2965 26),Z7539,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z599,(R (R Z4932 u79 79) u112 112),Z599,Z599⟩,⟨Z1523,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1523,Z1523⟩,⟨(R u109 Z2319 109),(R Z6999 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R Z7665 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z986 u81 81),(R Z5223 u79 79),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1779,(R Z6310 u82 82),Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z7219,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,Z7776,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z177,(R Z4240 u79 79),Z177,Z177⟩,⟨Z1163,(R Z5376 u96 96),Z1163,Z1163⟩,⟨Z2021,Z6758,Z2021,Z2021⟩,⟨Z2820,(R Z7454 u82 82),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z364 16),(R Z4821 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1333 26),(R Z5698 u112 112),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2203,(R (R Z6937 u70 70) u82 82),Z2203,Z2203⟩,⟨(R u107 Z3045 107),(R Z7576 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4974 u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1579,Z5822,Z1579,Z1579⟩,⟨(R u45 Z2337 45),(R Z7023 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨Z1003,(R Z5257 u79 79),Z1003,Z1003⟩,⟨Z1849,Z6364,Z1849,Z1849⟩,⟨Z2651,Z7251,Z2651,Z2651⟩,⟨Z3722,Z7833,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,(R Z5279 u79 79),Z1078,Z1078⟩,⟨Z1881,(R Z6478 u88 88),Z1881,Z1881⟩,⟨(R u113 Z2708 113),(R Z7403 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4571 u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1208,(R Z5466 u96 96),Z1208,Z1208⟩,⟨Z2059,(R Z6821 u88 88),Z2059,Z2059⟩,⟨Z2847,(R Z7480 u82 82),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4866 u96 96) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z5737 u93 93),Z1407,Z1407⟩,⟨(R u107 Z2236 107),(R Z6962 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R Z7634 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5022,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u79 79) u93 93),Z5992,(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨(R u113 Z2507 113),(R Z7112 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z7727,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5298 u79 79) u112 112),Z1105,Z1105⟩,⟨Z1939,Z6564,Z1939,Z1939⟩,⟨Z2755,(R Z7420 u82 82),Z2755,Z2755⟩⟩,⟨⟨Z315,(R Z4740 u93 93),Z315,Z315⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R Z5532 u93 93) u96 96),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2081,Z6850,Z2081,Z2081⟩,⟨(R u128 Z2880 128),(R Z7508 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4899 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1449 124),(R (R Z5766 u96 96) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6980 u70 70) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 Z3241 128),(R Z7652 u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z968,(R (R Z5198 u79 79) u96 96),Z968,Z968⟩,⟨Z1742,(R Z6176 u82 82),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7191 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3618,Z7756,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4104 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5339,Z1148,Z1148⟩,⟨(R Z1991 u70 70),(R Z6722 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2796,(R Z7438 u82 82),Z2796,Z2796⟩⟩,⟨⟨(R Z351 u79 79),(R Z4783 u79 79),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R u26 Z1319 26),(R (R Z5661 u93 93) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6895 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7549,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4940,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1530 26),Z5789,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2323 109),(R Z7004 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R Z7670 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z991,(R (R Z5230 u79 79) u112 112),Z991,Z991⟩,⟨Z1784,(R Z6320 u82 82),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7231 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3684,Z7785,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z181,(R Z4332 u96 96),Z181,Z181⟩,⟨Z1185,(R Z5381 u96 96),Z1185,Z1185⟩,⟨Z2032,(R Z6784 u82 82),Z2032,Z2032⟩,⟨Z2827,(R Z7458 u82 82),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z368 16),(R Z4839 u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1383,(R (R Z5709 u93 93) u96 96),Z1383,Z1383⟩,⟨(R u43 Z2213 43),(R (R Z6941 u70 70) u82 82),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7583,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4992 u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1583,(R Z5831 u112 112),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7031 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3495,Z7695,Z3495,Z3495⟩⟩,⟨⟨Z1007,(R (R Z5261 u79 79) u93 93),Z1007,Z1007⟩,⟨Z1858,(R Z6402 u88 88),Z1858,Z1858⟩,⟨Z2660,Z7257,Z2660,Z2660⟩,⟨Z3739,Z7843,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z5284 u79 79),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1886,Z6496,Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z7407 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4592,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1212,(R (R Z5471 u96 96) u126 126),Z1212,Z1212⟩,⟨Z2063,(R Z6825 u88 88),Z2063,Z2063⟩,⟨Z2856,(R Z7486 u82 82),Z2856,Z2856⟩⟩,⟨⟨(R u26 Z479 26),Z4872,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1411,(R (R Z5746 u93 93) u112 112),Z1411,Z1411⟩,⟨(R u107 Z2240 107),(R Z6966 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3181 u64 64),(R Z7638 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u26 Z897 26),(R Z5031 u112 112),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u16 Z1633 16),Z6012,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),Z7131,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,Z7735,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3879,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1109,(R (R Z5303 u79 79) u112 112),Z1109,Z1109⟩,⟨Z1956,Z6612,Z1956,Z1956⟩,⟨Z2770,(R (R Z7425 u82 82) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z325,(R Z4769 u79 79),Z325,Z325⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5543 u96 96),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2088,Z6860,Z2088,Z2088⟩,⟨Z2916,Z7514,Z2916,Z2916⟩⟩,⟨⟨(R u107 Z548 107),(R Z4923 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,(R Z5770 u96 96),Z1468,Z1468⟩,⟨(R u45 Z2309 45),(R Z6987 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,(R Z7656 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z972,(R Z5204 u79 79),Z972,Z972⟩,⟨Z1768,(R Z6296 u82 82),Z1768,Z1768⟩,⟨(R u113 Z2549 113),(R Z7195 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,Z7761,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z151,(R Z4208 u79 79),Z151,Z151⟩,⟨Z1152,Z5362,Z1152,Z1152⟩,⟨(R Z1995 u70 70),(R Z6729 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2807,(R Z7444 u82 82),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z355 16),(R Z4794 u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1323 26),(R Z5666 u96 96),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2176,(R Z6910 u70 70),Z2176,Z2176⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7564,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4947 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),Z5798,(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u109 Z2327 109),(R Z7011 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3384,(R Z7675 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z995,(R (R Z5248 u79 79) u96 96),Z995,Z995⟩,⟨(R u107 Z1818 107),(R Z6332 u82 82),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z7236 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,Z7803,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z186,(R Z4476 u96 96),Z186,Z186⟩,⟨Z1189,Z5389,Z1189,Z1189⟩,⟨Z2046,(R Z6790 u82 82),Z2046,Z2046⟩,⟨Z2833,(R Z7463 u82 82),Z2833,Z2833⟩⟩,⟨⟨Z372,Z4848,Z372,Z372⟩,⟨Z1389,(R (R Z5713 u93 93) u96 96),Z1389,Z1389⟩,⟨(R u43 Z2222 43),(R (R Z6947 u70 70) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3094 124),Z7592,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z750,(R Z5006 u93 93),Z750,Z750⟩,⟨Z1587,(R Z5846 u112 112),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7072 u82 82),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,Z7706,Z3505,Z3505⟩⟩,⟨⟨Z1024,(R (R (R Z5266 u79 79) u93 93) u126 126),Z1024,Z1024⟩,⟨Z1863,Z6420,Z1863,Z1863⟩,⟨Z2666,Z7270,Z2666,Z2666⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u88 88),(R (R Z5271 u79 79) u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1873,Z6442,Z1873,Z1873⟩,⟨(R u124 Z2672 124),Z7287,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z191,(R (R Z4533 u93 93) u112 112),Z191,Z191⟩,⟨(R Z1195 u88 88),(R Z5408 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R Z6806 u88 88),Z2051,Z2051⟩,⟨Z2838,(R Z7469 u82 82),Z2838,Z2838⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4858 u93 93),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1394,(R Z5721 u93 93),Z1394,Z1394⟩,⟨(R u107 Z2228 107),(R Z6954 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3102 124),Z7609,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z786 16),(R Z5014 u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1592,(R (R Z5864 u112 112) u126 126),Z1592,Z1592⟩,⟨(R u49 Z2490 49),(R Z7078 u82 82),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3524,Z7715,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R (R Z5290 u79 79) u126 126),Z1098,Z1098⟩,⟨(R u45 Z1892 45),Z6526,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7413 u82 82),Z2734,Z2734⟩⟩,⟨⟨(R Z271 u14 14),(R Z4696 u112 112),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1222,(R Z5483 u112 112),Z1222,Z1222⟩,⟨Z2068,Z6839,Z2068,Z2068⟩,⟨(R u128 Z2868 128),(R Z7501 u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z498 78),Z4882,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1416 26),(R Z5757 u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2247 43),(R (R Z6973 u70 70) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R Z7644 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z944,(R Z5047 u112 112),Z944,Z944⟩,⟨(R Z1647 u64 64),(R (R Z6056 u70 70) u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7145,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3594,Z7743,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R Z5317 u96 96),Z1114,Z1114⟩,⟨Z1966,Z6684,Z1966,Z1966⟩,⟨(R Z2781 u126 126),(R (R Z7430 u82 82) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z336,(R Z4775 u79 79),Z336,Z336⟩,⟨(R u26 Z1312 26),(R Z5550 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2099 u112 112),(R (R Z6886 u70 70) u82 82),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u113 Z2937 113),Z7526,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z589,(R Z4929 u79 79),Z589,Z589⟩,⟨Z1490,(R (R Z5777 u96 96) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2315 109),(R Z6994 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7662 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z983 u81 81),(R Z5216 u79 79),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1774,(R (R Z6304 u82 82) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z7205,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3654,Z7770,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z174,(R Z4228 u79 79),Z174,Z174⟩,⟨Z1157,(R Z5373 u96 96),Z1157,Z1157⟩,⟨Z2017,Z6740,Z2017,Z2017⟩,⟨Z2816,(R Z7450 u82 82),Z2816,Z2816⟩⟩,⟨⟨Z360,Z4814,Z360,Z360⟩,⟨(R u26 Z1328 26),(R Z5675 u112 112),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2200,(R (R (R Z6934 u70 70) u82 82) u88 88),Z2200,Z2200⟩,⟨(R u107 Z3041 107),(R Z7572 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4968 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,(R Z5818 u112 112),Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R Z7019 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R Z7682 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1000,(R (R Z5253 u79 79) u112 112),Z1000,Z1000⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨Z2647,Z7246,Z2647,Z2647⟩,⟨Z3715,Z7812,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,(R (R Z5276 u79 79) u96 96),Z1065,Z1065⟩,⟨Z1878,(R Z6464 u88 88),Z1878,Z1878⟩,⟨(R u49 Z2682 49),(R Z7400 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4564 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R (R Z5459 u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(R Z6818 u88 88),Z2055,Z2055⟩,⟨Z2843,(R Z7475 u82 82),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R Z4862 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,(R Z5731 u93 93),Z1399,Z1399⟩,⟨(R u107 Z2233 107),(R (R Z6959 u70 70) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),Z7624,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5019 u96 96) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R (R Z1621 u79 79) u93 93) u96 96),Z5976,(R (R (R Z1621 u79 79) u93 93) u96 96),(R (R (R Z1621 u79 79) u93 93) u96 96)⟩,⟨(R u49 Z2498 49),(R Z7108 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3547,Z7723,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R Z5294 u79 79),Z1102,Z1102⟩,⟨(R u109 Z1925 109),Z6552,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2749,(R Z7417 u82 82),Z2749,Z2749⟩⟩,⟨⟨Z308,(R Z4708 u112 112),Z308,Z308⟩,⟨(R u26 Z1255 26),(R Z5521 u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2076,Z6846,Z2076,Z2076⟩,⟨(R u128 Z2874 128),(R Z7505 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z512,(R Z4894 u112 112),Z512,Z512⟩,⟨(R u26 Z1427 26),(R Z5762 u96 96),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2272 107),(R (R Z6977 u70 70) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3237,(R Z7648 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z959,(R Z5194 u79 79),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6118,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7188 u82 82),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,Z7749,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),Z5333,(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z1981,(R (R Z6719 u70 70) u88 88),Z1981,Z1981⟩,⟨(R Z2786 u126 126),(R Z7435 u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4779 u79 79) u112 112),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u26 Z1316 26),(R Z5580 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6891 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u26 Z2966 26),Z7541,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z605,(R Z4933 u79 79),Z605,Z605⟩,⟨(R u26 Z1524 26),(R (R Z5782 u96 96) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2320 109),(R Z7001 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R Z7667 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5224 u79 79) u93 93),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1780,(R Z6312 u82 82),Z1780,Z1780⟩,⟨(R u49 Z2586 49),(R Z7227 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3675,Z7777,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4248 u79 79) u126 126),Z178,Z178⟩,⟨Z1164,(R (R Z5377 u96 96) u112 112),Z1164,Z1164⟩,⟨Z2022,(R Z6779 u82 82),Z2022,Z2022⟩,⟨Z2821,(R Z7455 u82 82),Z2821,Z2821⟩⟩,⟨⟨Z365,Z4822,Z365,Z365⟩,⟨Z1360,(R (R Z5700 u112 112) u126 126),Z1360,Z1360⟩,⟨Z2204,(R (R Z6938 u70 70) u82 82),Z2204,Z2204⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7578,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4977 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1580,(R Z5823 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2360 109),(R Z7025 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7691,Z3488,Z3488⟩⟩,⟨⟨Z1004,(R (R (R Z5258 u79 79) u93 93) u96 96),Z1004,Z1004⟩,⟨Z1850,Z6382,Z1850,Z1850⟩,⟨(R Z2653 u60 60),Z7253,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3733,Z7834,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R Z5280 u79 79) u112 112),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1882,(R Z6482 u88 88),Z1882,Z1882⟩,⟨(R u113 Z2712 113),(R Z7404 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4572 u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1209,(R Z5467 u96 96),Z1209,Z1209⟩,⟨Z2060,(R Z6822 u88 88),Z2060,Z2060⟩,⟨Z2850,(R Z7481 u82 82),Z2850,Z2850⟩⟩,⟨⟨Z459,(R Z4867 u96 96),Z459,Z459⟩,⟨Z1408,(R (R Z5738 u93 93) u112 112),Z1408,Z1408⟩,⟨(R u107 Z2237 107),(R Z6963 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7635 u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5024 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,Z6006,Z1627,Z1627⟩,⟨(R u113 Z2508 113),(R Z7114 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7728,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,(R Z5299 u79 79),Z1106,Z1106⟩,⟨Z1943,Z6570,Z1943,Z1943⟩,⟨Z2757,(R Z7421 u82 82),Z2757,Z2757⟩⟩,⟨⟨Z320,(R Z4741 u96 96),Z320,Z320⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R Z5537 u93 93) u112 112),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2082,Z6851,Z2082,Z2082⟩,⟨(R u128 Z2883 128),(R Z7509 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4903 u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u124 Z1459 124),(R Z5767 u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2299 45),(R Z6982 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3242 128),(R Z7653 u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z969,(R Z5201 u79 79),Z969,Z969⟩,⟨Z1749,Z6182,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z7192 u82 82),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,Z7757,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1149,(R Z5353 u96 96),Z1149,Z1149⟩,⟨(R Z1992 u70 70),(R Z6723 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2797,(R Z7439 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R Z352 u79 79),Z4785,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u26 Z1320 26),(R Z5662 u93 93),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6897 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3015 43),Z7552,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4942 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1532 26),(R Z5791 u112 112),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2324 109),(R Z7005 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R Z7671 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z992,(R Z5231 u79 79),Z992,Z992⟩,⟨(R u43 Z1789 43),(R Z6326 u82 82),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7233 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3686,Z7788,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z182,(R Z4352 u112 112),Z182,Z182⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨Z2041,(R Z6786 u82 82),Z2041,Z2041⟩,⟨Z2828,(R Z7459 u82 82),Z2828,Z2828⟩⟩,⟨⟨Z369,Z4842,Z369,Z369⟩,⟨Z1385,(R (R Z5710 u93 93) u96 96),Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R (R Z6942 u70 70) u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7586,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4997 u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1584,Z5839,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7051,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3496,Z7697,Z3496,Z3496⟩⟩,⟨⟨Z1008,(R (R Z5262 u79 79) u93 93),Z1008,Z1008⟩,⟨Z1859,Z6406,Z1859,Z1859⟩,⟨(R u124 Z2662 124),Z7259,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3756,Z7846,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5285 u79 79),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1887,Z6504,Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7408 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,(R Z4604 u112 112),Z263,Z263⟩,⟨Z1218,Z5473,Z1218,Z1218⟩,⟨Z2064,(R Z6826 u88 88),Z2064,Z2064⟩,⟨Z2859,(R Z7489 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z486 78),Z4875,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(R Z5753 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2241 107),(R Z6967 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3182 u64 64),(R Z7639 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u26 Z898 26),(R Z5037 u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1636,(R (R Z6042 u70 70) u82 82),Z1636,Z1636⟩,⟨(R u113 Z2513 113),Z7132,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7736,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1110,Z1110⟩,⟨Z1959,Z6624,Z1959,Z1959⟩,⟨Z2772,(R (R Z7426 u82 82) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z329,(R Z4770 u79 79),Z329,Z329⟩,⟨(R u26 Z1308 26),(R Z5545 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2091,Z6869,Z2091,Z2091⟩,⟨(R u113 Z2921 113),Z7517,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4925 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,(R (R Z5772 u96 96) u126 126),Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R Z6988 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7657 u88 88),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z979,(R (R Z5206 u79 79) u126 126),Z979,Z979⟩,⟨Z1769,(R Z6298 u82 82),Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R Z7196 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,Z7763,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4212 u79 79) u93 93),Z157,Z157⟩,⟨Z1153,(R (R Z5363 u93 93) u96 96),Z1153,Z1153⟩,⟨Z1996,(R Z6733 u82 82),Z1996,Z1996⟩,⟨Z2809,(R Z7445 u82 82),Z2809,Z2809⟩⟩,⟨⟨Z356,Z4795,Z356,Z356⟩,⟨(R u26 Z1324 26),(R (R Z5667 u96 96) u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,(R Z6913 u70 70),Z2177,Z2177⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7567 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4948,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,(R Z5802 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(R Z7012 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R Z7676 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z996,(R Z5249 u79 79),Z996,Z996⟩,⟨(R u107 Z1819 107),(R Z6338 u82 82),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z7238,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,Z7806,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z187,(R Z4496 u112 112),Z187,Z187⟩,⟨Z1190,Z5397,Z1190,Z1190⟩,⟨Z2047,(R Z6794 u88 88),Z2047,Z2047⟩,⟨Z2834,(R Z7464 u82 82),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4849 u93 93) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1390,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1390,Z1390⟩,⟨(R u43 Z2223 43),(R Z6948 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7595,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5007 u93 93) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1588,(R Z5848 u126 126),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7073 u82 82),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3506,Z7708,Z3506,Z3506⟩⟩,⟨⟨Z1025,(R (R Z5267 u79 79) u93 93),Z1025,Z1025⟩,⟨Z1866,Z6422,Z1866,Z1866⟩,⟨Z2667,Z7272,Z2667,Z2667⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1041 u82 82) u88 88),(R (R (R Z5272 u79 79) u96 96) u112 112),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1875,(R Z6456 u88 88),Z1875,Z1875⟩,⟨(R u124 Z2674 124),Z7288,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z192,(R (R Z4536 u93 93) u112 112),Z192,Z192⟩,⟨(R Z1196 u88 88),(R (R Z5410 u112 112) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,Z6810,Z2052,Z2052⟩,⟨Z2839,(R Z7471 u82 82),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4859 u96 96),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1395,(R (R Z5723 u93 93) u126 126),Z1395,Z1395⟩,⟨(R u107 Z2229 107),(R Z6955 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,Z7610,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z787 16),(R Z5015 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1594,(R (R Z5868 u112 112) u126 126),Z1594,Z1594⟩,⟨(R u49 Z2491 49),(R Z7079 u82 82),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3525,Z7718,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R Z5291 u79 79),Z1099,Z1099⟩,⟨Z1913,Z6528,Z1913,Z1913⟩,⟨Z2736,(R Z7414 u82 82),Z2736,Z2736⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4701 u112 112) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1224,(R Z5489 u112 112),Z1224,Z1224⟩,⟨Z2069,Z6840,Z2069,Z2069⟩,⟨Z2869,(R Z7502 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z500,(R Z4884 u112 112),Z500,Z500⟩,⟨Z1418,(R (R Z5759 u96 96) u126 126),Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R (R Z6974 u70 70) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),(R Z7645 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z945,(R (R Z5049 u112 112) u126 126),Z945,Z945⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6066 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z7146,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,Z7744,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,(R Z5322 u112 112),Z1115,Z1115⟩,⟨Z1969,(R Z6713 u70 70),Z1969,Z1969⟩,⟨(R Z2782 u126 126),(R (R Z7431 u82 82) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z342,(R Z4776 u79 79),Z342,Z342⟩,⟨(R u26 Z1313 26),(R Z5572 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2100 u112 112),(R Z6888 u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2942,Z7529,Z2942,Z2942⟩⟩,⟨⟨Z593,(R Z4930 u79 79),Z593,Z593⟩,⟨Z1519,(R Z5778 u96 96),Z1519,Z1519⟩,⟨(R u109 Z2316 109),(R Z6995 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R Z7663 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z5217 u79 79) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1775,(R Z6306 u82 82),Z1775,Z1775⟩,⟨Z2575,Z7210,Z2575,Z2575⟩,⟨Z3656,Z7771,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z175,(R Z4232 u79 79),Z175,Z175⟩,⟨Z1160,(R Z5374 u96 96),Z1160,Z1160⟩,⟨Z2018,Z6742,Z2018,Z2018⟩,⟨Z2817,(R Z7451 u82 82),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z361 16),(R Z4815 u93 93),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u26 Z1329 26),(R Z5682 u112 112),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2201,(R (R Z6935 u70 70) u82 82),Z2201,Z2201⟩,⟨(R u107 Z3042 107),(R Z7573 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4969 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1577,Z5819,Z1577,Z1577⟩,⟨(R u45 Z2334 45),(R Z7020 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R Z7685 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z1001,(R Z5254 u79 79),Z1001,Z1001⟩,⟨Z1837,(R Z6353 u88 88),Z1837,Z1837⟩,⟨(R Z2649 u60 60),Z7248,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3716,Z7813,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1071,(R Z5277 u79 79),Z1071,Z1071⟩,⟨Z1879,(R Z6474 u88 88),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7401 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4568 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1206,(R Z5464 u96 96),Z1206,Z1206⟩,⟨Z2057,(R Z6819 u88 88),Z2057,Z2057⟩,⟨Z2844,(R Z7476 u82 82),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4863 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z5733 u93 93) u112 112),Z1403,Z1403⟩,⟨(R u107 Z2234 107),(R Z6960 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3125 45),Z7625,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u16 Z797 16),(R Z5020 u96 96),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R (R Z1622 u79 79) u93 93) u96 96),Z5978,(R (R (R Z1622 u79 79) u93 93) u96 96),(R (R (R Z1622 u79 79) u93 93) u96 96)⟩,⟨(R u49 Z2505 49),(R Z7109 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3551,Z7724,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5296 u79 79) u126 126),Z1103,Z1103⟩,⟨(R u109 Z1930 109),Z6560,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2751,(R Z7418 u82 82),Z2751,Z2751⟩⟩,⟨⟨Z309,(R Z4734 u79 79),Z309,Z309⟩,⟨(R u26 Z1258 26),(R Z5522 u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2078,Z6848,Z2078,Z2078⟩,⟨(R u128 Z2877 128),(R Z7506 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4896 u112 112) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1447,(R (R Z5763 u96 96) u112 112),Z1447,Z1447⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6978 u70 70) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3238 128),(R Z7649 u88 88),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z960,(R Z5196 u79 79),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7189 u82 82),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,Z7751,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5335 u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1983,(R Z6720 u70 70),Z1983,Z1983⟩,⟨Z2787,(R Z7436 u82 82),Z2787,Z2787⟩⟩,⟨⟨Z349,(R Z4780 u79 79),Z349,Z349⟩,⟨(R u26 Z1317 26),(R (R Z5653 u93 93) u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6892 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2975 124),Z7544,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z606,(R (R Z4935 u79 79) u126 126),Z606,Z606⟩,⟨(R u26 Z1526 26),(R (R Z5784 u96 96) u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2321 109),(R Z7002 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R Z7668 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z989,(R (R Z5225 u79 79) u96 96),Z989,Z989⟩,⟨Z1781,(R Z6314 u82 82),Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R Z7228 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3677,Z7782,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z179,(R Z4252 u79 79),Z179,Z179⟩,⟨Z1165,(R Z5378 u96 96),Z1165,Z1165⟩,⟨Z2028,(R (R Z6781 u82 82) u88 88),Z2028,Z2028⟩,⟨Z2822,(R Z7456 u82 82),Z2822,Z2822⟩⟩,⟨⟨Z366,Z4825,Z366,Z366⟩,⟨Z1381,(R Z5701 u112 112),Z1381,Z1381⟩,⟨Z2206,(R (R Z6939 u70 70) u82 82),Z2206,Z2206⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7581,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4978,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1581,(R Z5828 u112 112),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7028 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,Z7692,Z3489,Z3489⟩⟩,⟨⟨Z1005,(R (R Z5259 u79 79) u93 93),Z1005,Z1005⟩,⟨Z1853,Z6384,Z1853,Z1853⟩,⟨(R Z2654 u60 60),Z7254,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1090 u81 81) u93 93),(R Z5281 u79 79),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1884,(R Z6484 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7405 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4576 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1210,(R (R Z5468 u96 96) u112 112),Z1210,Z1210⟩,⟨Z2061,(R Z6823 u88 88),Z2061,Z2061⟩,⟨Z2852,(R Z7483 u82 82),Z2852,Z2852⟩⟩,⟨⟨(R u26 Z469 26),Z4868,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1409,(R (R Z5743 u93 93) u112 112),Z1409,Z1409⟩,⟨(R u107 Z2238 107),(R Z6964 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3179 u64 64),(R Z7636 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5025,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1628 16),Z6008,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2509 113),(R Z7116 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3569,Z7733,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5301 u79 79) u126 126),Z1107,Z1107⟩,⟨Z1949,Z6572,Z1949,Z1949⟩,⟨Z2763,(R (R Z7423 u82 82) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z323,(R Z4746 u112 112),Z323,Z323⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5541 u93 93),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2085,Z6856,Z2085,Z2085⟩,⟨(R Z2889 u88 88),(R Z7510 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4921 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5768 u96 96),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u45 Z2300 45),(R Z6985 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3244 128),(R Z7654 u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z970,(R Z5202 u79 79),Z970,Z970⟩,⟨Z1754,Z6204,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z7193 u82 82),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,Z7759,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4196 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1150,Z5356,Z1150,Z1150⟩,⟨(R Z1993 u70 70),(R Z6724 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2801,(R Z7440 u82 82),Z2801,Z2801⟩⟩,⟨⟨Z353,(R Z4788 u93 93),Z353,Z353⟩,⟨(R u26 Z1321 26),(R Z5663 u96 96),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2155,(R (R Z6902 u70 70) u82 82),Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z7554,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z614 u80 80),Z4943,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1534,Z5792,Z1534,Z1534⟩,⟨(R u109 Z2325 109),(R Z7006 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,(R Z7673 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z993,(R Z5234 u79 79),Z993,Z993⟩,⟨(R u43 Z1802 43),(R Z6328 u82 82),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R Z7234 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,Z7797,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z184,(R Z4384 u96 96),Z184,Z184⟩,⟨Z1187,(R Z5385 u112 112),Z1187,Z1187⟩,⟨Z2043,(R Z6787 u82 82),Z2043,Z2043⟩,⟨Z2830,(R Z7461 u82 82),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z370 16),(R Z4844 u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1387,(R (R Z5711 u93 93) u96 96),Z1387,Z1387⟩,⟨(R u43 Z2216 43),(R (R Z6943 u70 70) u82 82),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7590,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5000 u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1585,(R Z5843 u112 112),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7068 u82 82),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3498,Z7699,Z3498,Z3498⟩⟩,⟨⟨Z1009,(R (R (R Z5263 u79 79) u93 93) u112 112),Z1009,Z1009⟩,⟨Z1861,Z6410,Z1861,Z1861⟩,⟨(R u124 Z2663 124),Z7263,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5286 u79 79),Z1095,Z1095⟩,⟨Z1888,Z6510,Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7409 u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4632 u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1219,Z5474,Z1219,Z1219⟩,⟨Z2065,(R Z6827 u88 88),Z2065,Z2065⟩,⟨(R Z2864 u64 64),Z7490,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z489,Z4876,Z489,Z489⟩,⟨Z1413,(R Z5754 u96 96),Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z6969 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3183,(R Z7640 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z906,Z5038,Z906,Z906⟩,⟨(R u16 Z1637 16),(R (R Z6044 u70 70) u82 82),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2515 113),Z7135,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R (R Z5306 u79 79) u112 112),Z1111,Z1111⟩,⟨Z1962,Z6666,Z1962,Z1962⟩,⟨Z2773,(R (R Z7427 u82 82) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z330,(R Z4772 u79 79),Z330,Z330⟩,⟨(R u26 Z1309 26),(R (R Z5546 u96 96) u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2094,Z6871,Z2094,Z2094⟩,⟨(R u113 Z2924 113),Z7519,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4926 u79 79) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1487,(R Z5773 u96 96),Z1487,Z1487⟩,⟨(R u45 Z2312 45),(R Z6989 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R Z7658 u88 88),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128)⟩⟩,⟨⟨Z980,(R Z5207 u79 79),Z980,Z980⟩,⟨Z1770,(R Z6300 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z7198 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,Z7764,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4216 u79 79) u96 96),Z164,Z164⟩,⟨Z1154,(R Z5366 u93 93),Z1154,Z1154⟩,⟨Z2002,Z6735,Z2002,Z2002⟩,⟨Z2810,(R Z7447 u82 82),Z2810,Z2810⟩⟩,⟨⟨Z357,(R Z4797 u126 126),Z357,Z357⟩,⟨(R u26 Z1325 26),(R Z5668 u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2178,(R Z6915 u70 70),Z2178,Z2178⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7568 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z618,(R Z4956 u96 96),Z618,Z618⟩,⟨Z1573,(R Z5807 u112 112),Z1573,Z1573⟩,⟨Z2329,(R Z7013 u70 70),Z2329,Z2329⟩,⟨Z3388,(R Z7678 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z997,(R Z5250 u79 79),Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z6340 u82 82),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7240,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3710,Z7808,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z188,(R (R Z4513 u93 93) u96 96),Z188,Z188⟩,⟨Z1191,(R Z5401 u126 126),Z1191,Z1191⟩,⟨Z2048,Z6796,Z2048,Z2048⟩,⟨Z2835,(R Z7465 u82 82),Z2835,Z2835⟩⟩,⟨⟨Z386,(R (R Z4854 u93 93) u112 112),Z386,Z386⟩,⟨Z1391,(R (R Z5716 u93 93) u96 96),Z1391,Z1391⟩,⟨(R u43 Z2224 43),(R Z6950 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7599,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5010 u93 93) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1589,(R Z5853 u112 112),Z1589,Z1589⟩,⟨(R u16 Z2450 16),(R Z7074 u82 82),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3517,Z7709,Z3517,Z3517⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R Z5268 u79 79) u96 96),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1867,Z6426,Z1867,Z1867⟩,⟨(R u124 Z2668 124),Z7281,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3774,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,(R (R Z5273 u79 79) u96 96),Z1042,Z1042⟩,⟨Z1876,(R Z6458 u88 88),Z1876,Z1876⟩,⟨Z2677,(R Z7398 u82 82),Z2677,Z2677⟩⟩,⟨⟨Z193,(R Z4556 u96 96),Z193,Z193⟩,⟨(R Z1197 u88 88),(R Z5449 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,Z6812,Z2053,Z2053⟩,⟨Z2840,(R Z7472 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R Z4860 u96 96),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1397,(R Z5725 u93 93),Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R Z6956 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3108 45),Z7613,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z5016 u96 96) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1616,(R Z5970 u82 82),Z1616,Z1616⟩,⟨(R u49 Z2495 49),Z7086,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,Z7720,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1100,(R Z5292 u79 79),Z1100,Z1100⟩,⟨(R u109 Z1918 109),Z6540,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2745,(R Z7415 u82 82),Z2745,Z2745⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4703 u112 112) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1227,(R Z5494 u112 112),Z1227,Z1227⟩,⟨Z2072,Z6842,Z2072,Z2072⟩,⟨(R u128 Z2871 128),(R Z7503 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u78 Z503 78),Z4885,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1424 26),(R Z5760 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2270 107),(R (R Z6975 u70 70) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3235 u64 64),(R Z7646 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z957,(R Z5050 u112 112),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6068 u70 70),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),Z7161,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7745,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3984 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,Z5328,Z1130,Z1130⟩,⟨Z1972,(R (R Z6716 u70 70) u82 82),Z1972,Z1972⟩,⟨(R Z2784 u126 126),(R (R Z7432 u82 82) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z345,(R Z4777 u79 79),Z345,Z345⟩,⟨(R u26 Z1314 26),(R Z5577 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2101 u112 112),(R (R Z6889 u70 70) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2946,Z7534,Z2946,Z2946⟩⟩,⟨⟨Z594,(R Z4931 u79 79),Z594,Z594⟩,⟨(R u26 Z1520 26),(R (R Z5779 u96 96) u112 112),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2317 109),(R Z6996 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R Z7664 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z5220 u79 79) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1778,(R Z6308 u82 82),Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z7217,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3663,Z7774,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4236 u79 79) u112 112),Z176,Z176⟩,⟨Z1161,(R Z5375 u96 96),Z1161,Z1161⟩,⟨Z2020,(R Z6752 u88 88),Z2020,Z2020⟩,⟨Z2819,(R Z7453 u82 82),Z2819,Z2819⟩⟩,⟨⟨Z363,(R Z4816 u96 96),Z363,Z363⟩,⟨(R u26 Z1330 26),(R Z5693 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,(R (R Z6936 u70 70) u82 82),Z2202,Z2202⟩,⟨(R u107 Z3044 107),(R Z7574 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4973,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,(R Z5821 u126 126),Z1578,Z1578⟩,⟨(R u45 Z2335 45),(R Z7022 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z7688,Z3464,Z3464⟩⟩,⟨⟨Z1002,(R (R Z5256 u79 79) u126 126),Z1002,Z1002⟩,⟨Z1844,(R Z6356 u88 88),Z1844,Z1844⟩,⟨(R Z2650 u60 60),Z7249,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3719,Z7821,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5278 u79 79),Z1072,Z1072⟩,⟨Z1880,(R Z6476 u88 88),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z7402 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4569 u96 96) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1207,(R Z5465 u96 96),Z1207,Z1207⟩,⟨Z2058,(R Z6820 u88 88),Z2058,Z2058⟩,⟨Z2846,(R Z7477 u82 82),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),(R Z4864 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R Z5734 u93 93),Z1404,Z1404⟩,⟨(R u107 Z2235 107),(R Z6961 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),(R Z7633 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5021,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1623 u79 79) u96 96),(R Z5984 u88 88),(R (R Z1623 u79 79) u96 96),(R (R Z1623 u79 79) u96 96)⟩,⟨(R u113 Z2506 113),(R Z7110 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,Z7725,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R Z5297 u79 79),Z1104,Z1104⟩,⟨(R u109 Z1931 109),Z6562,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,(R Z7419 u82 82),Z2754,Z2754⟩⟩,⟨⟨Z310,Z4739,Z310,Z310⟩,⟨Z1296,Z5525,Z1296,Z1296⟩,⟨Z2079,Z6849,Z2079,Z2079⟩,⟨Z2878,(R Z7507 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z522 43),(R Z4897 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1448 124),(R Z5764 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2277 107),(R (R Z6979 u70 70) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3239 128),(R Z7650 u88 88),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z967,(R (R Z5197 u79 79) u93 93),Z967,Z967⟩,⟨Z1731,(R Z6174 u82 82),Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R (R Z7190 u82 82) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7754,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4084 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z5336,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1986,(R Z6721 u70 70),Z1986,Z1986⟩,⟨Z2795,(R Z7437 u82 82),Z2795,Z2795⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z4782 u79 79) u126 126),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R u26 Z1318 26),(R (R Z5658 u93 93) u112 112),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6893 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),Z7547,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z607,(R Z4936 u79 79),Z607,Z607⟩,⟨Z1528,(R (R Z5788 u96 96) u126 126),Z1528,Z1528⟩,⟨(R u109 Z2322 109),(R Z7003 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,(R Z7669 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z990,(R Z5229 u79 79),Z990,Z990⟩,⟨Z1782,(R Z6316 u82 82),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7230 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,Z7784,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z180,(R Z4296 u112 112),Z180,Z180⟩,⟨Z1167,(R (R Z5380 u96 96) u126 126),Z1167,Z1167⟩,⟨Z2029,(R Z6783 u82 82),Z2029,Z2029⟩,⟨Z2823,(R Z7457 u82 82),Z2823,Z2823⟩⟩,⟨⟨(R u16 Z367 16),(R Z4838 u93 93),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1382,(R (R Z5708 u93 93) u96 96),Z1382,Z1382⟩,⟨(R u43 Z2212 43),(R (R Z6940 u70 70) u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7582,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4991 u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1582,(R (R Z5830 u112 112) u126 126),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7029 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3491,Z7693,Z3491,Z3491⟩⟩,⟨⟨Z1006,(R (R Z5260 u79 79) u93 93),Z1006,Z1006⟩,⟨Z1856,(R Z6401 u88 88),Z1856,Z1856⟩,⟨(R u124 Z2659 124),Z7255,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3738,Z7837,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1091 u81 81),(R (R Z5283 u79 79) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1885,Z6494,Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z7406 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4584 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1211,(R Z5469 u96 96),Z1211,Z1211⟩,⟨Z2062,(R Z6824 u88 88),Z2062,Z2062⟩,⟨Z2853,(R Z7484 u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z475 26),(R Z4871 u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1410,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2239 107),(R Z6965 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3180 u64 64),(R Z7637 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z5029,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u16 Z1631 16),Z6010,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2511 113),Z7126,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,Z7734,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5302 u79 79),Z1108,Z1108⟩,⟨Z1955,Z6602,Z1955,Z1955⟩,⟨Z2764,(R (R Z7424 u82 82) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z324,(R Z4768 u79 79),Z324,Z324⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z5542 u96 96),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2087,Z6857,Z2087,Z2087⟩,⟨(R u49 Z2902 49),Z7512,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4922 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,(R (R Z5769 u96 96) u112 112),Z1467,Z1467⟩,⟨(R u45 Z2301 45),(R Z6986 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3246 128),(R Z7655 u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z971,(R (R Z5203 u79 79) u112 112),Z971,Z971⟩,⟨Z1756,Z6212,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z7194 u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,Z7760,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z4200 u79 79),Z141,Z141⟩,⟨Z1151,(R Z5358 u112 112),Z1151,Z1151⟩,⟨(R Z1994 u70 70),(R Z6725 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2804,(R Z7442 u82 82),Z2804,Z2804⟩⟩,⟨⟨Z354,(R Z4789 u96 96),Z354,Z354⟩,⟨(R u26 Z1322 26),(R Z5664 u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2175,(R Z6907 u70 70),Z2175,Z2175⟩,⟨(R u43 Z3019 43),Z7559,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z615,Z4945,Z615,Z615⟩,⟨(R u26 Z1537 26),(R Z5797 u112 112),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2326 109),(R Z7010 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R Z7674 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z994,(R (R Z5247 u79 79) u93 93),Z994,Z994⟩,⟨(R u107 Z1815 107),(R Z6330 u82 82),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z7235 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3696,Z7800,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z185,(R Z4404 u112 112),Z185,Z185⟩,⟨Z1188,(R Z5388 u126 126),Z1188,Z1188⟩,⟨Z2044,(R Z6788 u82 82),Z2044,Z2044⟩,⟨Z2831,(R Z7462 u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z371 16),(R Z4847 u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1388,(R (R (R Z5712 u93 93) u96 96) u112 112),Z1388,Z1388⟩,⟨(R u43 Z2217 43),(R (R Z6944 u70 70) u82 82),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3093 124),Z7591,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5002 u93 93) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,(R (R Z5845 u112 112) u126 126),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7070 u82 82) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,Z7703,Z3501,Z3501⟩⟩,⟨⟨Z1023,(R (R Z5264 u79 79) u93 93),Z1023,Z1023⟩,⟨Z1862,Z6418,Z1862,Z1862⟩,⟨(R u124 Z2665 124),Z7266,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3830,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1096,(R (R Z5287 u79 79) u112 112),Z1096,Z1096⟩,⟨Z1889,Z6514,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R (R Z7411 u82 82) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4656 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1220,(R Z5476 u112 112),Z1220,Z1220⟩,⟨Z2066,Z6833,Z2066,Z2066⟩,⟨(R Z2865 u64 64),Z7496,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4878 u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1414 26),(R Z5755 u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2244 43),(R (R Z6971 u70 70) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3184 u64 64),(R Z7641 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z936,(R Z5042 u112 112),Z936,Z936⟩,⟨(R u16 Z1639 16),(R Z6050 u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2516 113),Z7139,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z7741,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1112,(R (R Z5308 u79 79) u126 126),Z1112,Z1112⟩,⟨Z1964,Z6668,Z1964,Z1964⟩,⟨Z2776,(R (R Z7428 u82 82) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z332,(R (R Z4773 u79 79) u93 93),Z332,Z332⟩,⟨(R u26 Z1310 26),(R Z5547 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2096 u112 112),Z6872,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2928 113),Z7523,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4927 u79 79) u96 96),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1488,(R (R Z5774 u96 96) u112 112),Z1488,Z1488⟩,⟨(R u109 Z2313 109),(R Z6990 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R Z7660 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z981,(R (R Z5211 u79 79) u93 93),Z981,Z981⟩,⟨Z1771,(R (R Z6301 u82 82) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z7199 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3652,Z7766,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z172,(R Z4220 u79 79),Z172,Z172⟩,⟨Z1155,(R (R Z5368 u93 93) u112 112),Z1155,Z1155⟩,⟨Z2006,(R Z6736 u88 88),Z2006,Z2006⟩,⟨Z2811,(R Z7448 u82 82),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z358 16),(R Z4803 u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1326 26),(R (R Z5670 u96 96) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2180,(R (R Z6932 u70 70) u82 82),Z2180,Z2180⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7569 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4961 u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1574,(R (R Z5809 u112 112) u126 126),Z1574,Z1574⟩,⟨(R u45 Z2330 45),(R Z7014 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3390,(R Z7679 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z998,(R Z5251 u79 79),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z6342 u82 82),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z7242,Z2626,Z2626⟩,⟨Z3712,Z7809,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4515 u93 93) u96 96),Z189,Z189⟩,⟨Z1193,(R Z5403 u112 112),Z1193,Z1193⟩,⟨Z2049,Z6800,Z2049,Z2049⟩,⟨Z2836,(R Z7466 u82 82),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4855 u93 93),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1392,(R Z5718 u93 93),Z1392,Z1392⟩,⟨(R u43 Z2225 43),(R Z6951 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7601,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u16 Z784 16),(R Z5012 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1590,(R (R Z5855 u112 112) u126 126),Z1590,Z1590⟩,⟨(R u16 Z2453 16),(R Z7075 u82 82),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3519,Z7710,Z3519,Z3519⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R (R Z5269 u79 79) u96 96),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1869,Z6430,Z1869,Z1869⟩,⟨(R u124 Z2669 124),Z7283,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26109 ok26109)
