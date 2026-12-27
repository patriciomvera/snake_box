import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288798419763216) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 116558836432926) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412128261) (lf 6494019600652427411464) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789388489) (lf 1153055656971763762) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110511187435657) (lf 13087801408) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884139) (lf 102266124582956) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929432590) (lf 140753863868428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243)) (node (node (lf 1220629) (lf 16107724920) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 12483231802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 130853695766576) (lf 974871) (lf 974871)) (lf 3293443)) (node (node (lf 120958896783508) (lf 756688308603781144) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115557187757) (lf 102262903865402) (lf 106115557187757) (lf 106115557187757)) (node (lf 12986944728738600517712) (lf 1153025969217847332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 8265096195010743402526) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 9529573388) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 7674728343549600366652) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 983075) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 900814491527741484) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 1153018271159943182) (lf 53331750412361) (lf 53331750412361)) (lf 8121147507)) (node (node (lf 2080563207) (lf 774698303832293392) (lf 2080563207) (lf 2080563207)) (node (lf 31339772715033) (lf 13422788680) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 129754989428796) (lf 5973385241) (lf 5973385241)) (lf 3375385)) (node (node (lf 104464276177038) (lf 113259898847256) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115691405495) (lf 131955220774990) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 9002866883166711824422) (lf 1925351) (lf 1925351)) (lf 3424597))) (node (node (node (lf 4764803079) (lf 954870333990141982) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 11274911784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311039013001) (lf 16375513100) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175194343) (lf 1153035866970128452) (lf 16175194343) (lf 16175194343))) (node (node (lf 113810124972175) (lf 107214866579514) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 100063611633710) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353681) (lf 101166076067876) (lf 132506252353681) (lf 132506252353681)) (lf 2056315)) (node (node (lf 10330573028832560988180) (lf 9664299024) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 16107962464) (lf 1531963) (lf 1531963)) (node (lf 778267) (lf 17181769832) (lf 778267) (lf 778267)) (lf 3326247)) (node (node (lf 1026915284316102818) (lf 1080973871932833816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11806208975238779568176) (lf 950357389721616432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 8707709972986590625834) (lf 7315693637) (lf 7315693637)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 1335342) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 131952670244904) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 1062942977795899404) (lf 44535388921925) (lf 44535388921925)) (lf 132507057856689)) (node (node (lf 10035389090457605750792) (lf 109964249989192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 97867943788586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249001711)) (node (node (lf 2080595987) (lf 131951059632144) (lf 2080595987) (lf 2080595987)) (node (lf 105015911211163) (lf 131953610129462) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 6789194542823244169252) (lf 2056347) (lf 2056347)) (lf 3522875)) (node (node (lf 1035927981061849222) (lf 6715389548831227346974) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595545776) (lf 93467615510536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 1153024870511509552) (lf 16040927463) (lf 16040927463)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 878301992559493136) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 10604216350) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 7010555456314998652936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992019110461608) (lf 8781505964177399201848) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7379382255801213173892) (lf 1597516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907620) (lf 116559775957036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858267791) (lf 114358739402766) (lf 114912858267791) (lf 114912858267791)) (lf 66528306159701)) (node (node (lf 1243039678052057092) (lf 5829855753602429288464) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 113262583201856) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 104465550524466) (lf 2023641) (lf 2023641)) (lf 3293449)) (node (node (lf 1302559) (lf 774702706844860440) (lf 1302559) (lf 1302559)) (node (lf 105565801365676) (lf 1080980472223924296) (lf 105565801365676) (lf 105565801365676)) (node (lf 1585320401457315920) (lf 1153051257985663012) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 131954482806808) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 131951999516702) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259986953) (lf 11006148620) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 8707908141265799938108) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217707533) (lf 1015843) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810447) (lf 12214255662) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388905489) (lf 1153022669206519822) (lf 44535388905489) (lf 44535388905489)) (lf 2023667)) (node (node (lf 10268893319) (lf 8264916043329066860560) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 1966156) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 129755123646526) (lf 8120901705) (lf 8120901705)) (lf 3490073)) (node (node (lf 352291) (lf 10201530392) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 116556555026516) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 6567833617236861780010) (lf 1990891) (lf 1990891)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 89620801880094) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578930204834) (lf 16107503656) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560226109437932765320) (lf 828752495148040204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192107241) (lf 1153055658985029712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600770206283894702214) (lf 107215269232704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 131953878057006) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 127554355527716) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2056427)) (node (node (lf 84122774184073) (lf 16107307024) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487963) (lf 1966204) (lf 33539064487963) (lf 33539064487963)) (node (lf 614427) (lf 6789149506826970382372) (lf 614427) (lf 614427)) (lf 3178801)) (node (node (lf 1368103) (lf 83570937397272) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452080) (lf 140750642372676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 9003074050948594499626) (lf 15638241477) (lf 15638241477)) (lf 3195235))) (node (node (node (lf 79791760605864921497911300) (lf 13086851118) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 927833890537193512) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1044931877552914444) (lf 44535388872717) (lf 44535388872717)) (lf 141303419314385)) (node (node (lf 114910844559503) (lf 116561319460940) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619585683) (lf 116560447045686) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834406084) (lf 107763548586026) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140754267586798)) (node (node (lf 1269907) (lf 1008885489422041104) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 8265006138411358617658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 8707655926492527198244) (lf 6510321741) (lf 6510321741)) (lf 3375425)) (node (node (lf 22542605918217) (lf 7600833264370896437278) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620096901296) (lf 104462731952136) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 1153025970023153712) (lf 16040911015) (lf 16040911015)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 1008913528579162128) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 819742001921966110) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 9002839845076273135624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 1153029269094957112) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399556) (lf 14228414548) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189349415) (lf 11543740460) (lf 26941189349415) (lf 26941189349415)) (node (lf 936862535504150670) (lf 6125057700878335901710) (lf 936862535504150670) (lf 936862535504150670)) (lf 13724936101522781798484)) (node (node (lf 14295441557) (lf 684626316250775568) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 12885884992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 104465953177656) (lf 2023623) (lf 2023623)) (lf 3375377)) (node (node (lf 10551960982613777399822) (lf 927825091356901400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 131955220398156) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589652176) (lf 6789194543922755797030) (lf 140752589652176) (lf 140752589652176)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 878294296917508126) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 11274666024) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 12348489740) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152620) (lf 1153055657642852412) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43432789811215) (lf 878304194132918326) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189365801) (lf 622638) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178595529) (lf 1153035863346249742) (lf 132505178595529) (lf 132505178595529)) (lf 16577781943)) (node (node (lf 12282224791) (lf 954842291477266448) (lf 12282224791) (lf 12282224791)) (node (lf 101717107875993) (lf 123159127523406) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 129755526299716) (lf 14564368585) (lf 14564368585)) (lf 3440927)) (node (node (lf 1400995) (lf 7822239225953552613400) (lf 1400995) (lf 1400995)) (node (lf 12819325087) (lf 14161412144) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 8707655929791062081578) (lf 1990819) (lf 1990819)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 878301994170105896) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8264961092519480180776) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 140748494503948) (lf 5302231115) (lf 5302231115)) (lf 141303419363561)) (node (node (lf 927828394254614662) (lf 107215269593152) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751733905) (lf 16106749998) (lf 106114751733905) (lf 106114751733905)) (node (lf 942163) (lf 96768163708966) (lf 942163) (lf 942163)) (lf 68727329366077)) (node (node (lf 119309428007061) (lf 819734305072136208) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550665754) (lf 837769594302578742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810635) (lf 6567806592340562624548) (lf 1810635) (lf 1810635)) (lf 3227955)) (node (node (lf 88859811120682653817520134) (lf 1008889887468552216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 9126903816) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 7231952435987167510576) (lf 15906676901) (lf 15906676901)) (lf 3228009))) (node (node (node (lf 92919001325703) (lf 13087244334) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 1008898683561574440) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 1062950674377408524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9445818464107210014896)) (node (node (lf 936845489248256136) (lf 13087244364) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089971177395601554) (lf 12214829110) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 17181261866) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 137455464202430)) (node (node (lf 10671579275) (lf 711652307095502872) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 954865381221695546) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 8560118002699601379364) (lf 8389369933) (lf 8389369933)) (lf 3522881)) (node (node (lf 57727649128487) (lf 131951998910494) (lf 57727649128487) (lf 57727649128487)) (node (lf 614467) (lf 6125057697579801018376) (lf 614467) (lf 614467)) (node (lf 66527500755017) (lf 9003074054247129382960) (lf 66527500755017) (lf 66527500755017)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 1335435) (lf 1335435)) (node (lf 128104984289447) (lf 1080969474288910366) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 8560226073697495678984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 1153055657374416952) (lf 16846282987) (lf 16846282987))) (node (node (lf 5033517067) (lf 15033172035) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 837764096744439852) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 6789167509130851991566) (lf 1712209) (lf 1712209)) (lf 134706416615636)) (node (node (lf 1237015) (lf 711647914283483152) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 134152767569976) (lf 1777753) (lf 1777753)) (lf 3358995)) (node (node (lf 105014031999119) (lf 102264782405656) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 16107110476) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 1153018272770555942) (lf 1925349) (lf 1925349)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 819744752982736926) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 100066832859176) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 13959299084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957302001836) (lf 1153049060707205182) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 87420906365067) (lf 1008913531129298998) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189333009) (lf 1966126) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178595473) (lf 129752305074196) (lf 132505178595473) (lf 132505178595473)) (lf 13872496543863466164280)) (node (node (lf 31337759301641) (lf 100065222246416) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897432) (lf 123159530176596) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564270233) (lf 134154378182736) (lf 14564270233) (lf 14564270233)) (lf 3227941)) (node (node (lf 10773348921001831055364) (lf 7822257240352062128152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260913) (lf 12751462462) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315726437) (lf 6936804527508742930474) (lf 7315726437) (lf 7315726437)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 837761897989619752) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 792726996127137804) (lf 15772278987) (lf 15772278987)) (lf 141303419363505)) (node (node (lf 26939175854089) (lf 954873085252239432) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446778294416) (lf 131956428505134) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 129753513033766) (lf 1990867) (lf 1990867)) (lf 14020088513050138345532)) (node (node (lf 7969822186296669536392) (lf 1080966174814453776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105016045559979) (lf 100063611813942) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056403) (lf 8707628904894762926116) (lf 2056403) (lf 2056403)) (lf 3424567)) (node (node (lf 819747502366670982) (lf 1080956280149180446) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197728441) (lf 78074452492296) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 7231970450385677025328) (lf 7449944167) (lf 7449944167)) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 13087719478) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723149) (lf 11543101484) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 140750105313292) (lf 1695823) (lf 1695823)) (lf 7852679219)) (node (node (lf 10134659219) (lf 116561319788628) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 113262180548666) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 104465416306736) (lf 680007) (lf 680007)) (lf 141303419248833)) (node (node (lf 12684845205) (lf 711652312061558808) (lf 12684845205) (lf 12684845205)) (node (lf 68723839311917) (lf 1008908579166224442) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 8560136017098110894116) (lf 794719) (lf 794719)) (lf 3342661)) (node (node (lf 31339370061861) (lf 105563719991326) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 6494001586253917896712) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1153055656837546032) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774708755769425936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 6936741458422261956616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 8707709980683172020280) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261177481) (lf 13423108168) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511141) (lf 105564659515436) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 91268994875406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846315699)) (node (node (lf 46730922074131) (lf 16107462780) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104703966975552176150) (lf 12483264570) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 134152230699056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3318163)) (node (node (lf 14765490330) (lf 94568200896536) (lf 14765490330) (lf 14765490330)) (node (lf 12953559227) (lf 131954817728584) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517712) (lf 8560226089090658467876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375433))) (node (node (node (lf 1089541) (lf 900827138058944536) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 1080987066475216926) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 828740400519954444) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 9002893916859104002108) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 1335416) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 900814491796176940) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523123217) (lf 7231952417295469838350) (lf 44535523123217) (lf 44535523123217)) (lf 8121147495)) (node (node (lf 3691241495) (lf 94567664025616) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136297) (lf 13825065036) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288969) (lf 17181409340) (lf 6510288969) (lf 6510288969)) (lf 3408153)) (node (node (lf 855771350710796430) (lf 116558433779736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405471) (lf 1008922872817385556) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 1153025969352065062) (lf 1990887) (lf 1990887)) (lf 3473749))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 2617368583) (lf 2617368583)) (node (lf 102815948431499) (lf 113260972589096) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 2097164) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194319) (lf 1153055658179723332) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124955787) (lf 954870335869190202) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215841098488869093392) (lf 900822184887795758) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898670280) (lf 103365099356196) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389615723)) (node (node (lf 84628054252196339615170568) (lf 113259361976336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638710399027) (lf 15033368672) (lf 34638710399027) (lf 34638710399027)) (node (lf 680011) (lf 134156257230956) (lf 680011) (lf 680011)) (lf 3162411)) (node (node (lf 8412490009117514285188) (lf 900803496411463704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 950360688256548912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 1153024870108856362) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 548910) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723179) (lf 92367298854952) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162635) (lf 140748897206284) (lf 59928820162635) (lf 59928820162635)) (lf 141303419347153)) (node (node (lf 10035389090457605734408) (lf 109964250021960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 63225610002451) (lf 109963377180726) (lf 63225610002451) (lf 63225610002451)) (node (lf 102762089264516544363790356) (lf 101166478721066) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249001663)) (node (node (lf 2080595979) (lf 7822347307946563190800) (lf 2080595979) (lf 2080595979)) (node (lf 138001528610987) (lf 131953610162230) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126020867216195738) (lf 6936768495413189017636) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3178813)) (node (node (lf 1384489) (lf 6862963501421172195358) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 96766150443016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 8707718983484380266544) (lf 16577798375) (lf 16577798375)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 878304191582781456) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 8264961087021922041886) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276696404162) (lf 8560081958509419560968) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1049465172316979368) (lf 9002866893062316474424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454313395251101828) (lf 13825761358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877965025450) (lf 123156845821996) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 131405666967695) (lf 130851414065166) (lf 131405666967695) (lf 131405666967695)) (lf 68727597867109)) (node (node (lf 10268876947) (lf 83572547584016) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 116561118134336) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 129754318340146) (lf 1777815) (lf 1777815)) (lf 3326217)) (node (node (lf 34636696870927) (lf 774702707113295896) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 1080987069293789256) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 1153055656032239652) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 107212585238552) (lf 4630585349) (lf 4630585349)) (node (lf 128105521225897) (lf 131951999549470) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 11140382732) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 9003056046445689634876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652990688889487364) (lf 1335420) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 12482723886) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 7674701296663068655630) (lf 53331750395921) (lf 53331750395921)) (lf 16577880247)) (node (node (lf 12282175639) (lf 1080958478232944656) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 983116) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 130854635290686) (lf 5973286937) (lf 5973286937)) (lf 3522841)) (node (node (lf 417827) (lf 10201563160) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 131956428701792) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 6789194546121779052586) (lf 1925315) (lf 1925315)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 107212987924510) (lf 10134560903) (lf 10134560903)) (node (lf 1053936882281627786) (lf 11275272232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 846766893925957644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303419363565) (lf 9003074085033454960744) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 927820697673220230) (lf 954870336271843392) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106114751766673) (lf 102262903357486) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898621072) (lf 129753378816036) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056379)) (node (node (lf 101715094462613) (lf 9664659472) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624059232307) (lf 1015928) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007643) (lf 8560036937906308562980) (lf 1007643) (lf 1007643)) (lf 3211569)) (node (node (lf 30239724216359) (lf 927825094444171288) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421881) (lf 140751447679056) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241445) (lf 1153055656434892842) (lf 15638241445) (lf 15638241445)) (lf 3309923))) (node (node (node (lf 79791760605869319544422404) (lf 16107462702) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 8265096200508301541416) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 1062946276330831884) (lf 59928820162573) (lf 59928820162573)) (lf 141303419314353)) (node (node (lf 96766755192968) (lf 123158389325900) (lf 96766755192968) (lf 96766755192968)) (node (lf 133603213598867) (lf 123157516910646) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117540287063797563540) (lf 127554758180906) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140754267586750)) (node (node (lf 1269899) (lf 131951059992592) (lf 1269899) (lf 1269899)) (node (lf 9224227824150619963546) (lf 8265042167208377647162) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402717) (lf 9002803831672416895012) (lf 8389402717) (lf 8389402717)) (lf 3408193)) (node (node (lf 57727112241189) (lf 1080958479172468766) (lf 57727112241189) (lf 57727112241189)) (node (lf 1597507) (lf 107761266884616) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 9002893910262034235440) (lf 16577781927) (lf 16577781927)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 131954482741264) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 837756397210255390) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 1153022668803866632) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 9002947957855609290808) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 14227767363) (lf 1138699) (lf 1138699)) (node (lf 34637904994347) (lf 6863008545114027376684) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071971074416656526) (lf 6272640660667535507470) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 134706416615636)) (node (node (lf 117108257235077) (lf 684626316519211024) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 12885917760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 114361557975096) (lf 1630359) (lf 1630359)) (lf 3440913)) (node (node (lf 10551960982613777367054) (lf 954846689523777560) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211759) (lf 1008922871206674508) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589619408) (lf 7010555472807673069606) (lf 140752589619408) (lf 140752589619408)) (lf 3490125))) (node (node (node (lf 13221568645) (lf 107212987285534) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 1008898681950552104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877828) (lf 12616957964) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080994218402152620) (lf 8560226103384309628990) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43433863553039) (lf 900827140072210486) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622125) (lf 13825065006) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858284177) (lf 1153055654555844622) (lf 114912858284177) (lf 114912858284177)) (lf 66528440295481)) (node (node (lf 12282159239) (lf 1008885487811018768) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 16107814990) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 134153572876356) (lf 14564368537) (lf 14564368537)) (lf 3473695)) (node (node (lf 1466531) (lf 819738703387082776) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 11811938352) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 9002803834970951778346) (lf 1597603) (lf 1597603)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 819747499211669544) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181279307) (lf 792724797103849484) (lf 7181279307) (lf 7181279307)) (lf 132507192074449)) (node (node (lf 1187857) (lf 107215269625920) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 954876376337989678) (lf 132504104607913) (lf 132504104607913)) (node (lf 679955) (lf 101166210285606) (lf 679955) (lf 679955)) (lf 14020088513050675347548)) (node (node (lf 828746454143238280) (lf 819734305340571664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550600218) (lf 837769594571014198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056413) (lf 6789167521225479897124) (lf 2056413) (lf 2056413)) (lf 3309875)) (node (node (lf 100616656707719) (lf 131951596863512) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744825) (lf 747672307484426248) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 8560118009296671146032) (lf 16443547845) (lf 16443547845)) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 12214255651) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124849165) (lf 131952670605352) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 1098979471933243404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9445818464107209818288)) (node (node (lf 114361021636744) (lf 1008922877850550356) (lf 114361021636744) (lf 114361021636744)) (node (lf 1089973376418857106) (lf 105565599039546) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729159) (lf 97868346441776) (lf 729159) (lf 729159)) (lf 17248952545)) (node (node (lf 12550660251) (lf 86871619387416) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026797) (lf 1008908577555447866) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 8707691955289546227748) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 31338833174537) (lf 86869740470302) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 6493992579054663139336) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 1153051258790969392) (lf 66527500738633) (lf 66527500738633)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 900806795214782494) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 1153035862943596552) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 8707718990081450033212) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 15033983072) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 900814488574951468) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 6567833601843698991118) (lf 44535523156041) (lf 44535523156041)) (lf 134706416615636)) (node (node (lf 2080579607) (lf 92368640737296) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558569) (lf 123158724870216) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 17181376568) (lf 6510288981) (lf 6510288981)) (lf 3178773)) (node (node (lf 87421510402190) (lf 105563317338136) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638576148511) (lf 16107143244) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 8560118003799113007142) (lf 1990885) (lf 1990885)) (lf 3539279))) (node (node (node (lf 882795696851320965) (lf 878301993499017246) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 32438747504683) (lf 102265856147496) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614601) (lf 15570108428) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 9003074061943710777406) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431691) (lf 107214598504502) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416622097) (lf 983086) (lf 35737416622097) (lf 35737416622097)) (node (lf 132506252353737) (lf 91270471270436) (lf 132506252353737) (lf 132506252353737)) (lf 13872496543863466033208)) (node (node (lf 31337759285257) (lf 102264245534736) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040758936) (lf 16107864148) (lf 101717040758936) (lf 101717040758936)) (node (lf 761931) (lf 17181573200) (lf 761931) (lf 761931)) (lf 3326245)) (node (node (lf 95119098552453) (lf 1080966175351324696) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356228145) (lf 16376291444) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 8560118005998136262698) (lf 7852597349) (lf 7852597349)) (lf 3408225))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 900812289551695912) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 828755793682972684) (lf 13893197963) (lf 13893197963)) (lf 132507191877809)) (node (node (lf 26939175837705) (lf 1008916280780783688) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080969475564863656) (lf 16107110446) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728659) (lf 130853024677926) (lf 1728659) (lf 1728659)) (lf 14020088509751603462204)) (node (node (lf 972878684850667656) (lf 837748703850086416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001528627387) (lf 1080977172481032246) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728667) (lf 9002776810074652622884) (lf 1728667) (lf 1728667)) (lf 3506487)) (node (node (lf 1035927981128999074) (lf 756691606870229022) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197728433) (lf 6272532570977943535624) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274567) (lf 7674692308155511570480) (lf 7047274567) (lf 7047274567)) (lf 3309941))) (node (node (node (lf 110511187370117) (lf 12483584058) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292645) (lf 1008900880973807660) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 140750239547404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577896691)) (node (node (lf 12013707411) (lf 131956429316192) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 116560715481146) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 114361021104176) (lf 679959) (lf 679959)) (lf 141303352131776)) (node (node (lf 14832607381) (lf 711652312329994264) (lf 14832607381) (lf 14832607381)) (node (lf 1423172670715281452) (lf 1008908579434659898) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778319) (lf 8707709969688055742500) (lf 778319) (lf 778319)) (lf 3162439)) (node (node (lf 26940786647049) (lf 109961766567966) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 6789149491433807593480) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751456828358694338600) (lf 8707709977384637136946) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 16107421726) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 7010528434717234380808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789159081) (lf 9002857885863061717048) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 96766553096206) (lf 114912858300615) (lf 114912858300615)) (lf 2007157)) (node (node (lf 46730922074117) (lf 16107724924) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 17181311024) (lf 1777875) (lf 1777875)) (lf 3547567)) (node (node (lf 120958896783508) (lf 6715389545532692463640) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685107373) (lf 1080977173688991816) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457348696) (lf 8707908128071660404772) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408201))) (node (node (node (lf 872488965) (lf 107212584878104) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 1008893186003435550) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 855761998686830604) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 8560226102284798001212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 909820593553129611) (lf 983107) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34637770743823) (lf 131952938680364) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412305) (lf 8560117990604973473806) (lf 53331750412305) (lf 53331750412305)) (lf 8121147447)) (node (node (lf 10268893331) (lf 7379472327789397770256) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 14227767372) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967257) (lf 114361960628286) (lf 8120967257) (lf 8120967257)) (lf 3424537)) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 131955623395412) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 8560226090190170095654) (lf 1892547) (lf 1892547)) (lf 3490133))) (node (node (node (lf 4764852231) (lf 131954482855966) (lf 4764852231) (lf 4764852231)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 765702099425329164) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911055) (lf 8707908152260916215888) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124955783) (lf 131954483085370) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766697) (lf 927843783054671918) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322158224) (lf 104464611000356) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8389615675)) (node (node (lf 10330573028832560988168) (lf 116557896908816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638710399019) (lf 15033401440) (lf 34638710399019) (lf 34638710399019)) (node (lf 679963) (lf 17181868148) (lf 679963) (lf 679963)) (lf 3244331)) (node (node (lf 1026913085091496068) (lf 900803496679899160) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702576) (lf 140749837066296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 8707718980185845383210) (lf 15906709733) (lf 15906709733)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 1597486) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 8265069178910537269288) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 828759092217905164) (lf 59928551710789) (lf 59928551710789)) (lf 141303419347121)) (node (node (lf 97316511015049) (lf 113262784528460) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289920813158002606098) (lf 12214435894) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632852) (lf 103365502009386) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248936127)) (node (node (lf 3959676955) (lf 1080977169930895376) (lf 3959676955) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 100063880609846) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 7010555471708161441828) (lf 1810525) (lf 1810525)) (lf 3244349)) (node (node (lf 26940786663461) (lf 7379472335485979164702) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151792) (lf 101164197019656) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 8781505959779352690736) (lf 15638257863) (lf 15638257863)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 1080963976730689566) (lf 97318121824421) (lf 97318121824421)) (node (lf 954873085387358340) (lf 7231952413996934955016) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1080992019110232232) (lf 1153025970560024632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379454317793297612932) (lf 13826023502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763674276) (lf 16107536428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405532717199) (lf 134149948997646) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867093)) (node (node (lf 14295408787) (lf 6862873421732043227152) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 17181327410) (lf 2023635) (lf 2023635)) (lf 3195149)) (node (node (lf 10551960965571011592206) (lf 10200924184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 131954818089032) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844560) (lf 6789167522324991524902) (lf 123709823844560) (lf 123709823844560)) (lf 3539273))) (node (node (node (lf 4630683653) (lf 89620399226904) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 86869741076510) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 11408850956) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 9003074060844199149628) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 1015875) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 12885426222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750363153) (lf 8707718964792682594318) (lf 53331750363153) (lf 53331750363153)) (lf 2023655)) (node (node (lf 10671546515) (lf 774698308798349328) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719529) (lf 1015884) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901657) (lf 134153170223166) (lf 8120901657) (lf 8120901657)) (lf 3359007)) (node (node (lf 1351843) (lf 7379517368183718068248) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 16107143288) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 6936768498711723900970) (lf 1925283) (lf 1925283)) (lf 3473751))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 11275305000) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 1044925280483049484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192107217) (lf 1153055660864077932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 927828394321764490) (lf 1008913531800387648) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132504104607917) (lf 1008911876090232878) (lf 132504104607917) (lf 132504104607917)) (node (lf 696403) (lf 17181212708) (lf 696403) (lf 696403)) (lf 16846315707)) (node (node (lf 101715094462601) (lf 9664692240) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 837769591349788726) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 1153012775078117412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162419)) (node (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691421873) (lf 1099008065611399276) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 8707664940288851722288) (lf 16443613413) (lf 16443613413)) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 16107724846) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350157) (lf 1080980470076440616) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 140749299908620) (lf 59928551661581) (lf 59928551661581)) (lf 132506789224625)) (node (node (lf 114358941237384) (lf 16107724876) (lf 114358941237384) (lf 114358941237384)) (node (lf 837769598262853778) (lf 16107618358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406036) (lf 129753781469226) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140754267521214)) (node (node (lf 1532059) (lf 131951060025360) (lf 1532059) (lf 1532059)) (node (lf 9224218816401005428890) (lf 1080973874214535226) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 1153018272636338212) (lf 6241820749) (lf 6241820749)) (lf 3440961)) (node (node (lf 31339370061863) (lf 10603577374) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 129751499767816) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1153029268558086192) (lf 15503777959) (lf 15503777959)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 107212048367632) (lf 1597575) (lf 1597575)) (node (lf 101716705222823) (lf 7600896314765679738910) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 1153024867827154952) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 9003056044246666379320) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 7379517379178834346028) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071971074416623758) (lf 6789149494732342476814) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16443654372)) (node (node (lf 14295408773) (lf 6346391609265000529936) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 13422395464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 127555697705016) (lf 2023575) (lf 2023575)) (lf 3457297)) (node (node (lf 86441664369572064459407374) (lf 83571205586968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 131956428505164) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 8560081975002093977638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123400) (lf 92367030173736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135164195684672269221896) (lf 12751192076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131957302050988) (lf 9002947961154144174142) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 43433863667727) (lf 107214598144054) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365777) (lf 14227767342) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353743) (lf 93468420816916) (lf 132506252353743) (lf 132506252353743)) (lf 66528306077753)) (node (node (lf 6715326495144419672198) (lf 131951059386384) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495894168) (lf 13825409102) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 127557308317776) (lf 15101272265) (lf 15101272265)) (lf 3490079)) (node (node (lf 1351717) (lf 7379535382582227583000) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 12348710968) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1153018273038991402) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440987))) (node (node (node (lf 13355835527) (lf 131954482937896) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350187) (lf 8264979106917989695528) (lf 33538393350187) (lf 33538393350187)) (node (lf 5167996939) (lf 828753594659684364) (lf 5167996939) (lf 5167996939)) (lf 132507192074417)) (node (node (lf 9346855575561) (lf 109964249628744) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030800529) (lf 1008919572671741998) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745107) (lf 104464745218086) (lf 1745107) (lf 1745107)) (lf 14020088513050675347516)) (node (node (lf 972861642219094152) (lf 7600896307069098344464) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124557991190806554) (lf 1080973873946099766) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 6936741473815424745508) (lf 1810587) (lf 1810587)) (lf 3326259)) (node (node (lf 127005875314855) (lf 131951596896280) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744817) (lf 792708304429219848) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 8707691961886615994416) (lf 16443547813) (lf 16443547813)) (lf 3342697))) (node (node (node (lf 84122371432581) (lf 12215148598) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723173) (lf 131952670638120) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 1044938474622779404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445818464106941382832)) (node (node (lf 3422724115) (lf 131955624009812) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 109963645616186) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974937) (lf 101166881374256) (lf 974937) (lf 974937)) (lf 17248952513)) (node (node (lf 12550627475) (lf 7600770210677578252312) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 102262635069498) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843421) (lf 9002839860469435924516) (lf 1843421) (lf 1843421)) (lf 3178821)) (node (node (lf 57728185999399) (lf 100066161770526) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 8560027915313891016712) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 9003083061446384140336) (lf 66527500509225) (lf 66527500509225)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 131951999156254) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 1153049057083326472) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 9002866895261339729980) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 1966243) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 7822320301741961707564) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 6789194530728616263694) (lf 53331750412365) (lf 53331750412365)) (lf 16443539668)) (node (node (lf 3691192343) (lf 1080956279209656336) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 16107765832) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 104466221613116) (lf 5973385289) (lf 5973385289)) (lf 3195157)) (node (node (lf 104464276209814) (lf 109961363914776) (lf 104464276209814) (lf 104464276209814)) (node (lf 34638576082975) (lf 1080980472626577486) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 9002839861568947552294) (lf 1876163) (lf 1876163)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 900827138461597726) (lf 1006706695) (lf 1006706695)) (node (lf 25841543503883) (lf 105564391079976) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107132035269) (lf 15838576652) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194347) (lf 1153055657777070142) (lf 16175194347) (lf 16175194347))) (node (node (lf 87420906365063) (lf 107214598537270) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 1015854) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 93469494558756) (lf 123709085524113) (lf 123709085524113)) (lf 13872496543862660726840)) (node (node (lf 10330428896601853558792) (lf 105562780467216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495894168) (lf 14228062292) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007709) (lf 129757942218856) (lf 1007709) (lf 1007709)) (lf 3162407)) (node (node (lf 125905692598437) (lf 837753101896597528) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 2097235) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 8707691958588081111082) (lf 7047258181) (lf 7047258181)) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 837764099630121004) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 8265042157312772997160) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 846770192460890124) (lf 15772246155) (lf 15772246155)) (lf 141303419347177)) (node (node (lf 10035389073414974177288) (lf 131954818441288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1080969475564830864) (lf 8322482222) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1744981) (lf 17181229094) (lf 1744981) (lf 1744981)) (lf 17249034487)) (node (node (lf 972878684850651272) (lf 1080973871395962896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103916399648939) (lf 1080980471015964726) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056395) (lf 1153014974101405732) (lf 2056395) (lf 2056395)) (lf 3359035)) (node (node (lf 1035920284480454790) (lf 756691607138664478) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197695665) (lf 6493893499862860808200) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274535) (lf 8707709976285125509168) (lf 7047274535) (lf 7047274535)) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 13087752250) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577771) (lf 94566053429292) (lf 130304007577771) (lf 130304007577771)) (node (lf 100948774286038799349235726) (lf 1062977062656868364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846332147)) (node (node (lf 12013723795) (lf 123158389522528) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 123157785346106) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974919) (lf 127555160834096) (lf 974919) (lf 974919)) (lf 3162371)) (node (node (lf 12617728148) (lf 92369177608216) (lf 12617728148) (lf 12617728148)) (node (lf 11658900736126696767532) (lf 131953878564922) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 778271) (lf 1153024869706203172) (lf 778271) (lf 778271)) (lf 3211591)) (node (node (lf 57727649128485) (lf 10603823134) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336097181701) (lf 8560036922513145774088) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789404873) (lf 8707718984583891894322) (lf 132506789404873) (lf 132506789404873)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 10604183582) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377215173) (lf 6789194527430081380360) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992019110461640) (lf 1153024871048380472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6198790635083801870468) (lf 1335372) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846773498580123812) (lf 11543347244) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300559) (lf 104463134605326) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867123)) (node (node (lf 1243006692703223812) (lf 13087244408) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 12885524544) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 101167015591986) (lf 1777863) (lf 1777863)) (lf 3178761)) (node (node (lf 14765490324) (lf 7379472332187444281368) (lf 14765490324) (lf 14765490324)) (node (lf 12953559213) (lf 8265096218100487585864) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 9003074047650059616292) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 1008893186271871006) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 9932275724) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 9002947960054632546364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42332338626571) (lf 1597560) (lf 42332338626571) (lf 42332338626571)) (node (lf 61027123585067) (lf 131952939040812) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750395977) (lf 8707691943194918322190) (lf 53331750395977) (lf 53331750395977)) (lf 7986896951)) (node (node (lf 10671562903) (lf 774698305845559312) (lf 10671562903) (lf 10671562903)) (node (lf 66524816023593) (lf 15033172044) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 127556100358206) (lf 6510288921) (lf 6510288921)) (lf 3473689)) (node (node (lf 319523) (lf 16107372568) (lf 319523) (lf 319523)) (node (lf 106115691372703) (lf 131955623428180) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 1153055656166457382) (lf 1892515) (lf 1892515)) (lf 3539285))) (node (node (node (lf 4765048839) (lf 107212987891742) (lf 4765048839) (lf 4765048839)) (node (lf 837764100167843978) (lf 123156577386536) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7969930299079227113608) (lf 792723697592205324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080995317913796814) (lf 1153049061915164752) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 711647915559436422) (lf 900827140743299136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390276241) (lf 1008908577555300398) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080978823360086160) (lf 114360215797796) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2056435)) (node (node (lf 10330573028832560971784) (lf 123154966773776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 1966200) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 6494001601647080685604) (lf 1007691) (lf 1007691)) (lf 3506479)) (node (node (lf 1026915284114751620) (lf 131951596503064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047669808) (lf 1098994320709419076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 1153025969620500522) (lf 16443580645) (lf 16443580645)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 107215269134382) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350181) (lf 1080977171541508136) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 846773490995822604) (lf 59928820162629) (lf 59928820162629)) (lf 132507057660081)) (node (node (lf 114908697059465) (lf 116559171977292) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920815357025861650) (lf 113261912113206) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311307415701) (lf 104465013653546) (lf 119311307415701) (lf 119311307415701)) (lf 16846282943)) (node (node (lf 1302683) (lf 1080980468465827856) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029098) (lf 7822284280641524072506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 8560081973902582349860) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 31338833174565) (lf 774706002426953758) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 103363220307976) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 9002866888664269963312) (lf 15638257831) (lf 15638257831)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 107212048007184) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 819742001653530654) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026930679425286276) (lf 8560117987306438590472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 9002893914660080746552) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7379454317793767399558) (lf 14227767331) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062952877965025444) (lf 11543707692) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1071971074416656582) (lf 17181032462) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 66528306045013)) (node (node (lf 10268876933) (lf 684626313297985552) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 16107700288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 103366441533496) (lf 1728663) (lf 1728663)) (lf 3162383)) (node (node (lf 10551960982613777399830) (lf 837753097467314200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244527) (lf 131954818121800) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589652184) (lf 6936741474914936373286) (lf 140752589652184) (lf 140752589652184)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 107212585271320) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 94569274638376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 11811553292) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302051044) (lf 1153051259596275772) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 25840603766799) (lf 1597564) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 13422362670) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1153025967741452302) (lf 123709085573321) (lf 123709085573321)) (lf 2023607)) (node (node (lf 10671546503) (lf 9664053264) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 116562057658446) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 17181425726) (lf 15101272277) (lf 15101272277)) (lf 3408159)) (node (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 11811840048) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 7010555475006696325162) (lf 1990851) (lf 1990851)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 6863008542915004121128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443753096) (lf 1062939679260966924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192107185)) (node (node (lf 927828394321764486) (lf 131954483134528) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030833297) (lf 1008916274136809518) (lf 132503030833297) (lf 132503030833297)) (node (lf 680003) (lf 93469628776486) (lf 680003) (lf 680003)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 8264961079325340647440) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924949035) (lf 8264979114614571089974) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810643) (lf 6494019616045590200356) (lf 1810643) (lf 1810643)) (lf 3195187)) (node (node (lf 88859811084653856798556166) (lf 1080980469002698776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744829) (lf 140753864646772) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676933) (lf 6936804530807277813808) (lf 15906676933) (lf 15906676933)) (lf 3211625))) (node (node (node (lf 92918464454791) (lf 13087211566) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477755949) (lf 1080987067146305576) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947140) (lf 846777889042399244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419117745)) (node (node (lf 114361021636750) (lf 13087211596) (lf 114361021636750) (lf 114361021636750)) (node (lf 1089973376620322978) (lf 12214796342) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9002984002601856041108) (lf 134151828045866) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753999085758)) (node (node (lf 10671579283) (lf 79173159682064) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 900822188377571386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 8707664933691781955620) (lf 8389369941) (lf 8389369941)) (lf 3506497)) (node (node (lf 26940786663433) (lf 1008893184392413214) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 17180983304) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 9003056039848619868208) (lf 1908841) (lf 1908841)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 107212048400400) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 8264979101420431556638) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 1153025967338799112) (lf 5302181895) (lf 5302181895)) (node (lf 15906726059) (lf 1153051259327840312) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 819749698234925100) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 6936723447322287325198) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443654356)) (node (node (lf 954846693886673028) (lf 86871082516496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 113263120072776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004269683425430) (lf 129754720993336) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3522833)) (node (node (lf 105014032031887) (lf 100065759117336) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 123153624596556) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892581) (lf 9002803832771928522790) (lf 1892581) (lf 1892581)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034107016) (lf 92367298609192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 13153894412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130307833233580) (lf 1153035866567475262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81604190059559036492267526) (lf 954870335600754742) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622121) (lf 15033172014) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573265) (lf 96766955749396) (lf 123709085573265) (lf 123709085573265)) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 79173159075856) (lf 1253401) (lf 1253401)) (node (lf 105565532897448) (lf 13825441870) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272217) (lf 129756331606096) (lf 15101272217) (lf 15101272217)) (lf 3522847)) (node (node (lf 10773348923201055662114) (lf 7600896311467144855576) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356260921) (lf 12751364158) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 8707664936990316838954) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 107213659013160) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 1080966176425066536) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181295691) (lf 1044926379994693644) (lf 7181295691) (lf 7181295691)) (lf 141303419363537)) (node (node (lf 26939175854093) (lf 927851487487967304) (lf 26939175854093) (lf 26939175854093)) (node (lf 132504104607889) (lf 1008922871206674478) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 127554489745446) (lf 1728707) (lf 1728707)) (lf 14020088513050675216444)) (node (node (lf 972878684850667668) (lf 8264979093723850162192) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105016045559987) (lf 900819989354315830) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728715) (lf 7010528450110397169700) (lf 1728715) (lf 1728715)) (lf 3359031)) (node (node (lf 127005875298439) (lf 92369580261406) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115557171377) (lf 1044909887320064008) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369543845) (lf 9002839867066505691184) (lf 15369543845) (lf 15369543845)) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 92367299215400) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 1062952873400696844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445818463007429755056)) (node (node (lf 82814444134824463330082835) (lf 116561319755860) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 12482871354) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 103365904662576) (lf 729111) (lf 729111)) (lf 17248821441)) (node (node (lf 12550627467) (lf 1080950782188306456) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 8265096210403906191418) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810645) (lf 1153022670682914852) (lf 1810645) (lf 1810645)) (lf 3195205)) (node (node (lf 57727112241161) (lf 102265185058846) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1153011673687425032) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 1153052358302613552) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 878304192119652376) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 927828392979054622) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 1153055654153191432) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 1153025970828460092) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 1966275) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743847) (lf 1080973873275011116) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523155985) (lf 7010555459613533536270) (lf 44535523155985) (lf 44535523155985)) (lf 2023543)) (node (node (lf 2080563219) (lf 756683910557270032) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023607) (lf 13422755912) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 114361826410556) (lf 8120901717) (lf 8120901717)) (lf 3293461)) (node (node (lf 104464276209806) (lf 10201169944) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638307647519) (lf 131955220742222) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 1153022670817132582) (lf 1876131) (lf 1876131)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 107212987531294) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 109962437656616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 15972810764) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090831) (lf 9002947964452679057476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431687) (lf 900827140340645946) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605713) (lf 1008906378532012078) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178546321) (lf 96768029491236) (lf 132505178546321) (lf 132505178546321)) (lf 13872496542763149099064)) (node (node (lf 10330573011789929414664) (lf 109960827043856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532782744) (lf 14228095060) (lf 105565532782744) (lf 105565532782744)) (node (lf 761883) (lf 134155988795496) (lf 761883) (lf 761883)) (lf 3211559)) (node (node (lf 774711505958748292) (lf 7822320290746845429784) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11806208975238779568176) (lf 950356289538883622) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1153022671085568042) (lf 7047258149) (lf 7047258149)) (lf 3473761))) (node (node (node (lf 13745036271621) (lf 131954482970668) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964965) (lf 900812292772921384) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053955576127045770) (lf 855777391849848844) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507057856721)) (node (node (lf 10035389090457605750796) (lf 131954818703432) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8855301943827363070096) (lf 102266795671606) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 64327135043605) (lf 96768432144426) (lf 64327135043605) (lf 64327135043605)) (lf 17249034431)) (node (node (lf 1269787) (lf 900799098633388048) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 1008906380142968886) (lf 103916399583387) (lf 103916399583387)) (node (lf 1663131) (lf 6567833613938326896676) (lf 1663131) (lf 1663131)) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 94568603549726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194305118384) (lf 7010402333927667777544) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 9002857881465015205936) (lf 6912794663) (lf 6912794663)) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 140753326931980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 123158389555296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 16107651130) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 581655) (lf 129754184122416) (lf 581655) (lf 581655)) (lf 3227907)) (node (node (lf 14765211796) (lf 6862945483724127797272) (lf 14765211796) (lf 14765211796)) (node (lf 1423205656265465914) (lf 131953878597690) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843297) (lf 8707718976887310499876) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 31338833158153) (lf 113260301500446) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 1153012773199069192) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 8560226096787239862322) (lf 132506789404841) (lf 132506789404841)) (lf 878285499884830736))))))
set_option maxRecDepth 524288 in
private def p26413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc60e583049ce312c47384ed58afa3b523f9c6bb061f0c3c3f94ed38722046c1e18ed31dd13c6e2be82bb015e3c6c1e24f6f9dd61daa749c6cb075e05cc7498f6a9ecb14b47b24f6d9ea21aea7b5c1311ed305cc0d14f678a2614441884f6582823b1c35d430f8fea1f82186c30d0a2a0c3a770c11b1dc13d8e37a83e29ec30444095853302ad3d7e266868d09c93d761ba83c29d970ebc7654f5b831e3d6676983c69e0b15547824f57810239f27aac6f909813d4e73f817e9ea339e43f04f4f80ea01b40104f4d85ae0fa27a5c16703363a1405c80e71de6055276dc5790a4a15ac76d4e9989aa3a623afc7f50ebd1d5e3fe87569df315dc77c4eb39d661d5a3d4c7fd0f52140a7a4c6a90d5a16d27a3cf2507563d1628a86ea9e873bfc1e34e9789aa3a5a7a0c6850d753bf625d85350b151dc63b987709df70dc477d47c18f820dd477e47998fb21e6279fc0630289130626085909d273a4c1b54e658762399279ec3a107060f7a1d3c167074d125625c84949e77018c09f4f398a2a3c3e1d18e648e5b1da43b787fd0f861cb43e08f0f031d3bd677a811b0f8a063c39bc7730e6d1d663f287589e6f050479ac7bd1e671f943924f318aea13b276aced5031d3bf677e83c29e5f1fd43f986d89e5b1da43b787fd0f861cb43e0818f0a7e1612795c643091d3ca61d5819d1e4f15843754f23823a0e6c7914f078af205942c187b90ffa046c1ce8f069e4b0eac72d4f099e121cb2791c5270af205941af818e8d931b2436385b49e4315e425385829e3f1b2c1d886f09e3b030424844ed89aa13b278dc76f0e6a06421decd11077a33e278cc1311cb53c5e080814089d3135427446498f861f02319c6130c9218ca78ac0fb05d90d7e1af81409e27046c7744091883e145a047c08f000a0242788c31d078d3c3e27b85849e1b1b141ba86d69e1718f432085b49e131ff43dc4f078e5a063a1d3c3a71e0b04c40ce4e85825e3a12781c1710172066a770c521099a3b82780ce5d07863bfe3e08efd8f861dba77dc10103013be608881809def0eb40988e649deb149c2c24ef3821e042c0104ef18aea163a777c41b08993bb673a86d69dd71fd43f94ee98afa0e440b2818e9dcf1e943e187f90dad3b9621c879f8f3e1e163fa87848f431f943d04ee3899a146c2728e7b1cb93b8627281410e471e7c3fa87229dbf1e7c3fa872e9dbb049c0ab4edb8dae161473ace750fe53b6605880e08e6b1f0c39a4ed78f821f0c3f44ed587863b4e39687fd0ed13b4609586af06213b3e0b8819c9d9b14c42bb84ea8bdb0ca429681448bd717b42f585169d971b2c764c6af0dd53b1e3f487298f861ca2762c5c50c1118ce2e286329d6b179c75a4e9b8bd2187474d81e09d87185c12442198cc217142f382190c113b0608b8ebf8aee060a75ec09d04953aee0d9868305e13ae620f80208e730fb426f8404815706cc00882f0812b025406b80aa86f71ce43ee876506f53ade29885168fa31f743e8417582ee05d40104293852629e275ac05303c11c363f7870c9d671ff43ef46fd8dfa000a728c5d10c611f6e0d68e508e9b1fb43a6472b828a1c16382872a8d231a4408487030fb51d463a887dd0e8907160d685cb03893ac62e88743835a0712208c3f308210df63a1837c8c5318440d4809708da18a2757c05303b93ab60ec81db001e16841274eab8baa07060d681c08c5318a411f473d8fda1cf2754c1ad0072175c0e245e18bc21822753c73d0fda1d220ebc5b50042075c2da80210d623a960998314838f06b42ea867f038e00241784ea38cfe1a52750c71b02113a7e30b824a8ec706b400381c68e871d0c3b14e9d835a071a38fc3f30072175c20747038e061c7a3a7c1ad0b9607023a1c7ed0e851cfe39f87ef0e9d3a6e007824a9d3314c474bc57709d906fe0d681be9d2b06b401c85d703853a4e04e87d78c3a092a314c6290e861fb43eb46398ae614bc2c646358c6a166431c4b918e22033e3fe872c819b033400780ce970b2e145c88961093625925c2c95d1706127c5c24b918952128c5c84e91929626a40318b1e981300fc2ee81ce980b08d411785cb0c0d300630382230b8a0a325efc50502d62f76051856297b72f745ed8c05052a2f7a5edc29b05262f6a5eecc0917ba0a946004e8f813a185c1274e8d878e3a2e3f187e50ed93a2616780ee8f131f643c44e878a6a12f42c64e85817a1b3a307c6690c1b183c2cb860c9d0719bc16e4e8189aa14bc28b4bf583e207945fa46cf82ce066a366c6cf0d9a16d2227c171004111262278507089125c60d685d7038d186e05789708c33186c30c856292eb14e40ac497192e202cc4ba4e7f82d205ac0104e7d8a72056a73dc7bb1cf31fd43cf4e7782e2029273ac7f50f7511c622884709ce7116c24b46dd8a2e1b742b14e7188361252737c6cb0dd939b6365868305e539ae5fc8c0703ea302a734c61d049d399e2d185a90d06191c3784367828a0d7e39687fd0e410576123824b02da187c310856282a70574285815281430d7c050824c86cb0d9c2b0836482df04b40b781a29ccb05cc0ce4e63810a112a730c8a7114616d272fc52d064a1aea72bc3951cad39762bc851b0ace161272dc167033939664d48b11063a2bba72bc123031d39562b485790956160629385809ca716b42cc8e51806a071a727c0fb05e1) (q (ReplayFast.packedGroup 6 0x2040a9503d82ca40ee2288766a07310545fa4fd18ace146c25383fb1fa140de05f80209fab3f54272503580a60782819c6b51a2d40c62fa8f98a05f10543f245f78f9a17da816cf090b0540ae03f8152a053049c7818e851de53cb62a58f2c8baf181425f82d5089208dc01b85d70821409e3cc87bea04b12745fa5023873640860b28fc8a03f15240c6501d8c761bc27a5c1271e95406e1d9819c9dcb0fec2b68ee509c540667b684e4a02f3cdc2c150159f621b4a809c11b016204fc808cf331fd5403e06286cea01b1ef43c38438a01715d40c150098a2a06727f1c4b11fc5401e25d85750a6a1632801c4150162400c7f5500582621b3a801c787086d40063c384349f473e8c7f54fff82621abc1d983109fcf14ac34284f107f210e47f384349ffb1abc1d986f08fcb02c43f24ffb87623fe636586ea9fef1e64399409180a202427fac5010d75162e297858a9fe716d422c863f091d3b1e7ef8ec71f2d3fc601780889fdf10e43cfc79f09c13fb604e87d69fd71cc43cb87e49fd33f7c7638e5e9fcf13fc35a81449fcb3d243744fa18d0a3e82246c619091a117a7cbc3251f2d3f8e20d84909fc30fec7eb4fdf823a0c940a24fdd882a11f23d6c7ad0f9d3f6e2e686309fb3033c3dc85849faf159c3468e5d1cf739ec2704fd59cf21eec2c247918f221e8a7e8cfd109c53f4e35287e29fa339e43dd85829f9f15d47a94fcd825a00827e5c5d3081d3f1605680ec9f5b3d44270469d882a120234bc69d0b361a5a7d3c5750b1910963528521099a1a342b78e5f0fbe1f843d48e79084a13827c9c45108f93e0e2a4847c9e5b02b40c64f078ace1a34771c5831cf61392761c4290f513a960e98ea49d5b1bec765471b8dfa1c6a74dc68d1cbd399e733814492e300e44b84e679e6630263de84049803033c3dc840497eb114423d4921806e103a3fec41b08891fd6017803309d504ce099804f0a2d162e2b9858a8fdf00d427747ed980218323f2c57b1f891f8e2b58fa68e27128c38947dd8af23cb2396c5790e591f663408e6682bb06c40ae47d58a723eb23e5c51d1f251f262938f068f8f159c771462984ca18a23e1c4b11f050af615e89208f6f06c475647b583623b0a3d9c1b11d351dce0f78bf48b1307dc60441918afa0642202c5790b110b960d582e485cf06ac17341cf834e073a11fc1a9047d09060d4824088070fb420141b787da10120d2c1a5036d11f62bd847c89cb133427244e1899a13822c3c5790b0d06562be8194831b15f40c641938afa064a241c57b090512062bd848088f715ec23d447f8af611fa0dcc1a503711d863b987608ef71f0c3bd478b8f861e2a001c7dd00051eb63f787ac8eef1fbc3bb471d8fde1c723c8c7d90f211c563ec87148eff1f943bf47ab8fca1f8a3c0c7f50f011e3e3fa878e8ecf1ff43d540f78ffa03da3aec7fd0eb91bfe3b386fe8f631d9c3ea47798ece1de23bec7b70ef91c263db87088b2b1fb42ca44198fda106237ec7ed0df91c3e3f6870e8b2b1f1c2ca47af8f9616523d6c7c90b2915363da854c8f571ec42a647818f661532281c7ad0a051dfe3d585028ef71ebc28144198ef610623bec77f08311c663be84188dff1e0420c40f78e3203da001c6ff000507460d381d09f93048c0c7c57d031d3e6e29385838af2160a7b5c167024e067272fc6a51cbd395e2be8e569e2b14e47cd4ecd83663c5275ec4d51d993ad60d78eb49d5f06c475e4e8f835e3aba736c1b11d1d39a60d98e6c89b706c4734440b87e6102a050c1b1014103fe26d80fe838706b40e141df835e077a0f0c1af03c1091e0d8824683bb06bc0ee41db835e076a0ecc1af03b113c626a84f089d7135427544ef89aa13ba22fc3f708bd10361f9840c881f0fcc207424f8362093a124c1b1049109360d8824c849706c412542f383660bca17ac1b305e90bc60d982f085db06cc17642ef83660bba727c1b31c9d0eb61d68f6a9f8f0084779812502a93e4e2548f92898315d42604fc5831a152423e4fc38022045a2c0c5270af2051479a85809f83149c72e8fbf8e561f127dec3b31e313c161d98f049f77168c3044fb9823a0c127dbc577022a05fa7dac41b0a2d1d7e3af872e9f670fe422347938f861e4a7d8c7a50ff11e1620a8471086a1e143c740bd817202f40104f9d8a5a0cac03385f51f393ebe0938e648b0b15e42c24fad897e02040aa851308993e9e2928fa69f570c8c35286ba9f531b1476d4fa78fe61b5a7d2c57d0236063a7d1cf3302893e8608084ec8f0f1f943c34f9f9e6a04f2392c7250fca1db41e14f9d9eee05127cdc12701020552389c0650e253c7620d84b31e393e661918f978d4a1af27cac2b9039633427c9c5f500ca0fec21c4ec987663b227c8c7950f05138e26684e29ef73dec1e44f5b8afa3d6a7bbc5010d791c4e7bb80e10f0e1f943894f8f882a10da380c75300061edc3804a7d872e29f277ac57d1de91f5e0d887d69f1b046c0a04f8b810212fc0784f8980c205127c3c1531f0b055409583369f07106c7954f818a2605527bfc7890e4d1e963e187a48e2f1dcc38b4e9f80aa032a3cac7fd0f29051e0d88e9e827b051c27b813c9efb1d5c3b44f7b82823de6799876c9eef17d42948065082a128c21b4f758ee20f22490c2c1056e2482749c6af1d263c7a735cd95041639aa7b9c771078d) (ReplayFast.packedGroup 6 0x1602361c5bd0bf21f343e785950eee1b0c20186250da5105e72e87bd0f561eec3c787b9019e13344e685270af20cb418c81e315e22d24352811d1cbe3e5c3d4868f082e22b4284850b1e4a28248118b03202f1b2c1d28fc18dea1baa456c4130bde159c7e08b21084e41aa20bc5db169222a445685670932439459085f9097e12c43e6894d166e2cb420b9017020a040c26f86fd014e11c2872c49920d710a42c04fc1889a016c7e049cd9e4e0ccc1968319135226944d1899713562734352868d20d61aea871c499093a129c4d0899d0c86181433a47d18fa217e2870c173033d437e28585130895418e8318fc89aaf09ac6ab50dd93fa12744ff50db85a20f92865c08321953f562b38fd4a02f159c28d9016a1b33db40bf50d7897e03ca869c6bb061e1b6a85cc12d1cb542de0b38180a15f1b2c79c86eaa02f12ac80b50a5893a428e228847ea13b048c830898ca11f047408d89f4a07b047484e4fcd825e3f32809c51f0a5226fa804c6f71eda163c794c5090a163ca27b6c5550aa60eac8048f4787561baa770c68d1dc1164e29a84bb0b253c9e37b85190aea163c2848f4707963c9c0bf4f478aea061a791c3fb1dc33db427047238e4613824bcc6f71a891e4639a875a8e0b02d455d469d82da0e0c0c0461b8ada0fec3c845198a323d1c196861b13ea0cb4199861b15d2040418c8aeb132e422485c461b866625e47a3832d214a040418c861b0d3a42dc59c469d8d4a0ccc18c9097168a2c0c79189aa8c37280486a8a088a331bdc19985750b1e14647a390a502020cb418c861b14122c0c57889ab06bf05941cd812306be3f2230dc6f7066615d47a38979214a040419683190c361c147aa869d1eaa2cea382c58f0a32164424c908b2146426c3828a0113462c645978945082a404a382c56f0d1a13943d387051dc225cc4fd8917215e423a770c56f0d1a13943ce84cd0afa3b844cc89a1133e1b1481e50a396761a762b7868d140a3b844d3461b8dee15d42c785190a1225e4080832d06321bac36085610c36426c34e81828c371bdc19985750b1e142437586c10a32422c4bc8fc302020cb418c861b04523fc41f28f550d3b0dc434e8ee78ade1a345edcee709c9186e86b861b05a203aa30dd0a5066642ec37b85750b1e142437784db0dd6158431d90d70a32164424c908b1e8e25e430d81828d3b434c574461b82020c641eb90a30ade1a34272879d0f2a186c77089fb122e27b40318bda8c37267448589a1131a186c34e50a381d6280459790a31289435e37b83330aea16447a38fc32176433a869c6a5212e2cea867c0d1096e031a7a3c3331e8e429485d83ab02ce067c792812d022e00d4867824712f20404196831918be434c54490d514fd434e1968333214a25e40b383ab033e3c940968117006a433c85d82471e8e317c766869702020c6409a83d921a543563529096a1a7434c56f8ae90d1a380471e834d1b95434e352909715f62ad4846c3990476371a62fcb0315e2317c5484f4787ba0f5c7a385532179317e1d58c5f157925e61968aef214a2c045a58333214a040418c86c5167a25e42b783ab02ce3c940cf812d022e00d48678a8f06ee42343fc8b2b21a3189c36c508d967a26a4290811d02020c648464c5f873208ec6ab8daf04d2317a4bcc97913522cf4503856f02ca0e6c7918b430aea1bdc84590d10e62063a868cb1f135214843d084e307f62caa867c2c5070e43361438e6d051d432e30284bf089143263468b38826b04d486590c91b5a09cc62c50cb84a609a41338c5ca193096c12e8c66826b04d46b18c4704c2353a09ac135188a09b46aa50c784a609ac1338dc0a18b096c12f8ddc826b095c12a8c4a81f303e409a4fc3800a3f0a861c0352183175474e50bf95722bfc11d8a8ca17b059c0c150bb800e005c08b50b98ace3b8285bc9a315d228047918afa939b14944e650b582360d7c7d250b3806e1042809c063202525e6091811d12f1273628f852d139917962b684e48bc717942f18516a163159c27250af823604741d589f49e6f3cdc72a50ad823a0502855c6490b0542a635d90a79dae160a852c333070605b419683a50d9642041b58e4f01f61a042cd85a9022e1bac003803507ba1bd4317828f0495310668180d71881428e0588bd8a1431b2c84086eb0d02393a84fc0070495427608d8a0ea13712d42c85099848a16d284bc51f212b1a342b79018a12704747b2509187f634ca847c063028542363948140a11714d42c7508995de1a345784bd998422f6406d8c84a10f106c258844c8fbb0e5409187dd078542160428331210704ac73e508182da416283fc409022a3af2839d073088941f67849066a0f71a3435d50798bce078283bc007011141d604e80209ca3185c7284f8986563e22839c033082141c61fb8562a0df0cb416983e0a0db3a6c835ced71cb941a60578a78a0cf159c2c150658c861bba831cf091cb938861fd8e20a0c30e7c0578192a0bf1884051824aa0bb0e740c8505b80c20cac2c050598d960da282bc7290289407e058901f08fd037605880dca0ab02c40c6505387521b2437550518fe21b4a827c0b11fb91e46270879108ed3d467a886b6a09b1b143b3504b8b461a523b0c7610ff5412632485848cfb19f434a50478d961bc2822c12b02b5410e20d848ea08301c40948154a07f))) (q (ReplayFast.packedGroup 6 0x1ee40678ae30a6221d443c86ff15be1b2c73786eb0d3e1aa435d868509de101c7858aec8dff05940c7839d155116063e48aa888eb0cb4572840900520ccc19689970312423c23783ff0a4a017418c8569094e16142c087b90f761ef403180cf1dd63ccc49c841902021a8c20480290ad20cb486d847506e20e1c5788adf14fe1b1486846a387160f2c7d2815f0aee0602341c56b0ad22cb2115c7ab1e6608aa181c1a703560c0a237c40900520ffc02e8333065a11bc26fc6f515d911be23786f5134d11be091852506321bd45a4856b0b0a1ee43de80cf1e66408c20c8bb315fd113e2f8841687ff17645a3868308de102401483331352137c1c58fa5019e1ee41ff844e8d0734bc1968aef073e2aea340c56b0b05137e237816509bd11be2048029066626a41968189207a2bbc4a580a708de033c3dc844f9f3615a45954439836606c41b2887a884f1ccc3cc87310afa02c420a877f0a8611f220cc52d0281102602e83d18a5e15cc37b858e85df05b40c1422b8a5a08ac72f422d87f210e2115cfa10281087635290928437173434a402980522ada0dcc2ef0d061a04375407d8d2a174c275405f8aa615541b54029866626941968aeb023a2d0c352852d00ba0c64014894700be086c58d853104562d0430281b90e42051402d807d210e2cc203ec0b307160874116875b060a0a64351879b0e6e01f2116c73500f908ae02f83d11149086e02f8029128e0ccc4d2832d15d604745a1852d00c63f7c39081b9819e01f683089cc80bf00a44a38333134a0cb4575811d16861a9429681b9176e2ee402f8b1b00c63f7c5f487210452086c11687a919f23354693841505320a5c2138b311a56321c2458d2480bf06e40148947066626941968aeb023a2d0c352852d1136225c02e831900be42e403e85771cb6059c28c907f025e04040108141013a1c840c18ce70eae0f5c182829119f101f62278c870342102403e90df17d208ac06c8cf880bf108c5dc8bb7128e047444c84dd140602bc8308c870e62033479987590efe11e40a08145060a0c0402380f500be073420c8ea08d4721cc23f421d893e2c9a0dcc32d15d60e7c50186a30dea2d02014c32d15d6226c44b8797112600a41cf80bd140500a644988a10f2e0b4419989a5065a2bac08e8b430d4a14b444c889b112e0c640f180bd19f22edc5dc8a0310ee0c1466a875b041e087410d87350ef633146938be90326011401485bf0372176c21480b50dfe1cea43bc299052e34ac6438193091621da449c79705a20ccc4d2832d15d6047402e838b0796224a450c8a1115a27361d58a02915b22841e5879705a22d0c1968333134a226c44b805d115a03c40378702915b0e2c575811d0a5a0c6405688ad032522863cb832d15d6226c44b80bd14060e7c4508333134a0cb4575811d16861a942968319139a050439080cf0eae064c14b8304939b0c6419989a5065a2bac5a1852d05a2273402e8bb382022ebe2bb869c939b047457e9023115b1cc4799814500b603ca450c2d1066626945a1832d15d603cc4508cfa914b0f4c68248a1975e2ecc08e86a50a5a016c11680831fbe33f458d8721084e1ea23cbc07705a20ccc4d2832d15d62d0c3cb805c8f5f0a5c66d4797800e001407580f30f2e034425c8b408f2f03ac05680f3023a1a94296831901822cc459384510f5e1e5c3d58f3302820404450853108123d0427748a18af60474352852d1636061c20a83d907961dfc3518bb6830f15dc08a81869127226c44b85770e06060c742806f02be280c07580f3015a02fc0ca887796621ccc3cc87af10e7114459347af893211f420a8b41097e2c6a05ed0b901791c0e73f8ebe817b02f4227d0b90342067c097844e8d470e648578afc8a3315dc0b3817e82fb05ac0b4807700de0082082c17d0aaa061a02ecf2700ba2ce41968aeb16862d14346810514061a5c6a283d31a5a0e7c55b41059e4e017428c89cd16862ce41968aeb168a15bc34681048bef1b1436b41059e4a14540b38e5f0fc23bac08286c11e8e0f640be410582ce1b5c1b88b4103021bd47b6405d820a01742ecc6f5168d11be8308aba80bb11bc082805d12962cf41968aef139a149c28c86a3140e419c3dc80cf2046137e58083a508eb0e0c86d446f820a01744a58b4707ff0ffc58f84a716550ffe16886050d862cd424e8b2a80bb041402e80a789562caa02ec9cd020a2cf41968aef023a0c6429390670f7a3ccc0a0810306661eec3c787b90f2a034c2b385811d22017c02e869703c62d1c16986050d862cd4053863b157602cc23f84511655029e5a388a1114a19c43118b2b08a211bc23a84df07fe029c06d8df50dfa37bc2ec85f68d8712c432186748d47059c86c462582ce05f2082c9cd0a4e0cb40828ae90d461ef43d58e5f0c4a3e5a351cb3f0ad62734350c5270b091896082862516322cec1698b3f0ad627341968ae9023a149c18c85850f7a3ccc0a286f500b6341462180db21ae2512312c105167e1a2c343856b139a0cb4574811d0d4a224c4478527063217c459284a70b061ee43dd87bd0f1e3ccc20bc4a70ad6149c2bc85810282009c214842f0f52150c269846f0c4a1ebc3818108820b2734293832d0632078c2b38e5d0f761ef473c8eeb0f56105c3468e9b0d76138427286bf10e621dc28086a10d460414361842b085e) (q (ReplayFast.packedGroup 6 0x13fc2c18f09031d01d6299807502260552695c11119b715dc0bf4c8798ce358c13b8ddc98f704442754bf997f2079c0ff8bfc97f3303c0f48d9a97e30b5c1f24409881207f40f8820917e11026204820303d62fe25f9cc7b190e3782204c40917e5321e6b6827318d931ee63d8d7d04d231e263dc26704da314262fc02f0119229662f88a518ba097c62548a584ca229262fcc771af609746e04c43988609841398d589887318412d8c4e9793146c7714bb98e2e1f125d9c51b20f9229613b8d549127017419d487780520cea439c2b51555218e1cd886280ef184c2e880771d391e5e6ad8d8704b235aa3bdcd6d18a209c46c446a3869a33c233bc23b19e1150e6e38de904ae31ea273c61d049110260fb8d4687ff08840df423384660ffc6e682531add0ffe12c825f1abd08ce6db8da904d6354210ec5d10fb5029e2e881c080ef002c0068f4880a315cc297858e805300a437a833300a2269a014c3ff066601444b983ab081200a44d5856b13520cb44cb86a50a4a207440d805d0632269c16980a70c061dec2c187b90f7a1e543d586bb0d0a08742e78076843b19c433b863b0c8626844c6899f21461144059847b1216105425f899c821311fc29d8582814f029c37686ef0d5a1b22053c63d0c823d243648f4680ef15dc792850b09d1014620480290a4e0ffc02e832d063201441f9807710ea27d427389390f2e10143de8f331e4a0464351407787fe029c204802906320cb402e821d122e0b4403b89fb010603cc25f8a0480ef102401480a707fe27f4503852700a2047418c832d00ba087448b81090f7a1eac7cb85ef1e661ee43ca875705a213bc2bc8423094e281403b81010286016c21487a90a8603cc07584b9015a11f44ff40778e3e0b4419683ff09de20d402e857707e60c645d789f710c60c140e4823300ee01bc7a94863873227b2084c3ff081200a402e89fd021215a47908872821327f42b48583094e43744fd8109140903c63029086814f047402e805107e610240148527063203c445184e71296029c20287bd1e661a8e351814089cf059c7db8e8509cd1a8e080851889cf02f41e5870281e3017402880f1023a15dc20480290a4e0c6411587bd0dfd03c60b385770a16139c72d83cb03010146204802907fe0174196831900a203c410eca070d4627d2078c05d0aee102401480510632059c10e80f10a16396c1e58182843b01742bb840900520144293832d06321e5c20287bd1e663c9428581191e2e13aa078c11d0a4e13ac27481010d0a050410e8f33014e3022028c3ff081200a402e8333065a0c642bb886309d613a408a810d0d0a014449c894b122e1a940b38ec106e20e0c4a688a11275014602e857710c613a434284eb022a1024014852707fe1354199832d05a221dc08c88a511262ecc4fa80f91cbe01bc02887e901e2192424c89fd176f15a42c14bb3875622b405e89cd8b3e16c434a48ad8b3a16bc34a48a58d0a040418c837107960e0c1c38179218622940cf80b902ba273445686a510f221d405e49cd914e228c05e48ad8a4e0c6435d87e90c921ca40a1805b01e612642c1856b18bd21de02e857710c613a434283ff081200a4196831910ee0dc41e583831cb6229650489f7140e13bc450c6c50fc521de196805d07fe21dc2bb886309d21a142758115081200a429388931cbe1fa43248f25114227ec8658a049127229c4518a071d0a1c0a431c3ff00ba142c4498863140d224e196805d07fe142c43b805d0a1615dc20480290a4e0ffc2bc831910e63c9445087bd0f56397c3428a0509e21bd40808892914327f444cc5691e41224e352811d0f563ccc7cb8143085e10a45e4877e90ef218c4fa48738a62142c4fd88639cb6059c1e58ebe8f5b031406180208f2f12ac57246a38e3627ec2bb86a28e37149c2568063080a3cd47ef46a3823a14c411589fd0f7a3952345c7d30bf119d63d685f889df281c35289f488eb00d401c84ea88df16942d58646889f078435685e90de10ffe2278333134e11bc02e84dd081200a42bc83ff0a4a11d4352812306321a8c2b585850f7a3ccc0a287b9019e1d5c1818419007a0e2c22790230cea13bc11546758a121bac3658afe89df15dc02e444f881200a4351856b07fe11d409186a508de14942bc805d09ba0ccc18c82d30cea160c3dc87bb0f7a033c3ab878f0f563ccc18186bb0d7a1a1434586870f2e1c6c20c81450aa6040401e838b073e1bac37685090c7a13bc558886310c221947a48407089e2aba3cbc31907fe102401486a30a4a11d42b5833300ba137423782d30cea160c3dc80cf0246408c4cc83a50d961bb4321898d13420e7c05a81928ceb19d43bdd0e3133d19d624c81230d4a14942bc85850f721ef406787570f563ccc18186bd083205142f7803d0cea0e7c3218ab10e771274559471b8d4a048c3dc875706061ef479980cf0a4a15e426e822b083205148118509007a0e2c1cf86eb0d962aaa351c40900520ffc23a8333135614942bc805d06321a8c37fc6830b091a8e45481230d4a13743dc87bd019e3ccc20c8145007a0e7c55e41098c0a020c843403d804e3e940c9854502c6058401e877f02120fbc38d447588de0ffc204802900ba0ccc196899708ea2b940c4908f0a4a0c642b485850f721ef40678f330832040435181010ad214942c287bd0f56) (ReplayFast.packedGroup 6 0x2f763658bdd06d545862b885250b0a1eec775915b0209457e3138e4ca2b70dc41c1838722b62bfa8aec6270a79456e2b886c50db2189c5465159a10e0e7455c5157865629228aac6271a85454e3468b3aa2a315c42928585099a3e5c34687bb1dd61ee42be857102ca1b143b386d388ca1b4a8a7cb490a4a15c42c287bd1e6644ec8a781011f1a269a8a7d13b0ae214942c287bd0f561ee40678aed0d4a408c35d868d15fe2ebc59d514d82363e228a5c04d03c1452659d8fd11639451e253895ca28b1a148a1c5332241450629681450d7a016c2f78234a27f08ec1a9513d8ad21a8289dc9a7064a2bb289cc32d05a23cf289bcf8d226b3cd43505133822236cc3fa8154a26305b41c28182a25f0ca44ce4f1b82ca0dd478d512d86ea3b4a885cf6f07893bbe29a84af1ddd3d6605783971eb2064a87ec451016206347d6cff708f93df61e38f7d06011ca608d83290eb61d5c39487350ed217b40c980d9078d3d6e0b283911eb5386e0868115004137f61ba837315211b2629683290d7917fe2ff86030d9137ee6b48fdf1b6136de589868d16150d1e0b58182868b0d146e28dfd068e386a1a2c3451b820d0c6db4345869a0d146fd4f8587ea135c28b4dc98a3e3eb26d9cc7b0a663f2c89047978f2e36cc13582531b9136ce6f8825f1b6538e62cc85a10c1503fe09280fe9b0314e40408f85207d305e2a9856102fd080e60b8e39040636027c0c1b3035e0c4a283c5071f011136040910b21f9104622684470b921042895c53902aa055c0428336a25314e463d8111087e05523cfc4cd0ada1e0235cc79f086513d635c84f50d7d3bee352831f0d1a3bea7d6cfad0d7d41360b2904c80eb31ec89080751f9520ee095807f0662056a3fec51f0ff920e641c883b0041449e424884b00414496094807302a9448e088817ea243044474b46db8ae214942c187bb1dd61a3478381010db5447e35786a905e13bee28f90d31df6425a88ec535095e163288dc571218b0fec7704fb18ae21a341fd8f0d1f621382830c4b70b1a141c28584910abe066a0e7c1f1039d3e262968f889fd314b47f44fe18a463f82763c52d1d8d12362a8848c9dcb14747724f1b872e3c6a750c2011d412f262b38bc89fbf094c8624fd7824641827cbc51b1fad1c662968f9689a714b47ef40f789a603da1f7c3ef0e311df61f7877c9cef012c73b4d8788b6361a1ffc03107fd404e2969012a2330274123501b8262406a13ec27d0f693c3e0938f0ea22f15d47434dcd865e04ac6e651158dea0f82889c6ad0d521b2478586ec9d6f135475b447b8942105423d5111819e15f43628ee902ca13ec3b3510f89aa15dc886c563091b027c24650f987e616bc2ce857721fd37862288de09cc30b2c73043bd877a0edc1dc8cf49cc30e1c1454bdb85960a3a34dc38721f10bfe17f838705960f7c08283a517b50bfe2ce800d0b4a005474e82ff00fe40ac168822f17b63cf40f042ff8b3a16ac1f98c7b0b5e16948858e610b3a16bc34d8d6b05fe0b5c44f4e4b90be24126b5c8950d1a22ba17fc84f0b3a003474e85ab0c6e35ac17f885b115e22243138e4aa21716942ce860b0ee618225edd10b02020fcc63d85ab0b5e16942ce887d112a22bc1bb86c50ade3984346851f17b542ae85587f89dcf146c773510b90b644342d5801b049e00342ce838722160b2c143874300fe03cc331862ea21b16ac00d824f001a167442d838705960fa414383330e85442e2d5801b05960e1c127828a8db715c436d910986e2041242fc8ed0c4e217a883c38302da0e9482c4c7b8aee31ea882c52f0ae613a2881c3f307ea16942ce8535097a111422380830c1144061f985af0b3a14cc87fc69509d11ff634687fca1db16742d785ab0b4a39823b9c4bf21e5102620490ed0ee6352c0fd8bfca1fb0fcc1fa8539089543ee86f8e7ca1f30b2c1f441b5836a229413a8c4286c30d842b150f7a1ea36f41358daaa1eb094c12f8dd49cc714e41f983f50c0a398a875c4d707ea239635790ea91af239424e84a711ad239647284a111a931ee2998c7aa1e70fcc1fa80810a72111a878c4b921dd388624d8e20a1df0fdc1fa8f2aa1db10246058d6703d236525d9c165176543ae095851697672ecc0c750e982620c52873c3290831405605d845b09211ff62b7901509c91b5625887fc8a7b1b5429e86da9dc715d47714f078a4a3c1a872c53d0a963bd2871c5cf0821436e002800701a142be1238249000e42ba2c4c1b303620db20d3c1a70b1143662d0824a849b06c412685ab004142be2cc81c2a147013407650938cf20b9a843c1651f4918a62e08628a0fb19e407a82e4a0d7184411f50678bd2076a81ec05303b13e86017808a9f3701340ec4f49809a179c0ee4f47842e01347a0c5e903b9074601f81d09e4f161c202853b09e611f2790c51b20cd296e2338a5a8e8317e43d887409e2f17a47474ee38a6e163a753c39d02ca37a26b5cd751c2a07f46eb42ff840e08046b542fd85fe140417e4ea183fa080c6034e77829203e26fac61704fa3aba6f7c43f0e3d073e02185dd052e0b0c75381ce9bd302c42528c010321378620a84a108f9239e47488e70041373629b81569b53123c24b80e70995361e0618e7681bb127c06e461b8a3a186a6b7c5230942160a6afc5230d01356e29184049aa3014c227411389e6)))) (q (q (ReplayFast.packedGroup 6 0x1d5c18185250af23a6c343837f0be210a420b84cf0f510dfe58c8baf15e9010689e87bd0f56397c34287190b763ccc26987b9064a048c35282f70a4a15e42118e9911260dfc16b84bf19ea2ed468982090f5212742ed80410ce71df4345437f864a44f43de87ab1cbe1c6435281230f721d5c18180cf20461e54339837f07062c0a1bfc5bb0a4a15a42bc86f51c0e2f141bf87a9129a1d942ed84ab20b61f42339c525064a3ccc7c684d320461eac09186a50af23a6c4a28afb007a3f5c1c5869c8bcb1f0c361855d08b218047f245df874a39ba083c5250ad2397c3f087e91dd619245db849d020e0fbe37a86430f8619cc3614107942a273c4f44047899a179427087a901ea100402385df020e1c741f7490d87362eca416c82d20462432416cfd72046263a34ec69d095624c234ec6f51cde18ec3218931203e2b4a0c5c18b1412062c08a8b5d0a4a15a44fa8fc113f6129c2c187bb1dd62e74149c9f7139e277a0c5c11516ba062c4cb82930aee2f2c65882d70d3a26f441783a90dea20b41f28599070e26541248543131532c67e0852513970ea437a86af122626f437789950c863a9c4e54bcb822a2d740c582930aee14942b4899d094e160c3dd8eeb0d3a26644e78983173b0e1c08245818a4a15a44d18b9d13390a4e4d1899d1fc226aa0c5c11516ba16040c582d717962ebc658913d0f763bac2b483a90dea1abc69783e50dde34143758371070e139c36086d919e2189c1494bcb979632c61d486f51f8234bc89d8b02979744f43dc87950d2e0ea437a86af22a21bbc6a28499097218ec3468b2f20722c62262c39d210d062e08a8581227a1eec5ae8f0b0ad215e41d486f50d5e1bac37786c10c8613140668bcb1c6e32c40c5878108a2250c0578ab29e17129c255893e8b032d7488a85770d3a16025edc38717b516062b48ae315be129c2c04b5796ae018c4a94b5d96ba27d475e8f0b14120b5c1d486f50d5e1bbc1f28643070e414e50090dd0db6277a785ca0907521bd435786ef0c86033434b8a01122e27b44ff868d016632ca5aed15b16b920b61d486f50d5e1bbc829882d1e15150e1ce8542a2b70ea437a86af182e1baa8acc68d15f5454634b83a90dea1abc3778d451a76190c346849d165d4456578869721a2445275ece991d7a0fcc203869520a71aac2d885a30dea414a230c4610f4a13828a4cb03210e44ee1ce8abca22b1bd46a24fc18dea3b2a5aecb5d132e13542bb8e991d7a101c2b485250b0a1ee406786950cfa19ec7e08adf070644527e0d08707163f0288ac16d1ec52d7657885690a4a16145ae915115d12d7686887bb1dd62d741b88383070e14f43138a92a1a31a345744b5d95be224c5ae50ab87524452853c9cf06ee1d8611d87609ff3129c85589cf8d8a273a315c62b0b693d8e37a83a50d9639bc5ee85631e9f18f4321845e973b1a3473d4b5d8dea0e941f147618ec20d4a5aac3a91ec5273e1bb90d092c712ac24e89628ce7180433984590c6d1b6e31386da93830e947fc45198dea0e941f04115822a14645878967824e3c9228cc115161e14645a08b4916ba259c29289c122b6458c3fc49c182ce270475f91529383059c75f85250ad2273c5c48e5f094e429a4b3c5250ad2259c4818e7a92cf0e9c4b38b8f20da27024b3c4dd0a4a15a45aa868d16c514665a0851912ce2d745ce8b48979b047479b4b9d874e44ec08086850a4a454c2bb907f0a62269c44f889d09d2047479b89491d0a02f43818e1b079a02e4077843f01d5259e4b385190d0a3a648a98ba692cf1464481c68d1691146629283a7179a259c89d851916ba1a9435d87e10fd23bac3248bb7095612745ce890312913c7606086ce92073a144828903174e2e8470d845b1e392e768ad90bc96bb0e9c5764519874e44ec29281670302146435286bb0fc23bac8ad8b488a330e9c28c8b5c92cf14942a88577139e2d7472f87e90c922edc72a849d12ce3c745ce4bcd89ba0e9c89d8697112634624b2d0851b0124ae298822a822b0454587479f8a123fe208acb49022a28145a085250f3e0cbc7b091530d2e04ac2be85710d5e3d3c1c1838722b61fc43fc86490f4a2edc25384ab093a24ac7ab8b6d1712059436284cd09c211843b3492b8c6a15c48ac892b12ca14e43138bcd1f693d3e19786af02560ea418a8ed11ec20414080810b1cd21bc42f48f4f229145662658fb312ce39ec4ae4fb3895634e27a7c12b210a39f403981dc96b70444082479f968215c4292915922b61fe432487a5176e12ac4a48b5b020204443cf4b5b8a4a456c3fc8649176e127424c87f70f561e945ad8c7b0aee14cc89091010ba61a542d88d2b02d205ac7a780f307ae054a5adc5250ae2454c5ad86a51f561aec18c902b14912d6e5ae8b5516b6138429c808108363eca8acc5250ae2458408281010222043c8ac8bb7093212748a485390102104420d8b32a02b106c80a51638c922edc2538b1c96ab2d7473d8b54a2c314942b88105020204448ac8bb7095625228acc7bb1cf21e7e7af8b3a8da73bac73c85710a3e1a3427086d30f3d39ee25383fb1cf6160a08ac1151409453e2ea8694822b2d045a4914f0a4a15c42c287b90f761ef40678e791dd63ccc8b081011ebe269c080915b1f1a0c648ab8b3b022a15dc26a889d113e0ea43578ea51c3639fc5ee915915fd) (q (ReplayFast.packedGroup 6 0x23c2eb8a750c1a29645c745d78dee15d42c785091382017484585910932426c2eb86530852224a329c05d011e0f2c3778653164229662fa80671839175e08d891f14b2297c2eb8a68970f15d47aa8b4896f71bdc1f383a91a362dbe1928af0888700d43a14355888618320d5c1a903560d525aec0fb05e529561e889ee80af07640ed80570bd5103e21f87f5081d26561d2838302da1b2c1b584d50aee2f744ca4a158146093a037c06f03a608ba23bc1ad03620a1a239c4730a7611da4f7c04116891e7e37b83a50f3e163a4e5c561030526f61d283de932b44c40ae492b8a3e3d7a3e8c16d0d960daa243c4870ac51c4e2d0862e80831f443899153076a0624020892b12f11c4e1da8189008215d437c858f0a12164424c90070fa23d5484d89c10e260ed40c480410df224ac6a2498f8df20b341f4498b8c4e345a2d4c5990b521a523f4c0b108f9086e3f4821a92af455c4d3494f8dee0fa2499cd17197204ec5f6471d8e3a2692498c231229608da495c6970fa30f443e849298d8a143482848998cfe453a3fec5cf09e11fa62cd85a90c5d1f461da818906bd1c761928aea8e271a3459789a315f6251458c811b0baf05942c0450d8afa41321f0c51f0a522e1a1bfc2d7082d0a4e1e586ea80830454020835f14062824149871d12e614940808325179a245c19282f713ee21dc37a869b13be27b4313823b1c2e1ed46df429392e60a4c7e08712852727d41bf89170dea0ea435784ab1caa1bbc14987b90c76190c27f879517ea27fa1bfc2d70a4a1abc1bf84288527149408083e10526245c37a83a9059a143479b43e18a4a0dfe1c382938ad20a4c3fc86f5075219243778bb70c8643721afc11500820f841af837f0bad1d9624e8bb68baf04043b089aa86ff1c741bf44cf8106175a1bfc1010ec2133c1bf45e58dea1792267c1010ec21bd416b82f7099e21dc34d44cf8a4a15a42674761824644f41928f3508310d7e4d2811500820f841af871d85ee1c4e1c186f5074a42821afc3e1022a01041af8101064a048c20c8721019e408c5bd46c38ba23a721afc9a502020d7c361816d0706432426a85771ec51b0e352832502463d922a1c57722610d7e08083250a5a0d7c57e44178dea0fa21f0c041022a105c1f08543132d15361c186f5074a2fc2231c5250ad2118a2a1c1150082105c2a18fc10229150e1f0854d0a4a150c37a89cb07522fc22a1c525070e26f44c586f513960ea435786ef05ae265427385428a9b0f84389854d0a4a266437a83a90d5e1bbc3218bf1131a2684753890a8a9b14942b4838707ae133e36187f90c922edc24c84a7093a133c4ce40bb817640da231c4cd1e0e3d7c3fe84630f421532389c3e10e2614942b485850f763bac36182cd21551c4e2928569070e1b0c82487f88d8726644e789828d830b5c37a83e687c30f842928101227a1ef47998f8d06560c647e0838314720b4c28c465584860daa1f0c3e1227a1ee4067914887c31494080913d0f7a3ccc7c6832b06321eec77587b9019e15a432a8adf1472421c4e782d30dea0e2c53f838707c119562928101227a1ef47998f8d06561ee43ca80cf02361bd41d486af0dde1bac31d86430d8219548378bf11236290c255901e8cab0c641b88edb07ce1ad432a8d40882f105c4d2448389fe120a20bc115082e0e0c37a8fc1074a177c5f88643129e2afc06680af191d186e2ea87428a1b0c641f04417882e186c37a8aeb156e14344a383a90d5e02bc65786ef0c86033230dc2d708522baa20bc3870dea105c1eb82d31a360cac52344178dea105c30d8aea8a1b0fbc57e441787522baa020c041082e280a1ccc39913dd105e20b8041022a1b0c4d28b45064a05b41c182f70dea27042868f630aee224c34b90c91c31179632185e48d872d1457e8b9d0d860ddc54546c3934a1b0c5a28afd0ae20e2c0b286c51516273c3b08ab68d870c9457e82f707361bd443b8e0c882f010420b8a028d3b15dc2b144178082105c4d245f185ae0f7a20bc041022a2d14575841705ae2e742f8838307521bd430dc6af0dde139c30d468b96d617d452a461b95fa2a2c2a18ab68be30b5c21445db88363ada214c3a90dea0f9220bc41708520e0c1c383a90dea1abc377864309ce176c4ab8929126608ec1ce8dc68bb7046c57e8b1b166205942548581882a43f2214c417085115e62bb807d80fa3a5a214c3a90dea1abc377906f0c86251c55b8b311636291c15c80af0e25105e7e08afd07521bd475e8697219238f41f7c39d156d062e2fa856d07f63722083c68d0c35010608a818b008225cc0838a090a4a27ec2148898820f105c5048b9d097e0b5c0838b9d097e0b5c1f79052820f3a645d78685020d10a65ce85690f761ef477587ab05263a6c5d78a00882f282408e8325122e395483687bd140215dc4954041831604540208417173a26ac2928429176e129c4ce44298f763bac2b4858113062ebc4e78998882f0dfc4d58b9d097e0b5c292841708522edc24e84cf87de2682214c4bf05ae1ef43d58fab12fa020c079437f8a4a15a41bf8584882f1a143468e9913450dfe3dc80cf213a242a020c1230d4a0bdc2928579227a0c943dc87bb0f7a033c3c787ab1e66408c38c8e5f09a601041bf841708521ea45da8bbd07b2041220bc6f51a362dbc5d7889286ff16ec26983250d4a) (ReplayFast.packedGroup 6 0x44042e98726884b17d46e440038082000c212462183263fdc61240038b02000c4d544fb8d5e411a239ce8d0d75000e00185810aea1b4c4d343fd86ea0e447868f6f0785063e3658bdd06d60486310845e80071cc42c08e17024226741fe818f134e404c2b880030de611cc76584fb07f613843ce80cf0f2a2b144c88fd7135d13ee4c989b105760c7c0918f5888e726e44db83fb158a2e1c27040038ae2000c78643fd9956269a0c7c68d1345048670b87310242063a1f8c0b108a215c42be816507221b140c88bf10e5e13ec3c0418f8b02269c2c0818f0de6034c0c4899913423b2c05880cd0672265c18f8ca883571eac7fa418f9e362632001c00306ea0e440b284a90ae21fc43fc87fb019e44443c587711dd2064423283c509fe036421a41218b02269c25a863880073c6c36283750722059425485710db21fc43fc87fb019e1d7488887930ee2063c0c881ab06a60fc42298455078a047c09082bf01ae08fc239874507fa000a70bce170b02269a70bc5811796242a655c5751955309624f847c958b12a4228904e8e63266c2c0cc250e6215d42c086d30652046c56247318b0215d4369911712911ca6352911a8b033094194858102361ca45d0873106720ca408d8ba10aea2ae4194811b1742034c0c486f31956033465480b1156538364a68dc78d1a25126dfc575226131ce55e877d8d1a2ad2394c581184a05b42ba87290efa060a5b1c75315871a5c68c477d86e21df455c8bcb125d1df6194811b072e0f0c76a87690ed61db429f854b019e3bac3d58f33032617b487380b502021df43428ac30ea62d5e2978f30958715d46558bcb12851df636b8e5f16ae2f2c5b147298b0231cc2c0872918491d4e8a98b488e5305b41b887290e633b2c3798ab88e530ca408d839707861db479990e7020215d40bf47218652046c5d0852d0afa1a941ca873f15861ca439883050602395c0c980430cf215140b080b101b20b9c2f68ec70ea61c842ee877d0f5134d61fa8eb899630e5c15983c6995f0de48ae4cad864a2b82639c16d201530962ba8c250da62c3a612c581184a0c945878ac915c13096612811b0a5a15d449e8b0f160a32ac254806318e62c22564c6f31d952b165d08ab88b1712bc20d853520e63bba2c0c5810b162b145814ac38652046c5614ac58652046c7698ee90e623ccc20c810122112b0e35283950e7e1c8e3b683c68b171604194912d0236162c391911712762e845554723865244b42b8811b0a5a2b0c57a8afb00c60fec34687230bd92b0e49d8bcb15fd162e2c0858b0652046c5618ba1225a2aaa561d117195d162e2c08cad0b160ca4896811b12b22e84564458b8aea16046568329225a046c3798cab0b1612646578ba115860ca408d8ba1225a018c2f68721019e1e548178ac4995f0ca4896893a995b16045e58329225a2bfa655c6f321352fc62be84510162127c87e818d09f21e0439745818b022c4a369c6f31df916062be8c250b022bcc58581650d8a1b4c3978bf08b03046c2ba8af3127a05942c08b0e983b30745794bf197e23e922c0c6f30b163bf424c84b5160a16045844c73816210547d14c2597962c3a60ed08717e32bcc1ce8aac97971bcc2604bc5863e425a5d9c6a5063e1aea5c4c5c50c0d1d662b889ce8e7f0ca43d58f330eb21c6472f90e70bda0c04182867901ea0b9c39f81a68e3b1ab437844698d8a15c48534425934a2e2438e80410672297c5758041161a0e5408d816d168a2ecc55b8b450ae21a940208b0d023614b42be8ba1128e2f1487385ed020206142bb86971672432470c84251dc231cc58d84691c2612fc37d4bc5872a1c8479980cf0eae1db45dac193060a0a5c1e34bb38ae20dc41c283c31daa2a2c3b5854b0c4e3cba5c4c9a514be0104586811b0a5a05b41d786af1d961b2c8238ab7072e1bec5a285710c96195c3218b31016a064c5c4872f0d2e2ce48648e791c7638d423384e097430aec7ac4b8f859e0a2a5c4d10f195a32ac2358c24942b136c50a816b0ac52e1e3cc87a294bf010452f4b6981e6122c0754acd959a0e5c1c88ac6959b2da41ce8acc96f7093c1444a758b2e412a52fcb0d168a269457e8293865244b2020c04105261bdc7714a599c2a17d45c447138b2e1c4a52ac59d0b4a181a4f7c3f708b63bca4eac22f1d6a08da099c16b0ab604ac7c08f8502663bca306c60d1a6926061918aea92db147c80c4913892e195c24847cb8afa059436286d28e3f040408242938e3e0a4c34b8b452192351238fc3b50dea045233ec08121ad0a4e0208b5b00821f2c63d85332242174c34a867d0cf60a4c63d85332242174c2bb91010222054c0ab803302521c7a3e5cc7b0a6644842e981110aee44043368727a0fe449438fc5770d2a16c47a9466d822231ec6d98b5b00660f640a945d780ba0b141f44041808229542eb89ee8b93103401b810488171034205871f0066172411b45d78bae1c9c3e5857513aa244c37c900705a616444e28981011e19b42fa806518391f2e16b89d48e4f046c2eb82af0aea2ecc5c38a5912da2e9c53a80611f121c9c3c487150f962e3c29a911d0b1a2e8424c8ed894b315d437c90070b22023c3368a5f14b22dec4af4bb38bae0b4c5a445d78bae26aa326c64d0dd12dee0308bee94bf247c52f865380c62fba2ebcb8716f601742ba86f72116))) (q (q (ReplayFast.packedGroup 6 0x4447989101080e410434a85b11f9d01060c783b9008e000c0ac85370aea16347718041066e109430780330d2e29b43a98a58806731ec6d981110066054a212c041031e0cdc00181590a6e15d42c6842518f6044422fc43f02a51096020818f066e0ee45b1418f82b215d400185370256063c899840b8772011c59d43fd864e29120c7c00302b214dc2ba858d025644a47438047128a000c0ac85370aea16340959129223a0ee4023818f174e2cbc1f88afa831f01040018159077214dc2ba858d025644a434b90850ea61abc5dd818f0a2d0ee600181590de63b8a023c04102b2000c771804703171bcc5874047831605640018ee30de6011c18f8aec808f056400185370aea163477186f303162d2428f8047097a0ee458e8fb115fd0ee62b6851f0aea05b46df8aed0d4a3bec88d8627153d011e0ac80031dc61bcc0238948831705640018ee30de613743a98159000604ac0238ee30de614dc0c58319064e056c4a4807f1491062e1fe800302b23b8c02383b90de6147c29b840b163a062c7d88a5710762562205c6af02563b8c379851f0a6e15d42c68499075e411c31d8b1d03160fec88d8a6b09fa1e743d187950f122fd421a805b02b60cc448e84b714cd0ff600181591dc615d402386f31d0e25221dcc6f31691011e023815900060b7e77186f300822c3a156c4511849011e0018159008e0c9c156831f05bd0ab618c8ee30de6137429b85750b1a1264095815702b61a5c080810f00b60ab434686b5149a3b948428b20855b1abc09580d309ba2eec28b843b098e10342448d33191a0fec0578aae808f011c0ac80031dc61bcc4814047800604dc02382ad0006056416fcee30de62bb2156c15900063b8c37984dd0ea613740ac80031dc61a5c357812b0de615b429b85750b1a010468c8bbb0662145c0c782ad0c1e34fc16f85f514910b7e5b683fd16410ab6209856d0a3e14dc2c68499223a10ec0aa810109ca40643ce8501019e1e54774822d8fca2be20c7cbbb0d5e034c0b686cb075e158c823848d090a32340c7838505be31020acc0031b92117c2128781000604dc0ac86a5063e0e540238b1b0a521aec3ef87eb1672033c3b88fc90786057c1b88ef8808f0e5418f86a50a3e15b4791804682b32bac22f8003025608b418c81591672117c156842500822b3457e8ab71636059405783fb03223b7c535422d855a000c22f84250f0208b420582ad08be10943c0804112ea18645b583fb14d62b347b987a6845b117c21287810006078c160861916d61a2c25485290316019435f822d16ed0ab635780030256117c3c08425075e411c31d83b90632056418a8b1b156e2ce40e483fb015e0aec1cb82ad14d61e943a343b9875e000c357845f0f02109431083b90817102c15d8ca91465102e205872907c219fc56b440b94ba28cc294867e87731abc1d78621208e3b2c22f8781084a010426e8a51136e0abc15d82bf1bce28cc5678a7b15b22b5470b840b070a195c1dc8e2094a313743578003075e1884765833114c926de26e86af075e411c76586fb0d2e19646eb4621a08e10943c08e370c41117e3c0845f136e2942535c51f0ada1382023c1230d4a15f428f856d0d761f7c3f080cf0eae39e40c98305060202c40234a5188be10943c08aeb02462e8455b445f884a1e0422f8ab715fa3c6c5a2497585762ada30cc61909ee3d6a33fc39714a23d6230cc3911589117e3578003025614e43c0816d0d960ebc8238a6b12ea135463d857702223a647da85630c32101c22f80a30d2a19fc1b74a6b864e421452349758fe60ebc357904700061e0421289751c6a42145354e358c420e5c56b46219c6a13dc279862092eb0ebc3579047000610943c0851f0ada38ec523897502022adc80c82bb0a023d6271dc781084a38d471bc397156d38d616084730a0213f4310cba10c422b52537c18f0ac529968238781084a29941cb8a3294cb29945378e178cae1a5c71a4a65893e29943218a6e9bcf127c56acad90c862b520acc11102b1372634291430fe532a63948ad6970f02140784ac59eb6294628084728c4302c422886209373048c0588192936f0c7c57547e7864e0c7c52841598aee14cc6d987f502b108b63f38c7b0f1208b24d8c65713431abc3c5c3af208d1ca62bb8533022236cc3fa8728884b10944a3472982560cc40ac47278a72044483f912518f60fcc3c5442580061e04212872706320c7c7ab812b15d51c9e00180810a72010431c87270202043c5a286971672106c2b890c91256425c2668b310f3a1a7c352845115d614348428afd148e3b2c1d78ab70df6411c1cb82b70cb2379a393c00300821f545a044258f02000c393842506320c9c523902b021e2d1458d8697167210348649090884b000c3948101168a1a5c59c90c9212e109435289a115d51ca639487f396721a345a247939ede0f02394c3e100062ce439484248e631a9486944258ada2c6c52383fb08491ca63c98b4516361ca457547278a6644843938685168a2c6c57587310a521a9418f87f30e8926be1fd8e2293430cc468c4993859e19f24c8c3850209106e20d84b3082125d60958085066225d23fdcd3508951f566c086050fa91e4e198902a8f1739fc695478180822c323a2c5711e191cc657e872f82da34aa393c5330aee04ac899463998f615dc29981112242) (ReplayFast.packedGroup 6 0x1f1406787570ee2011402f8af0808b1a9418f83950246055c7e48305078e064c1b8815f052e3be439f89aa807b011401e80470ae2010429285850f721f14067875d0ee22bec0b2839106ea1b140c883c506a60a5455a4047967e00f62b6851f008a01042c287bb008e3f843e5803d15e9011e2b6851f008216143de87870f72033c022814d16063ba481184ff15e2011c01e8b20808f147c2538fd107f610d4080843300b617d40a983311499011602085250ad216143dc87c5019e1d5c3b8804501ba011c0bd80e315d1037659f8045808215a429285850f7a1eac34b83b5008a1a347f08159176600f4571405f8afe0ed476580dd0df50116020803d1642129c7e8810100be2bc40228b4880bf44240ab40459d960ebc4d8805f1a4900f621180030ad214942c287b9019e011401e818f15f60e4484389a2831f000c2118045007a1a5c2b485250b0a1ef479987ab0f721e5406787bb076a15fc0a6868d1f2e1f2c6a283f90df60ed44cc8329023617b468c86bb09ea016c19f84fd0bde11248658499096208b449d414d93563c4c581403d8d2e15a429285850f7a3ccc3dc80cf076a15f40a68b3f008e0ce40bd8d1921a2223c4d186a5072a0474269803d0ec105ee18f8ae8808f0ed42bf8ead0d2e05ec76586af075e26c4823877d0c860e5c0238b2e82f735144d886af075e34e48238d2d093a190c1cb8ad2829b1a5c1da814d0d1a056419c8d1902c30c7c194899682b315fc3468d450df626c4205414d8d2e0ed42bf8159068215a429285850f8a1dc43de87ab0f721d5c06783b50312037419c814d1a3226ac844908f0d4a0e5438c87210e7e0c140c983c71962073a0a6c31f065226ca06ececb0d5e0ebc4d89047157a190c1cb8b37008f127469240458d2e000c1da857f02b2011c34b80030ad214942c287bb1dd61ee4067817b008a2cfc57d902321a23c32022c0030ad214942c287bb1cf20ed406e868d1f2e24ac3e58d4507f204043ea912b02c219a402290df06e2053404281571a320c9c52741618ad214942c287bb0f961a347d9893a81bb000c2b485250b0a1f1438b87bb1cf21e3c3dc80cf031e29ac2728d4502c2040424c84b1097e198c06e846d1a85063e58190232111058600185690a4a16143dd8e79076a13940b081010fa905ee0238697000615a429285850f8a1dc4842817b07fa2cfc57d83911eb905ee0958539000615a429285850f7639e41da817b0d1a24ac3e58bbb020225940aa86af1f6a145c21d8fb31a7212744aa417b800614940bd84b1097e2c0c4a68b3702ca0e446f4417ba10a04ac00185690a4a16143de87ab0f7639e43dc80cf076a05ec4b280811eae040418c84e307f22c0c2248ee90bde3dda0bdc5690a4a16143e28771160629344a6839102c70c9c16083c682c33ecc4a640478d2e000c1da857f008e056637d87531a89038e352839502460c140c983c7052e2ad2023c341000615a429285850f72033c02384b1097e058c1dc8401008b000c2b485250b0a1ef43dd8e790f721d5c067871f008903761da912b0a2614e44a680dd010a181422583f908e22cda06ec3b5066e054c02d80dd01c60b04534405f872e2af2023c3410a721a5c00183b5008e017c59f816101021f54087841101e6144c16a83371ead017e00185690a4a16143dd8e790f721d5c06787bd008a04048848158808f011c2a9816d0a72000c2b485250b0a1f143b883b5210a063c1fe82df12ca02043b9810f02f610442c480ed01e6107c779809d055e017c1c583c6831f421429c8697000615a429285850f721e541da840b05ce2594040810f031d104e24e8f9288171a347cb8d391a8a119c6a186af075e192c82342e785ce0c9c52642e78ad214942c287c50ee2253452684ab058234ec67d83c70cb20e2c27d404782da0d0400185690a4a16143de87bb1cf21ee43ab80cf008e12c425f82e707720604080804508032ba44a28b2f072a26e21dcc00306e20e140ab8ae909322bc436d8a7e85cf011c0b1c9b11d95011e1a085390d2e000c2b485250b0a1ef43dd8e790f721e543ab80cf008e0ee4080810f008a2cfc0b08081083610445978413093a114423e80b50efa34e20b0c5690a4a16143dc80cf15d225147d98fd70ef901162be84cd09ca24ac271868907da100457888a90d4a0c7c1ca81231cae0c043bf819302c2058c17380450e010ee6023816d0d2e000c0c0837102ae2ba40acc1570ad214942c287bb1dd6056457841578a4a0c7c3ee40478a72000c2b485250b0a1ee43ca804702ae043c16f8081083610442888413165e12745fa863b0f150b7e34b8b3f05be34e41d78d25072e1df216fc963057b190c4d0415782da05fa023d0850a721a5c00185690a4a16143dd8e790f721e540238101021e24ac27183f9149a0c9c0ab894d0102063e20d8411166e104c24e84511f8a11f20abc4ab0582344c69d8cfb029e19ac2244047a10a04ac0b68539000615a429285850f8a1dc43dd8eeb076a36040c0815706e20e1418c83c907860e5c02381598d1a14f47cb84671a71011e15e8a368007000c0ac82df0083011c00181590a6e15d42c6818f00820c6418f8ae918f6044422f80328083063c0ac8575000614dc020840b0222448c899810502be05b408c83711daa0e441ca8ade8083010400181590a6e15d4205907f18f6)) (q (ReplayFast.packedGroup 6 0x188620a8d5b0f721e548124619a0921dba30ac035037d180e5f78ccd03d233722f6c0eb01e612cc068439582460e540c945cf80062c9a2bec31f15c50eee07580f3015a126423e43b7876e0eec67b4549819e3ba22a1c3bd1a3913e60d981b106c901be01e806f162510d620a849b086901be01e8b0700de15fc001446382460e7c7b844618b9e1734274414382863dfc7c7441b8f361cdc0c6437f9d5e03ba0e9c39b0a7901be01e806f03a505661d486c080df150c292806f02b20404088810f08c20dfc29c80810836118c27c857c86ff150c230838300de0564080856b007a15242be82e71cf21f842f6837f0a9a04522bec54308c201bc0ac81110a9a2cea2a4c54308c201bc0ac811108c715348a9446180de056408781110202150c29284610a72020420d84630d1a13e678382e7093239e420887e10a263d5c18c832f0d761a94572849d15cd118e2b58afb164a2cbc24e84510b061ee43dd87950a1a3bac27c875908fa2a2405682cb01d511860378159022204042a1856b007a11842a482e71cf21f842f6846315ee1b14773837106ff0dfc59444638ad614942be8e7b15ea059436284628bdb149418c832f0d761a945728e7b15c515262b585250a922c6459284a7022a17b437a869a8bdb0c6419780dd0d4a2ba2230c06f02b204442a1856b0a4a1a342a48b19164a129c2c187bd0f56118434d86f522a51186346832f066643442388a4482b3150c0ac854300de00f4230903f06320cbc31c85ed0c0604540828af715ca0dc43628fd28c070b5c33e45eda07e0cbc5ce868d21a22bec5448b2507360594234877c88c3150c037803d0bda180c23084fb822a2ca2230cb9d0ad6149423085830f763bac30c86db09f62bda230c2d7173a15ac292861908c22c5457b86c506ee1b5c3fc87f70f4a1eac270842b09ea1adc18c86a50c2a2b92230c4cd0ad639ec313846115e918665438e7b1509180e3018b9d0a4a1522301c5331a562d6c019866d00ea15841e58f448bdb2e7429286850d1a450c2a4c56b15f62a245928ff91631150e2b5852500de00f42a1872f160e1a5c6db8b0b1cf62c1429c80810a9204040878f0708361274584454993221f5454186fb0c6a457a2a1c56b0a4a01bc01e857d0a862c1c5798db7161639ec0b286c5160a118c08087d5161d150e2b591430a661a14583863900ea2c14019812b094e0c64570835f8d4a0372037c03d00de074e3c08b2680df00f403781d303120d7c4cf41d380de00f44cd406f8a8601bc1c1856b0d421eec73c852502b2040427182e706320cac4de82d1132a29120acc383020901be2a1803d161e00f4583803d110221fc2b586a10f7a3ccc3d587bb1dd61ee4067811b0a4a05b40ac85771f6e44c4541862702fe04043b084e3027e2b8418c832b00b628f416a806f0a921c0a037c06f03a63a74301823482b31a5c6db8b0b1cbe056457045438bda150c4cf46158dea0ea41f345ed8bda150c593460f82360d9c0c645ed8a8615ac35087b9019e2bdc843839d1561150e01e818906be150a2a4c3710db23cb40754543807a266c52f803d227a1ee40678c1c88c3273c49484610ff114f62b58ef489f71b141bb86d689c715ac89b44858a3e41ea241c51f0ade1a345d9830f1e1911c6294903088d701fc163815b046e08bc094907888bf2e4407044558ade114e3468f0c808301041e1443385760382212c59d0041102e1ba8fa88803033464743fd8202425a1dcc49b20710c9e292814c85cf15bc49542978ade3c320d5cb830bea298201ec03d03562cb2116c3291da506ae11681ab007a2c9c57b85250d0605340b2839106ea1b143dc872d019e1d741e2819106a60a54558422d807a08b434b829685bf0dd4362910b0dad0a5e592868d1a8a1bcc594422d80a21bcc01e8b28835700f40d5822d076a2c9c292814d0f721f1406787570f2a1dc4558829715ca1a9418f812317690a5e1d786af1d96411c37d863b0c862c8c05a819103261524241423f85762522116c22d007a2ac4572831f02462e844a08bcb165108b601e8ac9165106ae1cb803d1561063e80087bc829b15ac2c240e38ad6037629290a880bf3dd43f540478c8e411a022c4f71fe901060238ed4807b011401e8041160625340b2839100be2d1429285690b0a1ee40678191015e2af201ec045007a017c0208b03168a05941c885250ad2161439687b9019e05347749023032214cc08c8af1015a20ec5268327078e2d241578f8b00e901062b880410a4a16143dc87bb0f8a033c3ae8eeb0ee203740b2839106ea1b148888ee920463c343ac8191078a0d441a9845308aa047c34382e5052a1d4411f40dd8ae2010429285850f7a3ccc022803d01ba0dc40828101022226641948f8c81bb01142b880410a4a16143e28771007a055c56f80dd06320ca47b0899881bb0f0c1cb8aaa808b01141b8803d02da3afa022c04102ae01142b885250b0a1ef479987bb1dd61b2c01e84d501ba038c0b685771a5644c43118563132e14f430a83291f1a1a1431b81010ff9038e1da816d0aee34ac8988339132e29fc194898a81bb017c022803d076a0ebc3578ecb208e1bec321864b0cae037469b8d29072e1cec00140dd8c4e03741cb8d2508d630d206ec54314f1017e2bf8040808f1db427b81aa808b0d0401e80410a4a15a42c287b90f7a) (ReplayFast.packedGroup 6 0x2eda2a1c6c506ee44fa286c6190789141e18f8393078513ae1ba838f0785122629b81310d5e0ecc80d8f0514ce3b3c2ad858d0a2e122474f405980b2077220fc56b0a4e186420f44e58a6e3e9a267c12900e639f20a0c11d064a05020c7c523082a063a216c7f509d50ef624e8bb7159a1ee21dbc543077a0edc68742ab88ce10b420142418c22090214ec29d1a021ebc645429d899e0a741558cd0899f321414c8c828117003c003808a897b2294621827904c63112172c67905c911ae6918d2f079a341221ec13114d215840d1441f863a296220ec31d215910462958f3e88131be484d41bd896e1552089c0b5072e06440898fac80eb14cc3938074837704445d741959a5e1a8c686412588b2125a02ac011002e032a01dc0810a720b2c2d3868703760ccc01d8f0f0702264c07581250bda001402a81290bc606f4871844a824b001c5da403b81020b2c07984bd01d6264c0dd8333089a0cbc0ca86870a72104478a89b70a0e05540928a4700761d0c00385ec807700ec0ec8408807710f40de803b20ea0a22208c1bb06661a1c0a582cb010203ac1c3810f0bc639b44c841bd8e263b120ddc0811cfa1a1c09481bb089a14e43fd41bb8102054c0808e7d025604a42898ad3032a1a1c2d38539099e11ac0de81bb2166104486f84bd070e0bfc73f81830bde15945d587f3083a28840018b92883b147c27286a515d5065620e80810596169c02e8153099e39f4094811915a614e434380f30966107c29282cb01e6126407580ad02a604046208a05070e0bfc0878e7f03060f7c2b2838b0b061ee4067819502ca2dfc7838afa883f017441d8a07023224ac1658c4101e61264286841e883b1a1c0408539089a107409487fb859603ac5ce8387021e2ed47e3450d974a2df45cf8b991452133479084510a1a1ee220fcb8116ca24345d4441d810214e40aa810f089a1a1c2d38081059614e420e87fb21c6112c20f83871f8e03ac5dac09d13211fee34385e3810214e40aa82cb17b6398408580eb0e86027469a441d883a172c2e28bda883b020429c81550b4e42cc3fd841d0896178c2a7838717691fee04082cb0a7205542d390b30d0e0e1c085899301d62644304809d0ff51a1e16581ad03620e1c14345a793261c9c0d681af0b4e167c04082cb0d0e0ccc304840910991d0e75487430b96112a620c38113792ee625580a9159e2dae5dc80de95b32b645b54c258036006400787029833147c2928b3898033444671834d1a0d10960d684250e852fbe0e58a46977729242fa8b1c95cf0594091839b032929be86680351d621d0c145859913170274127444f95ce262a21bc6cb14dd04be2278d51025e068a09cc52b09fe04e421b4bb58b4e16940c181050ab605ac77981290bc52e9e0878104972314942024b778a5a0ca435d4211865e3d820e2c5e905960b443eb800f03b9023601881c4809b0134108808c96db35846b881f11a912dae65f8cc1040e33225b1c167033d2b9e5738b6304ce09a463b4b6395ce31ac1398c8695cf09d413b826b18cd262e573898b188e09e4643498b84de262a573cd69189e09b46bd4ad995b207f40fc8d1495b333f41008cf495af0ed40b08e5895ab187c1244ad3824e39f2567c5690956161a566c57b0ad240ea390c4ad0e412b161da806e94f712ac8168fd694db1a94191846294d721dc19c4a698d5e1bc22aac0c120c215442aa84910a7f144c0cd453b865e3d5a20dc4a50a761ee429f841a94cf049c0d045c78b8e29d43054a6582da3b022dcc0250b7211b452fc42f0805297613f86c294b30e347ae4a578aea3d52528d0231e120c9a519c6f707c51ca60b2839103211c060c9819109ee1c0229dc795019e1ca220dc587080a14ec20d49cf9802421a449c893067112362af848c9373146c85844e18a3613821f0c52507c126de29c912484570c9411544278946109a381c1870e0526c628e8fee8f0b126c3c2488f86320f1a20dc4f7083514fe29f8586883702c420d847e890302c4252888f0b0e0e2c3dc86f1019e1e5431d8480932b12b46ad488f894a161c44787b893230a2c7588286931709c462549658b961f6a4b1c31b078d1c163828b3492b319240a64955a04e11f2495c56b0ace2ea2481c061120524a60318b1889c7149c271490386420512454c01500360fd40638490911f1e5406780b10326064427f8f828ffb046c0c947eb8a4e05323f2c6b715511f760808e988f1315a42c287b9019e1e223eaccad1335180625990148bfb18042fe47a78ad23f6435b45fd8bfa16d23d2c4d720e11e8e48d80b114851e3e59b80b1016a24da3c5c14d16251936331864c8d3316742d786988f131adc55647818c861bea3bec6c50ad6053436cce750db11d868688af089c3159c2704747857e0de41e4473f8a621112302c60508891cee87c853111091cde1ce839b1551146616685188e5b12b40318e6689031204396472f8eee1f3a396c4a5203d1ca6058901f090313fc24046b782ca1ada390c06301c11c0629f85828db71abc1d486ee8d7f1abc1d490648d6f02bc82e469b89723caa0c7c4a1031e35ba345cc191b0607a46d244e59ea21392210c4210a2d1a1e08881528d07444c375458982da162233fcccd03ca3372336c27719fd19ae3b786491ab518e639683c489db42d47c6853f226913ae2758fcb09d9))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef403d83c1024e1b3c20580c3062621fc779912a810b3ef4895407b876a0f0429c81270d9e102c06183131ed6059c0428ef31dba055403d802101fe0c1c8954085876a0f0429c812710c23ef443a831b010a19ac19b80f1113919ae0a7912a810b06bc29c815b19a602140e5884c863714e418c831b02b6021442643c1824e1b3c060840b00e63dac1c583c1112e220c402886107563ef4256887f10ea0aec33588a2881701cc7b583f3113631ec1d588a71f5e22bc06a8881081621f21e0cfbd1f5e3dac1d581270d9e030c1898ef307823ef47d78f6b0756049c36780c10f4615ac3a9893d160a2b84588843f0a4612b435280e306323b742998b0b1cf62c1a3a9c1270d9e03047b5838b0f262aec4a58b1f0a46053477f87528f470eac5898b4b018225347de838b032f2c8455e8197132a0aec7a1466b863e19ac1e34793824e1b3c0608f6b07161e4c49d893906ea1b14352831f0fc61a148a189588f270c9c3e287710ea62aac554875f863e29621e0c1270d9e03040398f6b07162c6c55b8947161a2bf45758b43168a14a415d83750d4a0c7c1e0876d0f561aec342914321911d4e15d910907891c8e36780150036032a370c71d165e2c6420a852900e62ce45db87b90f761ef43ca8eeb0f562fd43708bb30c762bec4d08ae88e3b15c43468b2f1632114420a803d114a049c36780ad08fa1e543dc8d6f00e64322370c745052e2c9209fc2cb07bd04e67f38101027a04fc35a81388dbb00c40a945d396d6161a2decf330e45150e27b814c89df1d7c2a144e582ca14f226cc3d10dee224c1f344c79b5a0f546e144898e4e36ca207c5d51d460d921fed11f13810c360d981af06190d5e2de8a5e86ab05cc36583b106d50cc60ed90670e390c4e094900e84533e7c2c24217871e29e2062c37506f22a62039c0731dc61bcc5a3409f94120dd44fb4073842e027c0398faf13f901ce1148217013e3b8c37980c500e508a610b809f09de0d5418f89fd09122b92062c575022205fc0b38a1c80e708a410b809f06aa01cc15780c506ea27f45928f6b0d1a15bc1c587931e1903161148217013e13bc0398ee30dee139429b8a1316e212247418b4d018a0b7635283fc8453027c5964217807a0d520cbc31f15e105ae0918f5a813f3b8c379809f022214dc63d857509ca450c2e9840f0dba055204fcee30afe000c277835500e6139437b86f30a6e15d416e84af098e027c741413393f60fec500409f813e2814062c1271dba08a40aa409f8d2e0404087840d0266027c7b58127018a1b3c36f819711221a345e383fb11b9027e04f8a0c8267042c087812b0d5e43ac1988f8102b604cc0388217004227bc1898315068e05ac1ab84d905e5027e17b809e898f0b74771857f000614dc2ba88ab018a282216ecee309de0d5437b86f309ca1b7416e86a5063e0bdc26387532256040459d856d12d90b7677186f305ba059c80d8aec85bb13bc2728ee30de6131c2bf800300e61bdc506908505b91b76093857f0af3000c50244ef9dc61bcc37b84e500e603a425b8b4700de281225bc1270d9d121e0bc8b10887f1a148a1892a80e701cc1aacee303171bdc0c540c582ce3dac093819b01861b8c0628f851de605fa0bcc06f13f101ce77186f306aa01cc2cf81ad036216b4317828910b101ce0bc80731dc61bcc11fc23f15711096422803d120105e61aa80731dc61bdc37985370aea139488b84b7084a05e441d807f087e44c450280eb015a01bc5cc8b7d173e2e345b08ae708a210547fb83ba887f2a9c01e89ea843701bc55d417984360adc0bc442582ce3dac7a586df0f490d560398ee30de6139429b82b3057e0d54435886d1e9624d21aac07305663b8c379821b95b600f44f8417994e600f44ec416b8ac61b7436f8e691ecd05263b08aee80e701cc77186f70de614dc2ba814921f204448a18579208205fc08285a9043616c40b5816d1cfe0e2423a8b7a82d3229450440d59ad6229a04fc9f509de28245038bc51401026e61780d517c501ce77186f30a6e01cc37b8f87022210fa039c575013e04040bf8537013e04042728179095e01ec039843b222e3b8c37983550dee156c0b5816702d2026c2128c8511ca44ac19b8487106a20dc486448795b21e8a21fc6970ff6340a04fc09f02f305242ba85370fea36ca0a4cee30d2e340c37987fa813f139477186f70a6e10ec21f8c7b0d2e027c681855b125632dc0a4814f02f21b8204fc53709ca10fc63d80730876027c771857502fe1a5c0858149029e121c68146e1876e1b8c28b44879762145c35686e30d5e1b8488f81df19ea33e414e8cf305f2121a04fc4e51dc61bcc29b85750092039c533843b095e026c0bf8149159a032404f8bb10db92b360a781491f5e406c72d8ecd0dc63e6c28b8bc1177e2f0c17d8aec94cf01247d08cb68137026c0b380c8936326c465f4a2184ca353a4d8ccdf04ba30ba4acce0d129524ae6db8b10921b04a47e748a58d1a28023fdc753168d121e3b08ac0832f065c24347af9d962b5427386e88e871d0c8638fdf1b591d0e6b18d7b04b235521b3c0610a420d9c843472f87aa3862389c2230e9d195601081750ca91a8e1d486af1da239a4375468787f626c231fc63f2085186639785fa85070a0c1ff45e3865e3cf22d3c9590ff1164e37c85928aab148c25387591cea) (q (ReplayFast.packedGroup 6 0xa841518c2101ca2f4401581f7007d01ae0818c3500d630841548c3f0bd2196c85181dc80d717bc1fc903d01ca03a41858bd1089230e40358c3082070a7c15382a5185630fc78b8c2080d7082c52d40698046099407a8069005630a4035826504422f42035c26504b230ba034c0f5004609641328069185e30a42ee806a80d3008c1328259185e01a4011826500d603de07a802301bf0994614406b841a30aa034c1e300d600b4011826504b203d4034406b83c6008c132861104b206a407a823d05420a8c01f806997a230bc1108c28807f17041f6803f034e1f343e787d30e7a165437e87770e12074426882ab06ae06dc0358069023a0b8c35384650a42040c06f87110e2a1e5407b847f0a8219cc28141a78b8217e209dc6230bf500b62ee842f0b821d040d3402584a206fa011c13b19c616dc674802501ea32f43118251004600b410f840a805b33bc2e08423037e07040028035006230b42cb85cb196a2f842368ceb005a1dd43a68cef148207dc66781df05ee0c2483e8ce0827716dc01280f5197a094418c8223037e070401a80310b9632d45f090fb19d6082c09d897c844703d465e8623004603d465e83ff19ca09bc66f822319d633bc36886b516950ffe0f185b719d2170407a8cbd0c4609441ff80230e260a0c1068cef19d62f8435a8619185900b601687388b6f03d465e81c784a225c2012c0f5197a0944012897119d1009607a8cbd038e0ffc2dc821f044633ac5f0842f07f216dc0128c2c8b730ffc07a8cbd04a216e43898cea8b73071c5f080f5197a094474a8ce9085e30b42368b148b6f32d45f08ce302a604ec4ce43ff8c46102a0e3c623038e102a1e0c031037d071e07a8cbd04a20ffa07ac25f04ee30b201cc0f52125008e1288eab218643040f18023007200c434883c10b6e1c4c106821f0b7233b465c8d310dc234f44998cd90352025c1f685dd007e01ac383873d0dfa074407a82f7038e342a2dcc265196a33a46758ce3199e10bc2dc813b007e1de4385806a8d23078c1288c27077630f461b8bd10e26083410f85c1187630ac618842f0bba00fc09d806b0e1619ae3d885f88bf719ac6198c2d04c630f22dbcbed04ca2f82201c403197a09cc672440384c20974661402584a2430c3ed85b70ba209443898025006a1a440df81e3041a18641328d3d1a621b8466c85dd007e17ec3e787d30eee1c2420180a900d118666768ceb19d2333c2dc842f0bba1862370cd3d085e34c2348c2510d2200d43ed85cb0ba206fc10f86788d2300d4128826519de1f6c2e581bf19d6087c35a8ce28cf3350c8198d3c8cd719ac67682611a4119ae13c826519c915f66a28d410d6a346a21fc5a90c6d10ce2198c2d04a630a2219c26904ae32f2205c3c107750f1607a86790d210f061e0827104ca337a1e0cced04ae33fa1ddcc2f187a0964616435f8a3e1a3452c8e8b17650cde35282bb08e508ae08e822a86373de41df4315820a305c1ec86ea832f3fc40bf415599f20f6c68e40ff865e1abc18a40f1882a11441dd408585a201fc075407b824e01cc03d80851e4a2c32042c07b00e602140888101168a3ef457580f10fc20552078cb391cf20b9c5a1407b810a04447b5838b01e201ec4b38faf063603fc5828aaf11062c640cb8af520523c8449f87c505761dc41e28375164103fe18d807b010a044408080ff156a2184814892f094a2f24189cc73157503fe18d8faf12ce021408881010626004c00c887f112203fc43d83750d8a3b9c451431b9f7a259c04281110202005400d88951102229c43c80ff0a361a9418f90948627259c03d80850222049c36780ad1ed60e2c81483131616251415d84a5060e1e6c3e28f2686270214814807b06260c6c24e8940863702140808f210f7639e44dc9029062604444ac431392ce049c7b5838b0d9e02b403d84a51e421f14189808502021eec73c843f13710c4e15d83078e2e1dc41e380e10632016c73e407b80f60214446888b2052250c18384ab16450c1e03d888d024e1b3c042888b156640a44a18f6b07562c2415d8111165e03c458b80ad07163c843e287710e2e10cc02d888f1cf903c603d80f1010a044459781011fa22c8a078c1271e4a021408880c31ade1f143b881270d9e02b43dc87951bc203c45a58887114e3ebc0428f6b071640a455d8b111602252c1ba817b85760f12078c0850222030c6b787c50ee212842118f6b07160eac7d78fbd02f62c4c45588af205203c20bdc085022204047838b0b156a05ec2758afa810b049c7928084832f127458a40c38ace030a042c1270d9e02b4042807b161201cc5868fbd22562c140cb87950f7212846af8b12832f37845834085824e3dac18380850636059c66d8b18810b065c1838313024e021458f43139ed6159c1898337162a2c847de849d0d1a15f41af8ae2866f049c18dc3b322550c4e03d8127010a2c5a183c19700f6049c36780ad02ce108c291817f0aca15dc18383370b061ee43dd87951dd60f041898de106350c4e7d7831287832cd46f08b2a866f12842538b22863739ec38e8b3686272bdc22a8b2c860f15dc2118b3d165e2c9459f84a10dc1065e039812702ce2d0c7de912b15d62c6c352831f02fe14a42b28577164e2d148628b3882ab2d0c60c90c9176503fe45588af1de503c60cb894c818715ac59f407b92ce) (ReplayFast.packedGroup 6 0x48e35281230af62254444823d11090c1e155889a86070cbc35142c1802a058c0c4801b01a6032444680b107e631ec34c80d51919058e41b82c1024e006c00a816306060b5c06583ab16c50c0e1d38f2507561bd428583e721f2224a16cc49d11d10b0609382c120122112160c837024e006c00a83a702c60b041d590f916c60b6402e830307be0b44065430386e2035443c889b103a22bc352832511410b660938f250a2a0eac16c846f0ddd0b662ce85a50c12049c1dc83ab1e4a0d0400f85af074e0bd41da83f3001a005416c808721be13245c283031c6639146ff83431c960e1c7124303822a06aa16cc12707720b0487c83ab0682007c2d783a705ea16ac00d824f0b3a169430485af0d26049c7308e4b068a0f6433c42c1824e0a7e2858f24824f049c44f419b863e0f1a0b5cbb71e4223a20b1c07b106d049e0b18fbd024d058e44090ed007a058c44090ed111a0b64093816b0a4a200425284050f763bac41f8569033505ae1f9877321963ef40378819107e14943b2850302d5066e42584530b9621020b5c7c50ee21ee406783291e260f1c41882b71065058e16c8163024e0b6426b83f50a722392093d0ed05b222040938163200e398c3b988b90fce214c40882c10a8205ac42141639136445c0cd4127a1da0b64440888d024e21e4211830702c6078c14f84a50ffe107c40b429f871a0c7c35285250af60fac20287b90f7a1f143ab87ab1e661dc45d986bd0ebe0f0c2dd882f023a134c20e8303060a0c0401385dd06960d241e2829f099a159c22b876682c70c1c18f83f3001a0fd400a833d010e058c2988447089619a468d4307863e1a9429283f3001a007c1fa801b002a12fc183876d0ede1eac32486bd1cba1d942f7873f11cd0c1e25f8525060e1d944444307863e1d7c35283f30f7a1eac79986bd0bde112402d84d3105d049e87682d9110222341f98c7b1cc61dcc093816382c61dbc3248e5d172212944a24163863e0e341e3875f102e0b0442b412787e631ec006801f0036005445b88511012159c25282c10b0e1f143b8812702c60e4441c419b87e600341fa80150a6a16e425d85f8824f059c0938f6b03360e2c0568306896f0e342684475908610f600188ea85b30b6444f43b98b56167431742d99102223400d801505b222145e583b9019201cc37985af0b3a16f4349843d0ffe20bc415882710321a340588cb2887b16bc2ce85bd0d2610f4006801500e6022437984750526200442080630d1a307a1dcc6f3003600541dc4475801a0054039808907e6205c47c855b17d60fec478443d882a23bc40a8847093616da1dccef10a1611d216cc8851136222444685230eca1ee43ca8de1015a033c2b48451094222042a282d9077222ec1c6843d2042211a21ec4b71056107c48343b98772401442343b982ca044c43742d98a461d943dc87951bc202b43de8f330f561eec77585690af60ee436784b70a1604c487c82d90d8a0dd436b868d10f2107c41342d98a4620bc45e82d9099a23e21dcc5230eca1ee43ca83b90c76378405687c50ee201bc21e884a8a8b226c444888d1102148c3b287b90f2a0ee431d8de10f8a1dc422884a1082a18142a28807015a1fa421ec75f10f210f441b4605902a02cc43745f9810e111a2e5c53121f1170634688ca887b0ecc21e45bd8a5e43e22dcc3f307ea14d425d86048b6f059408d90fc8b2b146c73d455b905e018c4714545902e02cc4384541824e1c8a28fc11b17e1140e1c7883289a3059483144bd8d9615d40b687a4852f121434687e11dd60a5a23fc1730f490236113808c88eb032c36741b5836a12f2232c49921e6235a231cc4918b6097c638420b8236082a213c62d0c551046112861a881315d420440d781ae2f42206c5750b210ffe1c3898e81eb03d40bf43ed882a0fec22884351f2211f211ec415099a0fec3d485030f061e6411e43bb8b4a07846024337823a0cda1abc31d063e262219bc0630a560c742de814486370ca4547430983ce374a171caa700062a9216dc3fb1bd90b6608e86a50e323b0c26942ab8a6e1be477842a78aea1e7a151c915124e000c496428380e60a8c55082a3130e0a0c5418329153e1bcc0288a9d0a422a6c2bf857500062f2c2c789e5124a142c7de8e5b15462a5453c838b0d1a0cda152c51f0d1a1cc2151d00715190a7e34786890ce90a0e54285350dee3bc211ec43501e3016c0784223884e1dfc2a29054844314ac79d421f8162128c20a811b20221042106c4752181082e29580632005077e6cd8ca5054236ea0e8c51d07f6126c20a86b8838f335c1008cba836f2f947cd8cd2835315a453d41a78636104209dcd9b03fa3642084c0f301d6122c0684103816627a207bc55b030503d601b840c81d3047448140e588c61e447eb40e18962410a06fc1650c1d01ae29380610572129405980e10e221c543ca87bf021101a66fe8a80807f040420e402d80a20172015c6130c9e3f6a011c0f500460994614802b004609940e38c368057008c13280f5185200ac01182651876008c132862304a21c4c1dd402b81ea008c06f802b085e04ec011826504b230bc1418bd08057008c1328259185e01a409d802301ee0994128802b037e0a0c0e0800517a2165c0ee8c2b03ee00b2015c23d04ca184412c81a904a2040c61a83cd05b20b6c0358c2b0bba))) (q (q (ReplayFast.packedGroup 6 0xd2e1d286090bc21ab482342198b960f7410c8d1103ce33520fac3a500ee0e0468e802b03ea0f7467c81fd0b7e06961da8341034907d668883df0402172a03bc3a51a5e1bd431a402b874a1b2c12881f51a5200ac0d685d100ee0d2c30b86f50d06006c125407780560e940fa8d2904a2339c61a825704c205544e080770bbd00ae1d28cc50056339c129825b02aa07aa015c3a5198a07d46948251186a09a41398cf902aa34742ef8ecb07ae0d7401586330f663444684857d19aa0bec57741f5874a07d467c837b1a3a09e461a437b874a0f6c69741f584e230d20f5c3a51a5d03fe1d480fe83230e740c841c783d6071c66941eb83d634540f38cc883d707ac0fa8cc0834b0dec0d245598ab229a22f7c6c70cf61bc21b2c3651d760daa2eec91d095629822e5c2cd058a29220c8c0af02ca06447848b908b731a9436440bd817a16560b38fb68b2311bc6b48db104ba31aa26bc2bb07263df21abc4d706ae2a5a132c46304ca09dc6a9458f84920a741254563a20a24845ab4411876210422adc09d0195155e37886590dd515162558ad0850b174414287da8a83218c39b89f48a77255c5a34535873a2aea287c3f5005a0cf42298643092d03ee07d86da8a073e647598a6c860738f470583d91c39074e0b281d281f70cbc07f83031da20f9c07d8f4702a513d6095853a89df0e3c1c98ade89db0e3c4c643c5872e0e3c4fb4027804e0f1226cc2810f69135e194835713091336547868d15111326337848e8977197c5c444a185f621d2246c25518ed11fe23f848d18b2098c633448d84f209946d6447f98d636c41308ddc88df11bc134827104ae3562237c46f189e094c630446f84b209ac62244658cde132a22cc4ad1705115e26a869c88a7005400d80c6889b3f4458f444b8f563ccc7ce444987f624fa222c7f3168510f659f83fb16410d8e4cf8973000626a21b0c36306c110ce21989b0882305cc82c43eb919e21b415d8812877b14ac39641418a5a050207fc12b01fd0d9e35787ae869f15a42ca434b84fe39421a4c4590c7d0136018804c847b0fdc11e43458aae1232090c0310821028e0518120868743bc016433da1e200b2186c2bb056a2a0a184ce8f0b423aba0ebc30d03ad050e295814285e7187450a42d98a4e2f32160c52709d90a760bb8bdc847b22a401642058a4e3e320fccc852232337a0f6c1650d6e0e7427741d182ca15ac1ba8638833f08ec1588cde833b09ac1388c2882e305c40ce8e6b040e08145fe419d82e22fec6c882091b3505c60b8819d03de07c4607419d82e2301c0fb8dd282e307b40fa81f3181504ee09d817116da07b40fa8d668277067409d81f9040236520cecd491a8e081c6a5417183ca07ac184416b982607a46bb41638ac6143c0ce4159a232067c0b88246824f166c7dd40dd9cca145478f40d187064202064c15911fd00b6068802d02c60e0c006801f00bb2994082402d81ba058c453888d037600b417f805d089a35ac06488ff11e623ac42988db0ae217d40e840c982c606ec45380dd005a0bfc02e844d07c235ac18c846502d61ef43d584f50a9a0cf2016c163037603741c1802d0312229c446801b002a03240938817102225141a182d8824f16bc2ce81bb0d2635ac11e40dd897a058a068c02d114e034406e80031191034606888cf01bb00b401e88a681a3229c0b1802d0312223400d85a5002a01bc06483430582323c64486570cde26840f0829d007a219a023c5351de100b6016887d097a226c41b80d112ce00b402380dd024e231206ec88d01ba00b402388bf0942105440f88a70a4a15ec46184cd1e421ee417986a5023a1ea2023c3a31e723fec37a85ab0b4a011a06ec8a701ba172c6b54343894a127440740dd8b96037217ac1cb1b4d03760b188a7111a0e0c06e882f104e209424e82d98e3e3c1a06ec3a7114e223417a88b711f21a94192856b05b2037217ac163114e0e0c292871f1fa90bce1d388b081a320dc016887d0d9611fc2bb85af114e167434986cb08fe159429285851f7a1ef43d583b10afe22341f983f51ed60bcc24e8e650a1614547fd8f1f0df618ec32b86510c42111406888d911663a6c47142f391e222d4412906d11d107760118cfe83570e4c788416390fa00b601690ec82b31a34479412787e616bc2ce86f51eda3ca487f4123865e0562068c3f3104a208c417882709361a341fd8e3e805b049c09181ab01a21be42ba858f0a1216441a0802d02c6196c1e689cb0dd1058e1a0802d075216ac00d824f02c5065608d836682c716bc2ce85bd0d2600342d5889301aa0ffc31b8e9d0f2e216a016c6f90aea163c284850b0b2216bc00f85a5002a1bbc32d84d907ce00b417981dd062d0346068843d02c503460b185250356065409386f5177a0d0400f85af05ea34340b28189111a16ac00d85a5002a093c06881e119e2323c66e834f05420ef443441958356049c37a83410b5616bc00f801b0752093c17981948357048c0b18165035623ec41489050a7a0e74436433d91be17d442a41ab824e058c2bf80030dee06aa183c8f50d1a24120d5c5bd0b5e16743498575211629542be8d41005a06aa091c123113d0b060588806847b02c4646412382c6049c446801f0582048c37a830282470c1c1f98c7b01aa201c29283f318f61dcc16b8123116e22d445985671cf5) (ReplayFast.packedGroup 6 0x140482b467f96de26aa0c5c67f03151ac64b98003133d1ab60018a088d4f14dc82246a38faa3962339c67316211a765828b09043e266a34cc92b15851a567f690e08d231a947dc449b8d1a2c921c4c13115d9050e1da8073222e15d45a389a700de28140de8b3302ce406c57686a5023a3a141948b1d113e22741da8b2902c6126c1c48aff052e05fc59d81011c3602e42f08a491776019c0a1468f95ee0a4c4fe46898d2e2f9468c8e9112b21a34494468392e600f44d4467f8de601cc4d38b47065214b41b8803d140a059c80d868315da2bfc1c686a501d21604080867e8d0715d40b14345868a274a171c2e313d519fe3428b570ff519ee1288388868b25dc00189c682c7059c36583b101ba058c1a28b628bf304047bd4407880e17e233cc64b04c519d62b88b248ce727e40018b068b1b15d472d850b0b19186630c89088cdb0cbc04345a18b2e168431b42f38a4a06a2176c6e705e503f607e82ec89230fd41fb84908cd7003c83b4639805e18e2334c27718f1197e128824a837f07040df8599213d18fe177863e8c8f15ac3e4463f868e136a28bc1d903b6003c86c43619cde2b5437642f386c20bca220cfcd0d9d10ee21d84410a2d17a611885e9126118e67e180868c67053c62f462d8c5a116625584588c5b451c4b0462b829e0412310c609140d187e4d2831d15d5186e30f898a8c332444001890e84bb097463c426984d2330a2b0cd210ac2330a309c3c1037e00d40a945bf9d5616fc0df45b58d9a16d2308c3dd1a4517e625885f90bb5183e05985d488e71a9418f84728b6f16dc4a645cd8ee2141a2dbcaf1135600e455e405f80be1aea2dad09906d516061e18e8b16ed07461c881d08a9f05a450340f78a9e03da23fc3a908fd0dbe365836e869312c41a4449f8c8218f4321802d0b6904e62948138854b15bc152443f826e1602105c49f0b6d03662e6843e81af128c105409b97b2026c06c80d68c130ca44b94605876a0ce40b08d0e8bf314443558ff28bdf0c7c4fa45eb82e61b2c1d6910d1341108635884208bab11442ea446387ea0fdc23145e1858e03aa2eac49b1fb9174626180ee82df01540b745c3871e0b7a2c3c49d214a409c2c34491892200b22dfc9710fdd16ee29580e887db147424d83ec8b230fec674437b894a0dea2bec397056614321aec539170d0d661ac835d0621158e15981dc8ac309dc619454987263c02099c13313f9016628b85eb00b1044e228849d022514fe3218e70856f0e4c15b89628a1f1abc36583af0aad13de35783b321d113a61d88e6e89af3fec1d885151ed10dbe1d8817306dd07de6688cfd03ee2f8a250c3f70a1d1256776814c891f128464d433789ee1522182cbef15d507367648561203503a618e8725083900e615d852d06520e4c08e86a5066e0f1c26b84730ed21db43ab87ab1e660c14364841d01d207342dd80390cd61d52246c72b0f19056e0e58da0825304a40ad40fb875203ea23fc32f1da111f61c7817a88df3b5c5d94463892e00b2207c08f18250df6352832522810dee059847c85430a841bd8d7904f231321bdc27504ee31d2150cc7d1b0a09cc71442918b3e27342b14171827605c40188eb083bf129c6ad41cf83be0a4464c8d8d039e36aa148c291193a0a846c8429185220a5464a42298a4e08a2132c2651b7a118c12e8d728697190c06084b9092612542af853e84ff0ccc815426fa07a3e6c07541fd87ee07f2131c3f507ee123c01642558e8609fc131825504de3562131cd6904c6353a13fc743218e09d46fd426b80520fa212fc25f04d631941378c7084d709e41368dd484bf373c63782711c05095e2478fed20be12420fec3f503fa00b2104c20903e207bc5eb420997a6082462b425397aa314c0fb8c68848311fc120825304ae1232129c2411b8209b4630424184de09c412c8c5c843319fc68241fd8972124204bc1fd012d06960118d16812f025c6b040db81b606920cec219033a332c1348c3c843332fc3368c2e840311bc10042138492091c2cc8762841b0834274420784a609a463141fb83f635b2100c591040209dc5104201988e097c62c41a5834a35920fed0f71aa609646b941fb9b6a097463641f59be609dc63641eb894a290a0d2cde304be36ba0aacc511ada095c6ae40db81b635fc1298dc481b709646ab40d184261d3a04bd0f51b5501de157877b04d609a463f402b874a00ac03b8d1d070234bc37a8a8c80ef0e9404b81e300ee34a4015837102aa0e9406d8cc51132034206dc3a501b60e0c68e41559a5a1b440148a910243172c1ef40db874a01dc69485c3012e078c01581a4812f0e9404b8cc5024233e406d81eb0dea292206dc1e503fa07ec06d4121874a025c662802b03d60f7468881210b9628ba090c20103ce07fc06dcd2719aa3d245f44097874a01dc694802b076a0d0406d82af03d60f6c0aa812104f6339c2078c35012e34b412086d106f9048606d81eb074a0abc0aa80771a5200ac54886d10241036e01583a519f2036c68883df070228bc3a782071a4d036e1d280db07b234ba090ceab1a59036e1d283e50dea347467c80771a5207d469681210baa1a5453a85a917d20d2c2f786471a4e2da461a820901b6246a0fac6d1169101de1d28077070207d4662827f0fa107d603b81eb0dea0e941c081f51a4e171410c83df0052)) (q (ReplayFast.packedGroup 6 0x2dca0ddc1bb14160e7455f41bb87360e620bbc97d065e28e20adca4f065e25fa0a5c93712a629b44b740ab839602aa084c2b900f301e46cc40ab9b261edc833903d1b5e37941548c9e80f31edc833903d1b6a37dc1548ca0808b01e407580f30966436a002c2a7000900ae0bb80170485001601580ab000a280c7e08045168502ae00280290156052c19d40ab8dea2eac511804580062e52017c1db03b2168c0554005800a00ae1d38f0f10ed00160028a09005e0c640ad4005821200bc015832f074200a41c083190d96441c7e08ecb13420fb417483dd000a2764514856b0a4e245c030814d04521ef408087ab1e662ebc0a2854f00890426017802b07420c6435784e302020c52017c02b065e0ed47e081ba800b2e745328005005e04220ddc41913a5056e5ce91310202159489a8204805700ac09b8876805700ac0ad89b307020e941fe84df07c9056e01580290702441c0ad82cb173a1534727859b088609120adc3a50d9600a4198815b123227cc4bd89dd145a072c0dd81691f2a1a5c1ee8da682b700a40ad8a77146e247c1798a6282b70e943658331067606ec55e839f03960c7c34b8f9512b20e7c0ad402b805600a419d83fd87ba052a0a8c3810209052e1c0910707fa042c082402b805200ac19d8b9d070211dc5d3803b0296053c0a8810b01e603ac883854d223e130c7c280ba883304544e3402b80520e0418c833b037610642b583a500560f9429286f50bba160c3de87ab15da1a942428a4488330e041d286cb06620f9437a8aed083210f47ca8aba887b1a9421e8c730a8a038a21ec69703960ae4072854f1b2d10664a2896b0d4a1c7c84b43ed8036003c003801707d900ae4ed8a350056294a20ac06106f900ae1cf802a80b304ac357805901fd0fe65dd8b4687db13e432a437d8a4e046c7df86a0848b0a1c14782450c5d0d96424884b095a129450d85e5143d0d7e56f8fd715550ce635b8ac085f7129c6af42659a36343417d8cdc83f729bc07541c996021c6c57a407d8a121aa403e417384ca07240fd412d89f205cc0968fcd0487090c1b241cd839a2caa18fc3dd1b450b8e3088cf684cb04741be425381ba1a541aa40b18ad602c2111c56d0d0d08260548d2083f70c9434841f595ae1a8a089c569022507362b4858683170824129417183c605c20b1c5310455009e20c84d31cba009a0aac25102aa1ed403b81f50ef505560fd820702a905762b58494826715ac2d385f6820f018c09c4103871a0c7c1e140f5864e3bfc3a340e78d0a1f7206bc36119cd02c636c8326815315fc0588387201202a417180b1070e02a431a83d10d2e035c073915507a21fea073c0a9175a02c42bf90090d5a035e0548b28819b14140ae8ad517bd02a605883d10d2e062c80483870afe2f2c65580cd01522a4453c84cd054632cc0578102815302c45e590090afe02a40998940815302c40c5840d09320f440238ee301ce02a406b89ab0c4e26a44ce81071345035e0738cab016240240c583d10706011c07a81630a5e035c362816503da147c55941638afe000c5a540f5815203d2073ccab179602c4804818b008e3b8c073416186721a8c132414386722b5c1324133922e000c4a540d796022be406b8af481eb281c50089ff13f604cc296856d00c61e12073c441165502c60c584a3016213045a380e70316128c05884c101ea01bc50c40f581ce062c2518697007a153c6a240e7894602c40c584c1168e128c058818b081a3bc428586cf01ce3b8c0e68339222e15d40b380f50d2e10540c584c1222e128c77181610286384421e8b2c816302c45a3816301620d7c34b818b1dc63b2c20a818b1dc6088a1afc18b0afe3b8c2bc83f882c715d40c58ee3039a011c0cb833902c639647488c1282c715d40b181670316011c07a8ee3032e07341f6835f08691056495857a8163062c2ba8efd19563b8c2bf80b1067210542468ad70906252c4d48b1f166a087c503448389061102246c93d13f21a8c34e448395ae1a5c001854f1c31110658a89fd1282267c06b8b22882b062c77180b1067215d477e816702c619ac07a83ed086a2b5c1af8b4b0d1226a21afc33906be105221ac3390d461a621afc161086a26ac4cb899906be268a21ac43507f6194c4a244358d2e3034707806312b1105619c8b05225e2c84344848287db2c544a08653133d02c62ba8efd19563b8c2bf8ecb039a0fe420a80b1086a0fb44a28a011346035c597443588822d2a1f6c6b100060fb2058c0b112790fb64fc8a09122e0fb44fb441593f62bd45828b1f16420a4c4ce43f996562c1c596868f133d0d86273836087db018c14b40b1933627e458280b11611082e295848d086902c603184150162082c1f68b66827b44145ab83f9020204f421a46b99696282459080d7166d1ace3fd8d44890727144e189ad136a120c4df457b91261a8c70c430f8d1a15bc242830f0bed128e0c5805084473b2c34b87fb06722b5c70c413d9efe04f2110c11b0441035e20a84a30af614b408d80b1043e035c7f586b30445069e18e811d071a069a33ac06f162114be2b78674809714bc3fa804b01111ad601e8b46866f0cdc3f8466b8aea401c0cb44419602252c5038b2b07e22cd2025c04b009e3a020cbc167088200540cb444182ce065c33580050026012422042978a5a0ca422a82970ff2) (ReplayFast.packedGroup 6 0x1e74067856f05961a84783849901de02b44dd8ae7132d020e04185ec829729bc0fd80ef0876317a090c121173a0ed40888115822a2c92090c3b505e600bc5ce803b022e04041da82e71cf21eec084802f173a04441f0810b000a0bfc5d382cb08ee048403f808501e602ec261412194de03bc24c86810b9d045e01782cb000a26f2072c11b0a96439414d818c80e301c4316894680e31164072403788be1ff2017c005006e00bc1d4814e80b314dc0388ef2806f00dc01783a700b2281a072cb8b09522e5202cc059006e2d0a02cc0371696016401b8137070e00bc07283a90ad600141ef8121058a252c030853b06f9016601b802f000a01647b089a880b30e1c01783a9000a0f7c16280371352041402c8b2b167a0404226408f9d32041c4fd4037805e0e1c1da803701ca0bca01bc02f070e0ed401b80e5022a2e5201bc037005e0e1c00283b507522d541ef8121022a132c5c1862d058a17d43064037805e0e1c00283a7076a0ea45aa83df0242023c08a82c5172a287402c856b08320cac20a402f805e00dc00283ff15d900de0179009005e045c0b186f7026e0e1c0028047029600da0b1c02f000a0ffc2bf80730689045e017857f02c6186400283ff070e0f4437b8047022e25720b1c073005d048600281208297078c1908061081d045e00280370bae0c84033840e806f00142e583e8806b367c5ff81ff1a9900be01a814b006e2d0c01b8b4b005e00dc0b189a90a4e05343dc80cf02d2254408b8a0e82d300bc01b816313522c040e98a0682c706445a34037806a00dc0a5c577070e42f201bc0371406173c01bc037070e2bb4094c005059a105a01bc035006e04a40a585250aee246438d8a2b14360b342988365045630220a5c577122e149438d814d0f7a058c4fd4129806a0c940028d1b0dea2d2419285250aee074c0a684e30f7a04041158baf129214c40e44037805e25cc01789ab0a4a05347848036822f0ce45a84037905a0ed40c88418806b00bc1c3800502960b142e5803507c60e941d5803702520a9c1228b5e806f0e1c002803507c60eac1d28168806b052c162802f070e04147e181d90c7242ec2e582cd000a0f540ba81bb16c63c9485c90bd0196142c2898515022e154c3788035006e191426d848b088e1fb41fc8bf90d1635c43168128837705d40a583d50b96001412181bb02523442121c17502d3052c2e582c5059a00bc5a3824302d22bfc15489a682eb052c1ea82c5005e0e1c0828fc303b2172c1668005220e05d43e8424386560c8c4cb415189f62d1a017c14b0b9600bc1c3800502a2259c1218b43054f04a40dd86970fe61cbc705424392ce00141c3815102960b3401783b509f62bfc5038aef167a150426841698a4a25345968aff14121e9c55e414b870e00140a54151a28600cc77c89cd115a05a20a5c14b0bb20fa20a5c3e90dea0cc2017c02f058a052a017c14b0b960b34002816d070e441c36583a5005e0dac0a8817584f6393c09381c6825326045a1402b80561b340ba802106d20bac2da407180e204a2102c3f507ee00b4229891283230e040c84195832a13da0ddc1bb142e06ec563839f169d076e0f38bf6832b268478b83ac8323001428c414f815228ca0a5c0051881016607f84cf0a723d042ac80588213045450e408f822a258202bca030b9e2d0a002c029040a00140ca8029070e0b34214833b173a0e1c0474005832a04240148057032a001419d82ab13ae291c48d8a3b1482292c51884ab032104261c380e5859a10a202bc195059a0e1c2148057032a078c19d82cd070e2e740f1808f800a053a02bc195059a0e1c37a842900ae078c002810901ca25bc5b2808f15b904260f1891913e6023c50840e5800a06541668057070e10a437a80e50212341415c8abc8213052c4a9875b0eae1cd43ef8ae708e202b43c7853f12bd03960f18b5312b62b2c047c1cb0211015e0478195059a0e1c214805703c60cec1558b430556173c50140578852078c19d805712961bd468282b91575015e02b89170dea2d6c0724169822241fc12140e58d2e05a46fc82b913d9015e02b83270f72033c81187e480af1bd4250805716b61a5c4a289590b92390c224894080af14e402b91431df2044483f89cd0485015e0f1869712b22f3c02b893905ea24ba047c0e5032a0b341c3800503c604dc19d82a703b6164c37c808f00a20f9434b8b0122b20c2c6fc8c1f03de369a153c527029a1ef47998b01127645344fb40e5800a0394197899881cb001456f8319160224ec4fb86a501ca2aaa0cac19500f60e9c5354205874e01ec19d419585d208141968a4b054e0ba4102832d065e00140ca83870aea0d1c1658b9d07a2445c18f4195865e26a41e883191602281c4a58b3d0a6a0652153c2e9175a0ba418c8b9d02020a9c5a184e3140d0cc61da84fa863f3f0c31980eb219e03ca174c2e907a21a5c17487fb12f10ba617483b505e50c565138003172d0bce08a8b9a85d30a9c18c838705d2280c18c83870b9e0ba6502871f09c50a9e1538204855328142b586a106fa1eec1548061148a1f2c52042a9928a1f2c4a042a7865e269a102c029040a0cea122c96913a22e8c5388b79144a0e6c0ca4205870e2d6c1024243936e39fa102c00515da2bfc502839b0d2e1acc34b83d30ff634b20a7c14f03f5076e50b8b790006)))) (q (q (ReplayFast.packedGroup 6 0x244c7f1865b05b6238a06ac14f0192038447c8191032e063440b8e5d0f7639e447884ab0576061c05685d301aa03240ab84e108da062a0c6c19d03f903860cb819101920384592868d0a4a00b40a681250f7622d47758455057a2302070c197032200b41fb818d01c2035406481870a4a098c24c85830f7a1eac3dd8eeb0e8a2ecc0dd834f1186268445b41bb917e2684459418d831a065e45785ab032e053c37d859d0c5e03240c88525030e16bc349802d07e600f447a818111da21147218e4d08ce160c72487bb09163bac26b84551189065e0cb8904833b00b4006801f00360054060806f224d065e231802d032e03042124197829e03240c381910df616742d5862f0b5e1a4c1f588f508c6114c29282630932160c3dd8eeb07e61a3422a8e431c9a065c27488c0832f118c0568263093211b42e988128323240406488f711de00b41fb818d01c2238406a834e831b190c01641878ace15ac47c40c9829e23cc0c3881111fa032446685af0b3a1a4c01683f307ee23ac47d88650576055c0c5818d0f860d0c46d846507f637aa0c6c02d07e6390c23383fb1c9212c446d41578b5e1674349818d02ae37e20c6c6630685062e2d7859d0d2639346f8866f0685061e0168175018207f447d4181860e24020a7c0050076006c2d5859d0c62053c01d80050b561674318801b115e217c0a1806907b6092c2fd41438b5e167434980d51c9900ee00280690b5e1674349800d0b56007c2d9801b002a127c37a86370bbe09340a182d30386035401d417d82ce04fa0bac47511f900de057803682c70dd423e41578cce193c131414f8496050e0028069001a167474e8200827f02a4805412984820a2c034411791fe12ac47840c5851a06d4034ca8f022e031453f812900f6277c1b8806902ae2a0c1c18a9114a22a02062ca91022e04a403d837100d203145478a830a4a0e0c1088a81099a04ca094c12900d2260c5408a8f0a4e053c5418a91029a1ee4067813f14fe0e9c0a189de827f2a4403481d3027d053e03481171306149c547812915020dc4116831b02ea29fc1c681030d4a3c04074876d0ede160454481010f563ccc32486851d321c64269840508622a12094c14f00d2045c548838315060dc44c18527063605343e2877102520f220a7c14f1306045c54880690a4e05343e2877107062a0c08b837102ea2a3c53f850714f1053e08b838300d201bc548856b15060dc44c186a10f8a1dc418d8a7d0785045e548814f1512045c42c813c829f053c034871f0f8d053e26e84cc827b061c24441258a4a11bc19340fb8dea03ea08bc983024a045c0b68341027a0ebc4d0814f0fa23fb430e8e9302fa13540b1417d95221a5c2668c8d20d2277a0b1c5770b1d0496547812502c601bc0ba813c82c704945418117027a200c749803d1229049608b816d027a04dc1d089a10d961f4482f87d708ae42ec0824117824a045c5404125827a058c0928a8282c72a040b1813d00d22a4427281759f7a277a0b4c7c10299058e10b8a8082c31dc40d5414f836606c442e86cb06d9052e38f841c8287131453c4117952201a408b84e4827f277c03485271e4a142c548814d20da1ef45448577045504f65488a8f00d2149c0a687bd1e660414080814114fd04a6491830d14f100ce088827f228614cc2bb8727091200cc216818707b20f2c2e38202824b0e9c4ef4069951604945418069018b2a3c01e89de80d301cc2ba8a91015204540b38fbd050606041ab810100d22a6454b80c5071a16ec4c44069952201a417390d50f422a4c3fb8454824b2a2c54883d10dee1a5c2668d44822f0e7453c40699512045c03481bd005a0a0c21180a905220486742870280d301a44914117951201a42bf82a307a201bc4ef406981522d6c14183d113062a0c19480630a52108c08b80d3152201a44f58cab13ce27a42b8813d0d0a3fa44f08ac914f2278c18685c280d315cc0548197022a01a45f341178afe000c5434115815204261d8825281f31da43b787950c923c9a07bc14302c102fe05f827504e630f205fcc2904f2332a05dc3cd03390246666820708d502361e080a70e9e0904075830903ee062c13682711a41020e053840a809f30bc6198267185101164b8820c8077362c7268277190100be6ce8dd703ca07bc0f88d751822023470a4005870e04a40024021906a20dc0104005870e00bc002803b075604fa01dc0bb009e00bc165800507be0e2c041803b0aee060c0af8b43140e2d2c29e89a8807700bc165800507be0ea4041803b009e045c5ce8101140e2d0c5a5804501ed020e01d804f173a04440808b431656011658f8fd1167900ee01782cb000a0f7c1f486e30752045c5ce803b008a02fc7e190bb0105011601782cb000a0f7c02283e90dc60ea423b8b9d09aa309404840f793922d640e98b74817f03dc7e180f90295013e02780bb800a00bc165894e809f048401782cb000a0f7c1f486e30dca0ea408b8b9d08ee03dc0848577030e309408681830122013c08a80eb01e6130c05f83bb017504562af817d07ea36a4016404f94de07ec4c880ef18be093c261804f0249024608685311a6a43e475b8e1b1cee0244075410982120ed408a4109876a042401782cb000a0f7c1d48121173a045c1c58101029e19fc18a82c11355053e2e7802f173a04041738e790f76) (q (ReplayFast.packedGroup 6 0x4c00280690b5a06c40d6859f0c6206d2009c00500d216b40d881ad0b3e22ac00982d70c6e0952009c00500d200640d98013100a218415a807910f610e41d083a310ea20d406380af0102072c426802905a6123c64e4081836206b40d78c93192e096c6484079900a00140348861056a06c40d6800b035e004c1bb823b1b1e35546d682d3109a072c0f381e910ea36e43368c0280e301e45a08071161e1bdc00280a90aea3bc41e880470f3e2cec58e80cd217e2ca42e4859080e301c403c817d168101e60408b0f00f2281405589a7011208fc4a480d1167615dc26a8ab901aa2bfc59485eb159e2bb40b087c481ab020406a8b0e8113022400680e11666034459d857709aa227405e85951e3a03042898fcd1ce6361c22d82ec81c300340408b0f01a22cec2bb8ab90afe227423c80e1055e08fc159806901e2269c03c8a0502ce3a140bf91311692386c57f841f07123c0a078c07b09121c9c86d85d081c3034459d8ab901022c3c07089a700f634ac5028b2902be044a070c0e115da2ae40408b0f0a4e06ac3b786490eca2ca2070c0791f7a281206ac08900f6269c7de8aed083e2d22068c08901022c3c55c8e5d0f7a3ccc28d807b134e3ef4576831d07261074780810106e21892064c0f9078d02ae03d8089940a01e635a807881030ed403cc57f02a101c635a8a0480b31da43b780cf0c92150c0c94033814e04a2016c01b162601ec5048ac51695009e1c28068803f030c59f8499097e12e47908b21165a2cdc3dc83fb031e1e54078401b80360cbc5788b4905ae009c00f854d1605009e03d8a09065e2bc41998a4d000a01a41c183cb16062af41cd82b10155006e5a482ab168a0b5c55e8027149a006c57881cb00f628241cf800500d20ac430988ab00662cfc28d8b4b0a060c8c6b08d911f363a8200dcf61167e13d4590851d004e29340168dcd02a62d1400d8b4a805b003427a80591ec222ac080810f1cfe04fc5a2802d167d01667b0806d02a61a9c0808b45167e13d4016c02d164100ee00285a0804f001403482d104fe01fc010803b046e009c2f385e309ea03cc04291190976080201dc07f000a25c4168827f0042034487d8b210fb6166c2cb803b03c2178c5ae847e8077003413f8111167e0404455800f00b22d14016cfd11659009e03f82d1004d007e455813d167e01ec504834100e62d1425b8b13003e2d22013c9d50109008611a8965045d007e002806905ee0b5c37a83e906662af452681cb056201e200dc05b01022c842fa8b2d03be0fec253900c802b04741928026801b229c01d83f30036008400688f111a6205c63d90f90aee16f4417853111fe045c1948e5511c60ef43de85010f561e1c799810716ed003601d85bd113600ec1f98c7b103a0054453801f001a2194010803b064e1f1438b877102ce43e4298850b0a1216bc2d9859d065213ac016880b093e3c7a016c8a706522194016803905760f1c1c581a3015a1c8445f82bd1165005600d8880801b008401d83f318f6003400a90f90a62022400f801b0192203446380711041032601d83f318f60084453800d002a43e42988089003e00f440c883d100201c6102865280430cf400fc01f0036229c01d802d21f2142c78e806f1089007e01d83f318f600ec2de801b00761bec87c803b07e600342d2859d002a14c404480710c0e132c7238e41183610bc46f401b803600ec2de80c902e9006e01d83f318f62074064803b0aee0fcc006801f0036005407087bd1e6603540a188ad09e2040440382210041050e39d803a81ab00ec87c8531110a229c07087bd000a01a401d80d508963ccc2bb83f3115a13c408081411112213c43c8555227221f2070c0d5064e229a06ac0d5117a0e9c250890481ab00ec87c853111c60fcc63d882f114e00b41fb83f50e36241434d8816819300ec14f90f8807703540c0803b0b3a16bc3498d4480770324016803b01c212d433c40e1877200ee064802d01c200ec52a9103095e08f413186e50b1900ee07080c90b3a00b42c588df0192038447684bd120a00ec4628375019202a42d7859d0d260fcc47a8181135d0386064814f007616bc2ce8693005a0fcc25a82630ca2162c070814306ea061c0ab818b031a42446df88c0831b36fc45f418b819236fc4614187805a032425a80d302fa08f2070c02d019212d413188650ca219640a7803b01c20aec0c381570285061e2ce80c9005a162c05485af0d260fcc7138e2b1c4610ac46a84671c59055e01680c9096a098c054857502ae18fc5c741579b8e2052070c0c9015216bc2ce869307e6377c6ed8ddd1bb2119c07088f0829f00ec064859d005a0fdc2d583f500d218dc0a784b504ae098c32c856310c9053e01d8e4b0b3a16ac31b80690192050c1bc8208828703242bf800d003e006c00a890711e2000c0be91268077032401d88d30dee00ec469800500d20324054802d001a0fdc2d583f50b3a050c25a82570c6e04a40da82d30385050e01d88d3000a16ac2ce86311c96050a01dc14f030200ec0a785c111a1053e06a88cf0b3a16ac31780c90b5e1a4c002885f0dee393206ac0c9195600b2064c02d07ee053c06480d511a6234446588c90d1a0d3c46387c3029e233c06ac0d510c9038624d88ee81ab053c01683f307ee0fd40c8819701c223e4478818d102e0aec06a84970922) (ReplayFast.packedGroup 6 0x2a45018371140e011476d4013808602a40098a02808700841d4838313ee001403886f513da04fc33b40138026281a010c0a9140627f42b489f506e2008400289f9004e28244fb841f12e6010c3dd8eeb0bee011634291430a9d010e0548a0314120bec4fd8043022201c2021c0a914062b3c48b402180860e0c010404393fa010c3138a08808727e44fa80a914060dc450385ef141219ec00982a502da34ac500402193ee02a450189fd0ad2002c0388a09140e14942aa875913f61fe432485830956437448b82d70041004e0098b13141226ac194806f023625345d08abc8027004c341899a80270c9c3dc80cf0ad602a400989f900de24f460e86cb155a006e7eb8ae11d961abc4d084810f022c22009c03d064e1f143b8837106520f240098027056627b2009c03d064e1f143b8837106520f0c1e289ec801b009c1c1800d16222ab4091893d1dee05e2006c02705662aec77b803d13d90006005800d02ce34ac2bb8e85069606240bf80130032142c28a8131033203e40008117001600342bb816702fe004c0cc8e85003206241a58d2b0a16145409880f90002029422b84bf01b203c407586df0dce317c00d8670800312fc0058019012615dc069855d0146117407b8045000a03640758c5f03c6193403480c71bde089c02681f5039e010c0008dab18ca37543148dd080030b0c3a4874b0e1e1c3400040439946329c61186291931000605b80010086025462a4045808a19ec06882d7040103de2bb8383004e034402280f681f3002c006857702ce05fc00981990262142c74280191a560d2c07c80ef008a0b5c08b80a308ba03dc068c46101a1045e22b80a506b6045a0a1c0a90c3e2c32050c397015e01640bd4069814201a2019c251006504261288108822b094408a404584a20112015c02b00d10016002806880db01b403440d784a2035a09fc25106c104f612881be8277094428b412d84a2051a094c2510425049e12881f882470944186403b807601a2090c25106cd045e1288ad48227094482f4111932601a2087c2510439042e12887b481ff09447f640a784a2029a07cce8900d103c6140806881c309ec03440db84a2070206cc2cf00d10356164806881a3094431b40cd851e01a2063c28900d103161438068817b0b1c03440a1866a178416382250511024615f8373079102361c9819a806706fc019408593320ddc4d54083800a177c31e824a801b003405e4081801a0482015c00d005501fe00687ac80db00340964053801a101a01dc00d084d00b600685fc804300342f2401b801a17fa00cc00d1c35003e00c8333001d006600c803b1491006600c803b148a153400782d700321a5c197803b026e0014034802d003a006c525401d86ee28ea00dc6f50d1a37e418c800500d238c41e5830306c206e46e58e01069a0964152815a803314cc16b800500d2002c2df813d228634ac06c85a901420802007c01b021e003c03882d70101003e046801d00da003c00d8083000a01a4075824700a6008430a8019040100760468083003a0066002801900d21ed4219401d801a01c4046801b00163bcc0028069003a021404e820100fe1f6a00ec08d00e219f4054808300760014034801d0059023616b80708037041401d801a81070e0c082838302da042c04682ef0aa6001416b863505a2184c0348091000a0b44309808305ae18d403483d506d2447c82387d7038a03fc17881270fb20a8430083f881030f7c1f48005019a1b0c7298613010204a2046c383137901fe2cb8123205601fc16b8005004240d40424083800a01a4062813505ae18d201dc071024600ec041808d05ae001409a80688107023416b81e3000a020c034408d85ae078c00280690076023401d80d105ae001403480d5018e0f9206ac3d305ae00145f9806881a30b5c0f180050c26034201dc38305ae0014034803b01aa0f640aa800505ae078c03490af0105035616b81e3000a0354857803281ab0b5c002806901aa1ed409a40d5800a113c03440d19e9a03341ef403b8076078c16b826e807700140f1861305ae04ec33e800503c6184c71c824901a2171401d860a81a30b5c002820100d103361e7800500d204d4063c44f0c2e198c1bf40bf8152111201ac03502d607cc0ed40ab87aa0f34157800500d20244055827d098d02ae055825b04b902ae6be826118a102460488d7d18a209e46c44091812219a4717409184ea024204bcccd04b633c2048c27318fd022605f856081033abc0424079870600140ac401b800a01a400d8383015240fc13f801d947e291c52085551475006614286dd0d85004e0068e851e06386a005c00b10fe004c43d8019010220d400e807b10ea206c20f88aa802701e40094081807a228a03cc1b103660dba00cc019112d007635781af03660ecc0988316803302a400e80730032206c455887b11460dd414988351f7a181200ec6cb0b110066005887e8027228c01e8834801716b4009807907b2167c1ed8005035a06bc00586310cba08c40b8884c801700342d6801d002601e41ec800b0032167c2d883cf03ae0f6c0028069036206b40d980970466036c17c887480f300342d6801d002602041eb800b0032167c2d883cd03ae01e443a4081835a06bc040821910990206014800500260f9c1c581ad06e201a40d8809080f306bc0d982648027))) (q (q (ReplayFast.packedGroup 6 0xc9c3e287710f7a3ccc3d587b90eae27d41c9808d024a0adc157804513ae29ac0b9897280bf014c19387c50ee21eec775856b13ee3c34022860909d627b2029c053141101562558b2c80a700f45a5400d88a212741cb80b5001a064c38084ff12a900b61a484d50a62176c21086ab00a600b436a404b8ae6012a01dc65f0009009e09a80c48047113c0664021947a292c4be8a39123600e4518401b8036013c13682688037013c67b8273197d005668f8c3904e6331a006c0cf0f721ccc3cc876509e6104a000c00d01522d0c00680a9002a2c34000803d1405000600680a9002a2c3403d89a50002251c7de8aeb00360d045a18039156d006e00a80a9001a2c34000894712ea00340548afd1f7a2d145a18371001a02a400a8b0d00f62694000894715d60e340a183bf0eda3ccc0d38b1b0a5a1a94187814108e6039c59c40198d8e1abc00580550c3639a41888317067e085410781d50076031a000c071002a02a4006807b00321b3c098814302322694000834b164e2ce4598801b097e2c6c1fd820b00b6019c07582d5148d006e00a800d028602a407780ed05aa016c55b8335060a06da00cc0a9001a0054586807b134a059c1b880ad01822adc598901b15d6050c1c9811d00e200045938b390a420f0c3b4876b0eda1e547758f330baa051458d805b097e006400680a9002a2c345a280bf195d006606c80f2802b01c437a800d01520e0c57e801514060fbc00c4015801a02a41c18afd002a00141d38079156e423457540199a5e005600680a90756280c00680a9156e0034054838315fa05941c58005168a11a4593400d802a0084011893d003202a43658aad004e00345888b130ad60c9c3dc80cf0035010e2408b08804f00540108aad002a0084011893d0032009c09180a900863fec78f86fb0f02195c32c8b09094a33ea021c0190762145472d4023802a008401186750019008e038801500423ef403d8001086900861c1801980422c0400c8b03064e1ef47998023001a0e9c03d83ab1e4a29ac4cc811900be026449d402380e200640108b010dea001458183270f7a3ccc02189990236017c49d82d71a0a1ee40678371155603940588623004604a403b405f800a3e240388a3b0dea0b4c4398d04808700640108b0116060c9c3dc80cf001e24ec03880fb06bd008600c800500422d2c02f894b0126010c0f68aba8127008400c800516960dc403d83ab135201e4293809480bf008400c800f1352149c0028b4b06e21df43138b2a8043006400283710a4a008402f877d001a008c1d5807880430064049800f000a00840528a6b00e21b0426c81290175029600280a507b20482052c3a90131008600780210752026400283d7005229340cf8abc81331b040384021800a29ac33f802119c5024e00c8093001a0e9c03d83ab1e4a29ac03c80fd013219fc60040998032024c00683ab00f214940028371012b008c3be409380be0064002894d157a0e7411d82b5015e049c1e683db01ad017e00c81650a4a00141b886c5064e1df43dc80230eba01c411c86f506a60e2c09f4019802a2bcc02f800d0cf600545888b1300f6266c2928371064e04cc3de892b0f0e3ccc0498b05089628f400c84a7160d00662bb807b1336059c0058139020e016c49e80bd1d0a05fc07580b90031024e2bb807b133614c41158fbd15c1017e00a8b1100de24f457985250f122c1a020c527139d008611d8abc802b017c0138015169615ac010800d06e2024c59e851b0081024e00a8b4b0042003402f802706e215ac02080698016148c2938b1f0e4e26a202fc015169615ac010800d076a0dc433d8b0107221b1427289a9009a2cf48a1868502ba0cdc36b404d8d8a07440b283910ad6146c72e84b70efa04cc3dc80cf0eba4444774872906a20d4c04c811f052a0b943a8906a808315f455d4021802a01ec0108b3d076a0dc47de8aef03ea152455d402180f60ed40108fbd000207d453580931a35008600a894b002a01ec4d48527076a0dc455d82bb1f7a2bbc0fa8393077e1dbc324814d169500560108069012a0054026837100821fac3e2877107920aec02f8aaa81473a6457a4095802a01341b8804100d21fac3e2877107920aec1e1838b083e3c64554406980be0dc400a8b0300d21f143b8847d157901a629286fe80830054026802100f601044cc802701ea26aa020c02100f6013429289ab09da05a200ac04d076a0dc402f8015001a01bc49d83911da60594780890b008245144a24015802a01ec0268fbd14d601a4292837101861a5c2c28d190f8a1d842e68c72812702a437d4069809a346c1da80a900021bea00ac07b121600547de8938802b017c49d804d0a4a0dc408e841f071a1a9407481030b023c0408087690eda1dbc34289451d321d5c3d58f330c9224fc18085b90be6005202fc03d001a01ec013804d076a02a477b8a6b1a360ec406e86fb0c962d8c07f81a4809b00841da807b1f7a07d2010c03d0019004e28d85271345003602f84fd008602a4010804d0cf60dc45018a0913f2281c00980451d9626843c089ff001a27b431d812b064e3b6c3dc87c50a8e1e543b8847b06f60f244fd891706323d5a02fc04301520084026867b06e2280c4fc8a070026011476589a1001a1bec32586590d5e1494095805f06320d640ee404d804e28244fb86c50026) (ReplayFast.packedGroup 6 0x1a5c3f9803f1c0900ae0048013168600644d28329168a0034000800b00563ef404090b715d60b7459c402b8012004c4a38b270006004c0048b450ae200644d28afd06ea2d0c194800d0a5a002c15d838f09d60b7c3b4876d0d0a43243ca87871e6600ac5988643005e2c6c2548106805f3a6483f8e71021a01fa015c2bb0c1e02cc58d82ad1d3213fc2fc40198026002403d8a03007a2d0a009c00900e605f41b18073179632ac379817d0aea1b4c00880010026245c4fd8a070c42018c00c89f7013e0a5c7038c15140229ac357804a80332f2c0be8013140e245c1a08ac9000600e44fa401380e62f2c655817d0aea1b4c00883b50026006459a8b2b163e0fc410f8b01159207d200ccbcb0026046c1948ba10005004e1da894b087e2502008c9ab0d722532006c9a5140644b457e4009801a01ec0048a6b1f7a0032004c019001a01ec0048011004205343e287710056266449d8b01065200bc00983c8805700ac1c78002805f0064004801106ea24ec006807b133200840a687bd1e6600bc7de8ade805f04940a0871b0d0a456408080a28057004400c800d00f600840a687c50ee200240158375133224ec580832900260f1a015c011001a01ec010814d0f8a1dc42b5850d078600ac19480110032003403d8021029a1f143b880091602252c0b180028057003403d80190026242a010c5270a4a26a2008c009001a01ec00c894d13562c0c02a801102620ecc0d080ad0042190c0018b3705760e3c5a583290191008600680111ffe00240b380011ffa154c3638b5d0309004e15d800280232bc4006807b1356149c00c894d00aa101400c894d00060aec006807b13560024581838d063a3d0a004c00d00f600640008341002200242db8b4a80131b2c0b680190002003420883b1001213542bb8457053a00440098f4f208d004e3548e4f00f900461d883550d5e0af40154009800200341d883550ad6006400985850f8a1dc400480111ff6411c32186410ca2192c0b7802100570eb40ca8ea50ab5008600183b100021044365816d06820ed400581f5025e0bc4017859b004217a411a803104be01b401580491ed100463de87ab0002104417083b106aa0ed428a869f0d5e447c7b481f5002200d42ad87c50ee21ee43ab864300060e4c17e83c70532382201acaef090a2ba2017c697056e0524017400980020ec420883550d9605b41a083b5055e143c2ab81f50a2a1444354911f07923da47278011002e00241bc80cb1aa203540708643010e00840c280350aa2132200fc6cb076239941db85150aad0066000800b001a020403d8fbd06960064022801f009a04241d880d9076d007e4d58af1166e0c7424e8d1b1a2619bc00f404d800600347de84ef008a000403d800b0102004c1da81f50d2e05a468c915916010116006807b007f3ef45354019801a3ef403d8a6b001a01ec0008fbd133e2b9418e80030726002c04080131a220ec457b81691659003e007801900020b5c37a83e9085229aa00cc4dd16221a5c495806f069e27e45828fbd069612fc0fa8a6b16121274709400f801e01ec243807100f60032001c003125e00644c6800f155a01ec01f401980322adc001892f008a2ab452b8070808b006455b817d000624bc01fc9ed158a2aea00cc04d155a000c4978abd0fd61ee40678ab1007e3c4c20f89ed1f7a2aa2001c053000a2ab40018ab7008a2aac00c8aa900b2107c55e40598006019c55b401980062adc033807100322abc55e8053000a2ab40018ab70fd61ef47998787008a2aac2938375026612b455d83130aee041a00cc0451556000c55b8053000a2ab40058ab11caa1ee43dd80cf1dd63c4c4f68131157a1d1400c802d0625006655980451556014c0028aad00062adc0698ab11caa1ee40678f1313da04c43ca813700b20e2c0d080ad0d5e429400c901c808b017c55480451dee27b202fc003156e019c0298005155a149c0008abd0fd61ef4799814a808b000c0228ab680a7034c5588003156e019c72a87c50ee201144f6805300be2aaa001c17d13da15fc55880031575014e0298115156d014e0268aad057e01ec4c68ab1159e2ee43e280ad0ee20eb40298aa8807f15a40268aad1556019c29380010b0a1ef4799806913da3bdc312803f155101a6026821a80cf263403d804513d90166293805902d1017e497804d155a01ec4c6809100b30ca455d4045809a0112029caad063a0f241bc8abc809b01c402689ed07562d8c0568001156201ec1d3800514d617c41ef892f055e2ee2026c0710dea00140008abd1a460ddc55585df0a9a18ec321892f08362aca022caad031201c4006c04500be01340298045007a15ac00683790afa146c0348b3c801b00f45778b2b001a2cd402c80ad015e252c06c84b901dd016601e800d166a0e5c1ca8059019e0adc3dc8a4b0fd6077c4d4835d163d01360298045007a01341ba8067057a26843828b350c760732033c03d160101360298045009a017e01e8aba809b00f42b5800b00020e5c050805f135204ac4a580751a3a2cf41d7851b160215f4026405f872e00f427287eb0f72033c3fe8b01057a1c12022ca0700a6017c32189ed064e1f143b887bb1dd615ac03389a113ee3c3427580450c41017e02983270f7639e4000805f13da019c1d7807714021c7c173407782da13542bb843680cf)) (q (ReplayFast.packedGroup 5 0x43c00081048017000c0048005000217ea001c009000a0054014813d0006000404440038026002400a8029026e0044007800b148e05dc4eb8a4b0a4a29040d480028017002400a8029000a029c0058665002d002e0048005002a00a4005813b0012001400a8029014e004c000862b0c050056004800500320b4c09e800b0276044c00080891bea00241698005001e0004333864f0cc2124c0e3801503d6291a00cc009000a005c007800100060ad400c812d000e297200bc009000a000400d4013801200140078003056a00040098019025a001c00b805c80330014044813d05a633dc617827919fd004e094810b011100460008019001100360da8403009e199404b8d22801700241d3800d001600240078003015e1be406984090801003602b800901f6003c0058009000a00040108003056a02bc006831900520b8c37a8fc100221b6c00980850c76018403580df15f10036004800116a9002e004800b14061be4023800b1406002437c89fb00a200344eb800f00ca281c2fa89fd095228042a782228017003c004800d13ae007418c832f12e60184005401d803e007400689d7001e016c030806512e6420c4fd401f801a275c00f89730656281a00fc0fb00110076004800b01f625ca005c00d13ae281c504800f0a4e15ac0a682290f7a0404799800b1f110036004800105a600a4855400b8236046400483a70016281c00e8a01003e27fc006802d13f5007e004811b074e003c2528a090aee046c280832701c61ef43428787011d007608d8009074e281c280800f09ba00742528a090a9e038a00ec009074e27fc008c6f50d7d003600784ad00120014000800d0032004400e802b00060ad400f402b801e1c6c503401f873e00da00ec0010012006400689f515be1cdc020401180121bd400784ad084604dc06986db0006190c0088af90c8e27fa009c01d149900260048013161a05f4004867300270024588801315c2007c7de89f8803f0024001800f0d5e2c4c2b583270f72033c35b8af30d960af4021401380122c442928003001e004c4fc8fd7019e1ee43c5401380120bdc007800100f6266c0fa8b070e3e0b62007c01f002600245e58b0d00562c2c0078b068057002400f80130002002c0408486803f004c16b800500021bd41f4802900662fca009c009127a004c48b80010033059c37a8f6d0305004e4a68009127a000437a800d00060014000893b06ee0e7411d8e1f1b8604a40558154801b1bd40b686cb074a441c80b836b223e005c04140098002006400680091dee29ac00f40098026002402b400d8012004c5a18019134a0ca40008afd168a00341ba802b0aee) (ReplayFast.packedGroup 2 0x3880010012001400186f900160034053802501b6001c2cc803b0bf5003600082d304d5002e0008009000a003c00186f90b26002c044800900061be4333840c8017034c00083e9004e008c014800b013a022c04d400b8c2e00ea001c009000a000c00580010019002e00480050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26413 : (runProg 6 (evenMask 217) (s26413,get4 s26413 0) p26413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R (R Z5241 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1749,Z6806,Z1749,Z1749⟩,⟨Z2666,(R Z7732 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z185,(R (R Z4432 u26 26) u90 90),Z185,Z185⟩,⟨Z1130,(R (R Z5432 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2021,(R (R Z7036 u64 64) u70 70),Z2021,Z2021⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,(R (R Z4712 u56 56) u124 124),Z459,Z459⟩,⟨Z1383,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1383,Z1383⟩,⟨(R u43 Z2224 43),(R (R Z7340 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3325⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4950 u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1547,(R (R Z5750 u124 124) u126 126),Z1547,Z1547⟩,⟨(R Z2456 u64 64),(R Z7467 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,Z5298,Z1027,Z1027⟩,⟨(R u107 Z1827 107),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),Z7776,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1160,(R Z5478 u124 124),Z1160,Z1160⟩,⟨Z2054,(R Z7117 u64 64),Z2054,Z2054⟩,(R u43 Z3002 43)⟩,⟨⟨(R u43 Z530 43),(R Z4799 u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1421,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1421,Z1421⟩,⟨(R u43 Z2246 43),(R (R Z7366 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3432⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4984 u26 26) u90 90),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1599,(R (R Z5848 u56 56) u126 126),Z1599,Z1599⟩,⟨(R u113 Z2511 113),Z7544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4232,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1067,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1067,Z1067⟩,⟨Z1881,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1881,Z1881⟩,⟨(R u127 Z2818 127),(R Z7822 u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z335,(R Z4524 u102 102),Z335,Z335⟩,⟨Z1218,(R (R Z5529 u87 87) u124 124),Z1218,Z1218⟩,⟨Z2095,(R (R Z7297 u16 16) u80 80),Z2095,Z2095⟩,Z3105⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4830 u26 26) u90 90) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,(R (R (R Z5643 u26 26) u56 56) u90 90),Z1466,Z1466⟩,⟨(R u45 Z2305 45),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3506⟩,⟨⟨(R Z931 u90 90),(R Z5025 u56 56),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1647 u64 64),Z6450,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2528 49),Z7601,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩⟩,⟨⟨⟨Z158,(R (R (R Z4370 u26 26) u87 87) u90 90),Z158,Z158⟩,⟨Z1103,(R (R Z5393 u56 56) u102 102),Z1103,Z1103⟩,⟨Z1944,(R Z6967 u70 70),Z1944,Z1944⟩,Z2879⟩,⟨⟨(R Z378 u16 16),(R Z4612 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R Z5588 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2176,(R (R Z7321 u16 16) u80 80),Z2176,Z2176⟩,(R u127 Z3242 127)⟩,⟨⟨(R u45 Z631 45),(R (R Z4879 u56 56) u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1506,(R (R Z5702 u56 56) u124 124),Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z7424,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3596⟩,⟨⟨(R Z988 u87 87),Z5210,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1673,(R (R Z6766 u16 16) u80 80),Z1673,Z1673⟩,⟨(R u113 Z2602 113),(R Z7659 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1008,Z1008⟩,⟨Z1772,Z6821,Z1772,Z1772⟩,⟨(R Z2676 u124 124),Z7745,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z189,(R (R (R Z4440 u26 26) u90 90) u102 102),Z189,Z189⟩,⟨(R Z1144 u70 70),(R (R Z5437 u26 26) u90 90),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2029,(R (R Z7062 u16 16) u80 80),Z2029,Z2029⟩,Z2949⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4734,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1388,(R (R Z5610 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R (R Z7345 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3357⟩,⟨⟨Z724,(R Z4963 u124 124),Z724,Z724⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5803 u56 56),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7485 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5307 u56 56) u124 124),Z1032,Z1032⟩,⟨Z1847,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1847,Z1847⟩,⟨(R Z2757 u56 56),Z7787,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z263,(R (R (R Z4461 u26 26) u90 90) u126 126),Z263,Z263⟩,⟨Z1164,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1164,Z1164⟩,⟨Z2062,(R Z7136 u64 64),Z2062,Z2062⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u107 Z547 107),Z4808,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1432,(R (R (R (R Z5628 u26 26) u56 56) u90 90) u102 102),Z1432,Z1432⟩,⟨(R u43 Z2250 43),(R (R Z7373 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1605 127),(R (R Z5860 u124 124) u126 126),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2515 113),Z7567,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4246 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1090 u87 87),(R (R (R Z5348 u26 26) u56 56) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1886,(R Z6936 u70 70),Z1886,Z1886⟩,⟨Z2867,(R Z7842 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z348,(R Z4560 u102 102),Z348,Z348⟩,⟨Z1240,(R (R Z5538 u56 56) u87 87),Z1240,Z1240⟩,⟨Z2100,(R (R Z7302 u16 16) u80 80),Z2100,Z2100⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z593,(R (R (R Z4834 u26 26) u56 56) u90 90),Z593,Z593⟩,⟨Z1472,(R (R (R (R Z5648 u26 26) u56 56) u90 90) u126 126),Z1472,Z1472⟩,⟨(R u45 Z2310 45),Z7401,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3545⟩,⟨⟨Z936,(R (R Z5033 u102 102) u124 124),Z936,Z936⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6649 u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z7628,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3767⟩⟩,⟨⟨⟨Z164,(R (R Z4392 u87 87) u102 102),Z164,Z164⟩,⟨Z1107,(R Z5401 u126 126),Z1107,Z1107⟩,⟨Z1956,(R Z6977 u70 70),Z1956,Z1956⟩,Z2883⟩,⟨⟨Z389,(R Z4628 u102 102),Z389,Z389⟩,⟨Z1292,(R (R Z5592 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2202,(R (R Z7325 u16 16) u80 80),Z2202,Z2202⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4895 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,Z5712,Z1515,Z1515⟩,⟨(R u45 Z2331 45),Z7430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3614⟩,⟨⟨Z992,Z5215,Z992,Z992⟩,⟨(R Z1677 u80 80),(R (R Z6771 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2614 113),(R Z7666 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z5256 u126 126),Z1018,Z1018⟩,⟨(R Z1782 u102 102),Z6846,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2688 49),(R Z7753 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z193,(R (R Z4446 u26 26) u90 90),Z193,Z193⟩,⟨Z1149,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1149,Z1149⟩,⟨(R Z2044 u111 111),Z7068,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u78 Z498 78),(R Z4748 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1409,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1409,Z1409⟩,⟨(R u107 Z2238 107),(R (R Z7354 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3392⟩,⟨⟨(R Z748 u16 16),(R Z4972 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(R (R Z5819 u56 56) u102 102),Z1575,Z1575⟩,⟨(R (R Z2485 u80 80) u111 111),Z7502,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4192,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1037,Z1037⟩,⟨Z1856,(R (R (R Z6922 u16 16) u70 70) u80 80),Z1856,Z1856⟩,⟨(R Z2782 u126 126),(R Z7796 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z309,Z4472,Z309,Z309⟩,⟨Z1202,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1202,Z1202⟩,⟨Z2081,(R Z7162 u64 64),Z2081,Z2081⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),(R Z4820 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1447,(R (R Z5633 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1614 127),(R (R Z6246 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2519 113),Z7574,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4268,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5358,Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R (R Z6945 u64 64) u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2871⟩,⟨⟨(R Z352 u87 87),(R Z4580 u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1244,(R (R (R Z5562 u56 56) u87 87) u102 102),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7308 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3176⟩,⟨⟨Z607,(R Z4846 u124 124),Z607,Z607⟩,⟨Z1489,(R Z5660 u124 124),Z1489,Z1489⟩,⟨(R u109 Z2315 109),Z7412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3557⟩,⟨⟨Z960,(R Z5048 u124 124),Z960,Z960⟩,⟨Z1656,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1656,Z1656⟩,⟨(R u113 Z2555 113),Z7645,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3795⟩⟩,⟨⟨⟨Z175,(R (R Z4416 u87 87) u126 126),Z175,Z175⟩,⟨Z1111,(R Z5409 u124 124),Z1111,Z1111⟩,⟨Z1965,(R Z6997 u70 70),Z1965,Z1965⟩,Z2888⟩,⟨⟨(R Z404 u80 80),(R (R Z4644 u102 102) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1304 u90 90),(R (R (R Z5596 u26 26) u90 90) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2206,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2206,Z2206⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u109 Z659 109),(R Z4923 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R Z5726 u102 102),Z1519,Z1519⟩,⟨(R u45 Z2337 45),Z7448,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3619⟩,⟨⟨Z996,(R (R Z5231 u56 56) u87 87),Z996,Z996⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6779,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2636,Z7683,Z2636,Z2636⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1022,(R Z5273 u56 56),Z1022,Z1022⟩,⟨Z1807,Z6869,Z1807,Z1807⟩,⟨(R u113 Z2718 113),(R Z7768 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4451 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,(R Z5461 u124 124),Z1155,Z1155⟩,⟨Z2049,Z7097,Z2049,Z2049⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z512,(R Z4782 u126 126),Z512,Z512⟩,⟨Z1413,(R (R Z5619 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2242,(R (R Z7360 u16 16) u80 80),Z2242,Z2242⟩,Z3401⟩,⟨⟨Z767,(R (R Z4980 u26 26) u90 90),Z767,Z767⟩,⟨Z1583,(R (R (R Z5832 u56 56) u102 102) u124 124),Z1583,Z1583⟩,⟨(R u113 Z2507 113),(R Z7511 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z5340 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1863,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1863,Z1863⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7811 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z328,Z4496,Z328,Z328⟩,⟨Z1207,(R (R (R (R Z5517 u26 26) u56 56) u87 87) u90 90),Z1207,Z1207⟩,⟨Z2085,(R (R Z7184 u16 16) u80 80),Z2085,Z2085⟩,(R Z3074 u64 64)⟩,⟨⟨Z573,(R (R Z4826 u26 26) u90 90),Z573,Z573⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5638 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R (R Z7386 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3491⟩,⟨⟨(R Z907 u26 26),Z5006,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1627,(R (R Z6263 u16 16) u80 80),Z1627,Z1627⟩,⟨(R u49 Z2523 49),Z7588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4318 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,(R Z5371 u126 126),Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z6959 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2875⟩,⟨⟨Z359,Z4600,Z359,Z359⟩,⟨(R Z1248 u87 87),(R (R Z5577 u56 56) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7316 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z615,(R Z4855 u56 56),Z615,Z615⟩,⟨Z1494,(R (R Z5684 u102 102) u124 124),Z1494,Z1494⟩,⟨(R u109 Z2323 109),Z7419,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3575⟩,⟨⟨(R Z983 u87 87),(R Z5204 u56 56),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1664,(R (R Z6732 u16 16) u80 80),Z1664,Z1664⟩,⟨(R u49 Z2576 49),Z7653,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3830⟩⟩,⟨⟨⟨Z180,(R (R Z4424 u26 26) u90 90),Z180,Z180⟩,⟨Z1115,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1115,Z1115⟩,⟨Z1996,(R (R Z7008 u64 64) u70 70),Z1996,Z1996⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z434 65),(R Z4688 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5601 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u43 Z2216 43),(R (R Z7335 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3310⟩,⟨⟨(R u78 Z703 78),(R Z4934 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1534,(R Z5744 u124 124),Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7456,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3641⟩,⟨⟨Z1000,(R (R Z5237 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1731,Z6794,Z1731,Z1731⟩,⟨(R Z2651 u56 56),(R Z7687 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5242 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1754,Z6809,Z1754,Z1754⟩,⟨Z2667,Z7737,Z2667,Z2667⟩⟩,⟨⟨Z186,(R (R Z4434 u26 26) u90 90),Z186,Z186⟩,⟨Z1132,(R (R Z5433 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2022,(R (R Z7054 u16 16) u80 80),Z2022,Z2022⟩,(R u113 Z2937 113)⟩,⟨⟨Z463,(R (R Z4714 u56 56) u126 126),Z463,Z463⟩,⟨Z1384,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1384,Z1384⟩,⟨(R u43 Z2225 43),(R (R Z7341 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3326⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4953 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u78 Z1548 78),(R (R Z5792 u56 56) u102 102),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R Z2457 u16 16),Z7474,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3652⟩⟩,⟨⟨⟨Z35,Z4088,Z35,Z35⟩,⟨Z1028,(R Z5303 u56 56),Z1028,Z1028⟩,⟨Z1837,(R Z6891 u70 70),Z1837,Z1837⟩,⟨Z2734,Z7780,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1161,(R Z5479 u126 126),Z1161,Z1161⟩,⟨Z2056,Z7130,Z2056,Z2056⟩,(R u43 Z3007 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z4800 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1422,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1422,Z1422⟩,⟨(R u43 Z2247 43),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3433⟩,⟨⟨(R Z776 u111 111),(R (R Z4985 u26 26) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1601,(R Z5854 u124 124),Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z7545 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1076,(R (R Z5345 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1882,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1882,Z1882⟩,⟨(R u127 Z2821 127),(R Z7832 u64 64),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z341,Z4532,Z341,Z341⟩,⟨(R Z1224 u56 56),(R Z5533 u87 87),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2096 u102 102),(R (R Z7298 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u45 Z3113 45)⟩,⟨⟨Z589,(R (R Z4831 u26 26) u90 90),Z589,Z589⟩,⟨Z1467,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1467,Z1467⟩,⟨(R u45 Z2306 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3517⟩,⟨⟨Z932,(R Z5026 u124 124),Z932,Z932⟩,⟨(R (R Z1648 u16 16) u64 64),Z6454,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7604 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R (R (R Z4371 u26 26) u87 87) u90 90),Z159,Z159⟩,⟨Z1104,(R (R Z5395 u102 102) u126 126),Z1104,Z1104⟩,⟨Z1946,(R (R Z6970 u64 64) u70 70),Z1946,Z1946⟩,Z2880⟩,⟨⟨(R Z379 u16 16),(R Z4616 u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1270,(R (R Z5589 u26 26) u90 90),Z1270,Z1270⟩,⟨Z2177,(R (R Z7322 u16 16) u80 80),Z2177,Z2177⟩,(R u127 Z3244 127)⟩,⟨⟨(R u45 Z633 45),Z4883,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1507,(R (R Z5703 u56 56) u126 126),Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),Z7425,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3598⟩,⟨⟨Z989,Z5211,Z989,Z989⟩,⟨(R Z1674 u80 80),(R (R Z6767 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2603 113),Z7663,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,Z5253,Z1009,Z1009⟩,⟨(R Z1778 u102 102),Z6824,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2678 u124 124),Z7746,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z190,(R (R Z4442 u26 26) u90 90),Z190,Z190⟩,⟨(R Z1145 u70 70),(R (R Z5438 u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2032,(R (R Z7065 u16 16) u80 80),Z2032,Z2032⟩,Z2957⟩,⟨⟨(R u78 Z486 78),(R (R Z4738 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,(R (R Z5611 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R (R Z7349 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3359⟩,⟨⟨Z738,(R Z4964 u126 126),Z738,Z738⟩,⟨Z1572,(R Z5807 u56 56),Z1572,Z1572⟩,⟨(R Z2482 u111 111),(R Z7488 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1033,(R (R Z5308 u56 56) u126 126),Z1033,Z1033⟩,⟨Z1849,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1849,Z1849⟩,⟨Z2764,Z7789,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1167,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1167,Z1167⟩,⟨Z2064,Z7146,Z2064,Z2064⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z548 107),(R Z4809 u56 56),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1433,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z1433,Z1433⟩,⟨(R u43 Z2251 43),(R (R Z7374 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1608 127),(R (R Z5863 u56 56) u124 124),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2516 113),Z7568,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4248 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R Z6937 u70 70),Z1887,Z1887⟩,⟨Z2868,Z7844,Z2868,Z2868⟩⟩,⟨⟨(R Z349 u87 87),Z4568,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1241,(R (R Z5540 u87 87) u126 126),Z1241,Z1241⟩,⟨(R Z2101 u102 102),(R (R Z7303 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z594,(R (R (R Z4835 u26 26) u90 90) u124 124),Z594,Z594⟩,⟨Z1473,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1473,Z1473⟩,⟨(R u45 Z2311 45),Z7406,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3546⟩,⟨⟨Z941,(R Z5040 u126 126),Z941,Z941⟩,⟨Z1652,(R Z6669 u64 64),Z1652,Z1652⟩,⟨(R u113 Z2552 113),(R Z7632 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3773⟩⟩,⟨⟨⟨Z165,(R (R Z4406 u56 56) u87 87),Z165,Z165⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨Z1959,(R Z6978 u70 70),Z1959,Z1959⟩,Z2884⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4632 u102 102),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1299,(R (R Z5593 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2203,(R (R Z7327 u16 16) u80 80),Z2203,Z2203⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4898 u56 56) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,Z5720,Z1516,Z1516⟩,⟨(R u45 Z2332 45),Z7432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3615⟩,⟨⟨Z993,(R Z5218 u56 56),Z993,Z993⟩,⟨Z1678,(R (R Z6772 u16 16) u80 80),Z1678,Z1678⟩,⟨(R u113 Z2616 113),Z7671,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4036 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R Z5260 u102 102),Z1019,Z1019⟩,⟨Z1784,(R Z6847 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2708 113),Z7757,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,(R (R Z4447 u26 26) u90 90),Z194,Z194⟩,⟨Z1150,Z5443,Z1150,Z1150⟩,⟨(R Z2046 u111 111),Z7082,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z500,(R Z4749 u126 126),Z500,Z500⟩,⟨Z1410,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2239 107),(R (R Z7356 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3394⟩,⟨⟨(R Z749 u16 16),(R Z4973 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1577,(R Z5823 u102 102),Z1577,Z1577⟩,⟨(R (R Z2486 u80 80) u111 111),Z7504,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4200 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R Z5335 u87 87),Z1038,Z1038⟩,⟨Z1858,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1858,Z1858⟩,⟨(R Z2783 u102 102),Z7803,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z310,Z4480,Z310,Z310⟩,⟨Z1203,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1203,Z1203⟩,⟨Z2082,(R Z7172 u64 64),Z2082,Z2082⟩,Z3061⟩,⟨⟨(R u107 Z558 107),(R Z4821 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1456,(R (R (R Z5634 u26 26) u56 56) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R (R Z7381 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1617 127),(R (R Z6247 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2520 113),Z7576,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z5360 u124 124),Z1096,Z1096⟩,⟨(R u45 Z1898 45),(R Z6947 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2872⟩,⟨⟨Z353,(R Z4584 u126 126),Z353,Z353⟩,⟨Z1245,(R Z5566 u87 87),Z1245,Z1245⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7310 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z612 u80 80),(R Z4847 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1490,(R Z5661 u126 126),Z1490,Z1490⟩,⟨(R u109 Z2316 109),Z7413,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3560⟩,⟨⟨Z970,(R (R Z5051 u56 56) u124 124),Z970,Z970⟩,⟨Z1658,(R Z6717 u70 70),Z1658,Z1658⟩,⟨(R u113 Z2556 113),Z7647,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩⟩,⟨⟨⟨Z176,(R (R Z4421 u26 26) u90 90),Z176,Z176⟩,⟨Z1112,(R (R Z5412 u56 56) u124 124),Z1112,Z1112⟩,⟨Z1966,(R Z6999 u70 70),Z1966,Z1966⟩,Z2890⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4676,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1305 u90 90),(R (R Z5598 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z7332 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u109 Z660 109),(R (R Z4924 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,(R Z5727 u102 102),Z1521,Z1521⟩,⟨(R u109 Z2356 109),Z7449,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨Z997,(R (R Z5233 u87 87) u126 126),Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6781,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2642,(R Z7684 u64 64),Z2642,Z2642⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4070 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5283 u126 126),Z1023,Z1023⟩,⟨(R u107 Z1815 107),(R Z6873 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2719 113),Z7772,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4452 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1156,(R Z5473 u102 102),Z1156,Z1156⟩,⟨Z2050,Z7107,Z2050,Z2050⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R Z4786 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1418,(R (R Z5620 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u43 Z2243 43),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3412⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4981 u26 26) u90 90),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1584,(R (R (R Z5833 u56 56) u102 102) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2508 113),Z7526,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4208,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1044,(R (R Z5341 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1870,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1870,Z1870⟩,⟨Z2787,Z7813,Z2787,Z2787⟩⟩,⟨⟨Z330,(R Z4504 u124 124),Z330,Z330⟩,⟨Z1209,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z1209,Z1209⟩,⟨Z2092,(R (R Z7293 u16 16) u80 80),Z2092,Z2092⟩,(R Z3075 u64 64)⟩,⟨⟨Z579,(R (R Z4827 u26 26) u90 90),Z579,Z579⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5639 u26 26) u56 56) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3496⟩,⟨⟨Z921,(R Z5008 u56 56),Z921,Z921⟩,⟨Z1630,(R (R Z6286 u16 16) u80 80),Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z7592,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4320 u26 26) u90 90),Z141,Z141⟩,⟨Z1100,(R Z5382 u102 102),Z1100,Z1100⟩,⟨(R u109 Z1931 109),(R Z6961 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2876⟩,⟨⟨Z365,Z4604,Z365,Z365⟩,⟨(R Z1249 u87 87),(R (R (R Z5581 u56 56) u87 87) u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7317 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z616 u80 80),(R Z4857 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1496,(R Z5689 u56 56),Z1496,Z1496⟩,⟨(R u109 Z2324 109),Z7421,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3578⟩,⟨⟨(R Z984 u87 87),(R Z5205 u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1666,Z6735,Z1666,Z1666⟩,⟨(R u49 Z2578 49),Z7654,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3848⟩⟩,⟨⟨⟨Z182,(R (R Z4426 u26 26) u90 90),Z182,Z182⟩,⟨Z1122,(R Z5426 u87 87),Z1122,Z1122⟩,⟨Z2017,(R (R Z7015 u64 64) u70 70),Z2017,Z2017⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),(R Z4696 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5602 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u43 Z2218 43),(R (R Z7337 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u78 Z716 78),(R Z4935 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5745 u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7457,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3642⟩,⟨⟨Z1001,(R (R Z5238 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1742,Z6796,Z1742,Z1742⟩,⟨Z2652,Z7701,Z2652,Z2652⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3998 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R (R Z5243 u26 26) u56 56) u90 90),Z1006,Z1006⟩,⟨Z1755,Z6810,Z1755,Z1755⟩,⟨Z2673,Z7739,Z2673,Z2673⟩⟩,⟨⟨Z187,(R (R Z4436 u26 26) u90 90),Z187,Z187⟩,⟨Z1139,(R (R Z5434 u26 26) u90 90),Z1139,Z1139⟩,⟨Z2023,(R (R Z7056 u16 16) u80 80),Z2023,Z2023⟩,Z2946⟩,⟨⟨Z474,(R (R Z4716 u56 56) u126 126),Z474,Z474⟩,⟨Z1385,(R (R Z5608 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3339⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4954,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1553 78),(R Z5798 u56 56),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7479,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4092 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z5304 u124 124),Z1029,Z1029⟩,⟨Z1841,(R Z6893 u70 70),Z1841,Z1841⟩,⟨Z2742,Z7782,Z2742,Z2742⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4459 u26 26) u90 90) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1162,(R (R Z5484 u56 56) u102 102),Z1162,Z1162⟩,⟨Z2058,Z7132,Z2058,Z2058⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z542 107),Z4804,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1423,(R (R (R Z5626 u26 26) u90 90) u102 102),Z1423,Z1423⟩,⟨(R u43 Z2248 43),(R (R Z7371 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4986 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 Z1602 127),(R (R Z5857 u56 56) u124 124),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2513 113),Z7552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4240 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1077,(R (R Z5346 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1884,(R Z6933 u70 70),Z1884,Z1884⟩,⟨(R u127 Z2830 127),Z7833,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z344,(R Z4540 u56 56),Z344,Z344⟩,⟨Z1238,(R Z5535 u87 87),Z1238,Z1238⟩,⟨(R Z2097 u102 102),(R (R Z7299 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z590 u16 16),(R (R Z4832 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1468,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1468,Z1468⟩,⟨(R u45 Z2308 45),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3521⟩,⟨⟨(R Z933 u90 90),(R Z5027 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6565 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7608,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3764⟩⟩,⟨⟨⟨Z160,(R (R (R Z4372 u26 26) u87 87) u90 90),Z160,Z160⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨Z1949,(R Z6972 u70 70),Z1949,Z1949⟩,Z2881⟩,⟨⟨Z385,(R Z4624 u102 102),Z385,Z385⟩,⟨(R Z1278 u26 26),(R (R (R Z5590 u26 26) u90 90) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2178,(R (R Z7323 u16 16) u80 80),Z2178,Z2178⟩,(R u127 Z3246 127)⟩,⟨⟨(R u45 Z634 45),(R Z4885 u56 56),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1513,(R (R Z5705 u124 124) u126 126),Z1513,Z1513⟩,⟨Z2329,Z7426,Z2329,Z2329⟩,Z3601⟩,⟨⟨Z990,Z5213,Z990,Z990⟩,⟨(R Z1675 u80 80),(R (R Z6769 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2604 113),Z7664,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,(R Z5254 u56 56),Z1016,Z1016⟩,⟨(R Z1779 u102 102),Z6841,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2679 u124 124),(R Z7747 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z191,(R (R Z4444 u26 26) u90 90),Z191,Z191⟩,⟨(R Z1146 u70 70),(R (R (R Z5439 u26 26) u56 56) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2038,(R (R Z7066 u16 16) u80 80),Z2038,Z2038⟩,Z2958⟩,⟨⟨(R u78 Z492 78),Z4740,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,(R (R Z5612 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u107 Z2233 107),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3373⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(R (R Z5811 u56 56) u124 124),Z1573,Z1573⟩,⟨(R (R Z2483 u80 80) u111 111),Z7491,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,(R (R Z5310 u124 124) u126 126),Z1035,Z1035⟩,⟨Z1850,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1850,Z1850⟩,⟨Z2773,Z7792,Z2773,Z2773⟩⟩,⟨⟨Z300,(R (R (R Z4463 u26 26) u90 90) u126 126),Z300,Z300⟩,⟨Z1173,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1173,Z1173⟩,⟨Z2067,Z7148,Z2067,Z2067⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u107 Z551 107),(R Z4810 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1444,(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),Z1444,Z1444⟩,⟨(R u43 Z2252 43),(R (R Z7375 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4993,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,(R (R (R Z5869 u56 56) u124 124) u126 126),Z1610,Z1610⟩,⟨(R u113 Z2517 113),Z7569,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4262 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1093,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1093,Z1093⟩,⟨Z1888,(R Z6941 u70 70),Z1888,Z1888⟩,⟨Z2869,(R Z7851 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z350 u87 87),Z4572,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1242,(R Z5546 u87 87),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z599,(R (R (R Z4836 u26 26) u90 90) u126 126),Z599,Z599⟩,⟨Z1477,(R Z5655 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z7410 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3553⟩,⟨⟨Z954,Z5042,Z954,Z954⟩,⟨Z1653,Z6694,Z1653,Z1653⟩,⟨(R u113 Z2553 113),Z7639,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩⟩,⟨⟨⟨Z172,(R (R Z4408 u56 56) u87 87),Z172,Z172⟩,⟨Z1109,(R Z5404 u56 56),Z1109,Z1109⟩,⟨Z1962,(R (R Z6981 u64 64) u70 70),Z1962,Z1962⟩,Z2885⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4636 u56 56) u102 102),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1301 u90 90),(R (R (R Z5594 u26 26) u56 56) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2204,(R (R Z7328 u16 16) u80 80),Z2204,Z2204⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4899 u56 56) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,(R Z5721 u56 56),Z1517,Z1517⟩,⟨(R u45 Z2334 45),(R Z7433 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3616⟩,⟨⟨Z994,(R (R (R Z5222 u26 26) u87 87) u90 90),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6775 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7672 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1020,Z5261,Z1020,Z1020⟩,⟨(R u43 Z1789 43),(R Z6855 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),Z7761,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4448 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1151,Z5445,Z1151,Z1151⟩,⟨(R Z2047 u111 111),Z7085,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 Z503 78),Z4769,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1411,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1411,Z1411⟩,⟨(R u107 Z2240 107),(R (R Z7357 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3395⟩,⟨⟨Z750,(R (R Z4977 u87 87) u126 126),Z750,Z750⟩,⟨Z1578,(R (R Z5828 u56 56) u102 102),Z1578,Z1578⟩,⟨(R u49 Z2505 49),Z7507,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4202 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1040,(R (R Z5337 u87 87) u124 124),Z1040,Z1040⟩,⟨Z1859,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1859,Z1859⟩,⟨(R (R Z2784 u102 102) u126 126),Z7806,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z320,(R Z4484 u102 102),Z320,Z320⟩,⟨Z1204,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1204,Z1204⟩,⟨Z2083,(R (R Z7175 u16 16) u80 80),Z2083,Z2083⟩,Z3067⟩,⟨⟨Z559,(R (R Z4822 u56 56) u87 87),Z559,Z559⟩,⟨(R Z1460 u90 90),(R (R (R Z5635 u26 26) u90 90) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2273 107),(R (R Z7383 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3465⟩,⟨⟨Z883,Z5003,Z883,Z883⟩,⟨Z1625,(R (R Z6253 u16 16) u80 80),Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R Z7577 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4300 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1097,Z5368,Z1097,Z1097⟩,⟨(R u45 Z1899 45),(R Z6949 u70 70),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2873⟩,⟨⟨Z354,(R Z4592 u102 102),Z354,Z354⟩,⟨Z1246,(R Z5567 u87 87),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7312 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z613 u80 80),Z4852,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1492,(R Z5676 u56 56),Z1492,Z1492⟩,⟨(R u109 Z2317 109),Z7414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3561⟩,⟨⟨Z971,(R (R Z5052 u56 56) u126 126),Z971,Z971⟩,⟨Z1660,(R Z6719 u70 70),Z1660,Z1660⟩,⟨(R u113 Z2557 113),Z7648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩⟩,⟨⟨⟨Z178,(R (R Z4422 u26 26) u90 90),Z178,Z178⟩,⟨Z1113,(R (R Z5413 u56 56) u126 126),Z1113,Z1113⟩,⟨Z1967,(R Z7004 u70 70),Z1967,Z1967⟩,Z2891⟩,⟨⟨(R u1 Z414 1),(R Z4680 u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5599 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u43 Z2213 43),(R (R Z7333 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u109 Z663 109),Z4930,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1523,(R (R Z5729 u102 102) u124 124),Z1523,Z1523⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7451,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3632⟩,⟨⟨Z998,(R (R Z5235 u26 26) u90 90),Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6788,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,Z7685,Z2648,Z2648⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4072 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R (R Z5288 u56 56) u102 102),Z1024,Z1024⟩,⟨(R u107 Z1818 107),(R Z6877 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),Z7774,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4454 u26 26) u56 56) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,Z5475,Z1158,Z1158⟩,⟨Z2051,Z7108,Z2051,Z2051⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z4795 u56 56),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1419,(R (R (R Z5621 u26 26) u56 56) u90 90),Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R (R Z7362 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3413⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4982 u26 26) u90 90),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1586,(R Z5839 u56 56),Z1586,Z1586⟩,⟨(R u113 Z2509 113),Z7529,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1045,(R (R Z5342 u26 26) u90 90),Z1045,Z1045⟩,⟨Z1875,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1875,Z1875⟩,⟨(R u127 Z2815 127),(R Z7817 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z331,(R Z4508 u126 126),Z331,Z331⟩,⟨Z1212,(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),Z1212,Z1212⟩,⟨Z2093,(R (R Z7294 u16 16) u80 80),Z2093,Z2093⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z4828 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1464 u124 124),(R (R (R Z5640 u26 26) u90 90) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z7388 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3498⟩,⟨⟨Z922,(R Z5010 u126 126),Z922,Z922⟩,⟨Z1636,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1636,Z1636⟩,⟨(R u49 Z2525 49),Z7593,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3760⟩⟩,⟨⟨⟨Z146,Z4326,Z146,Z146⟩,⟨Z1101,Z5385,Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R Z6962 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2877⟩,⟨⟨(R Z375 u16 16),(R Z4606 u56 56),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1252 u87 87),(R (R (R Z5584 u87 87) u124 124) u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2155,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2155,Z2155⟩,(R u127 Z3238 127)⟩,⟨⟨(R Z617 u80 80),(R Z4872 u56 56),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1497,(R Z5694 u56 56),Z1497,Z1497⟩,⟨(R u109 Z2325 109),(R Z7422 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3589⟩,⟨⟨(R Z985 u87 87),(R Z5206 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1669,Z6736,Z1669,Z1669⟩,⟨(R u49 Z2579 49),Z7656,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩⟩,⟨⟨⟨Z183,(R (R Z4428 u26 26) u90 90),Z183,Z183⟩,⟨Z1125,(R (R Z5428 u87 87) u124 124),Z1125,Z1125⟩,⟨Z2018,(R Z7027 u70 70),Z2018,Z2018⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z446 65),(R Z4700 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z5603 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u43 Z2222 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3317⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4939 u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R Z1541 u26 26),(R (R Z5747 u56 56) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7460 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3644⟩,⟨⟨Z1002,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1002,Z1002⟩,⟨Z1744,Z6801,Z1744,Z1744⟩,⟨Z2660,Z7708,Z2660,Z2660⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4000 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1007,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1007,Z1007⟩,⟨Z1771,Z6819,Z1771,Z1771⟩,⟨(R Z2675 u124 124),(R Z7740 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z188,(R (R (R Z4438 u26 26) u90 90) u102 102),Z188,Z188⟩,⟨(R Z1142 u70 70),(R (R (R Z5435 u26 26) u90 90) u102 102),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2026,(R (R Z7060 u16 16) u80 80),Z2026,Z2026⟩,Z2947⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4724 u124 124) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1387,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1387,Z1387⟩,⟨(R u107 Z2228 107),(R (R Z7343 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3351⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4957,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u78 Z1559 78),Z5802,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7484,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,(R Z5305 u126 126),Z1031,Z1031⟩,⟨Z1843,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1843,Z1843⟩,⟨Z2754,Z7785,Z2754,Z2754⟩⟩,⟨⟨Z251,(R (R (R Z4460 u26 26) u90 90) u124 124),Z251,Z251⟩,⟨Z1163,(R (R Z5503 u56 56) u124 124),Z1163,Z1163⟩,⟨Z2060,Z7133,Z2060,Z2060⟩,(R u43 Z3015 43)⟩,⟨⟨(R u107 Z545 107),(R Z4805 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1431,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1431,Z1431⟩,⟨(R u43 Z2249 43),(R (R Z7372 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3436⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4987 u26 26) u56 56) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R (R Z5858 u56 56) u126 126),Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z7566 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4244 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1089 u87 87),(R (R Z5347 u26 26) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1885,(R Z6934 u70 70),Z1885,Z1885⟩,⟨(R Z2836 u87 87),(R Z7836 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),Z4556,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1239,(R Z5537 u87 87),Z1239,Z1239⟩,⟨(R Z2098 u102 102),(R (R Z7301 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z591 u16 16),(R (R Z4833 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1471,(R (R (R (R Z5647 u26 26) u56 56) u90 90) u124 124),Z1471,Z1471⟩,⟨(R u45 Z2309 45),Z7399,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3542⟩,⟨⟨(R Z934 u90 90),(R (R Z5032 u56 56) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6646,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7611 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3765⟩⟩,⟨⟨⟨Z161,(R Z4384 u87 87),Z161,Z161⟩,⟨Z1106,(R Z5399 u56 56),Z1106,Z1106⟩,⟨Z1955,(R Z6973 u70 70),Z1955,Z1955⟩,Z2882⟩,⟨⟨Z386,(R Z4626 u102 102),Z386,Z386⟩,⟨(R Z1279 u26 26),(R (R Z5591 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2196,(R (R Z7324 u16 16) u80 80),Z2196,Z2196⟩,(R u127 Z3252 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4890 u56 56),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,Z5711,Z1514,Z1514⟩,⟨(R u45 Z2330 45),Z7429,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3613⟩,⟨⟨Z991,(R Z5214 u102 102),Z991,Z991⟩,⟨(R Z1676 u80 80),(R (R Z6770 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2605 113),Z7665,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,(R Z5255 u124 124),Z1017,Z1017⟩,⟨(R Z1780 u102 102),Z6843,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2680 u124 124),Z7752,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z192,(R (R Z4445 u26 26) u90 90),Z192,Z192⟩,⟨(R Z1147 u70 70),(R (R (R Z5440 u26 26) u90 90) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2043 u111 111),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2960⟩,⟨⟨(R u78 Z496 78),(R Z4743 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1408,(R (R (R Z5613 u26 26) u56 56) u90 90),Z1408,Z1408⟩,⟨(R u107 Z2234 107),(R (R Z7353 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3382⟩,⟨⟨(R Z747 u16 16),(R Z4968 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1574,(R (R Z5812 u56 56) u126 126),Z1574,Z1574⟩,⟨(R (R Z2484 u80 80) u111 111),Z7492,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,(R (R Z5314 u26 26) u90 90),Z1036,Z1036⟩,⟨Z1853,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1853,Z1853⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7793 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z308,(R (R (R Z4464 u26 26) u90 90) u126 126),Z308,Z308⟩,⟨Z1201,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1201,Z1201⟩,⟨Z2080,(R Z7151 u64 64),Z2080,Z2080⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4813 u26 26) u87 87) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,(R (R Z5632 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u107 Z2269 107),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4995,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1611 127),(R (R Z6245 u16 16) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),Z7570,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4264 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1094 u87 87),Z5352,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1889,(R Z6942 u70 70),Z1889,Z1889⟩,Z2870⟩,⟨⟨(R Z351 u87 87),(R Z4576 u56 56),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1243,(R Z5554 u87 87),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7307 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z605,Z4844,Z605,Z605⟩,⟨Z1484,Z5658,Z1484,Z1484⟩,⟨(R u109 Z2314 109),Z7411,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3555⟩,⟨⟨Z959,(R Z5043 u56 56),Z959,Z959⟩,⟨Z1655,(R Z6710 u64 64),Z1655,Z1655⟩,⟨(R u113 Z2554 113),Z7643,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩,⟨⟨⟨Z173,(R (R Z4412 u87 87) u124 124),Z173,Z173⟩,⟨Z1110,(R Z5408 u56 56),Z1110,Z1110⟩,⟨Z1964,(R Z6992 u70 70),Z1964,Z1964⟩,Z2886⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4640 u102 102) u124 124),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1302 u90 90),(R (R (R Z5595 u26 26) u90 90) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2205,(R (R Z7330 u16 16) u80 80),Z2205,Z2205⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u109 Z657 109),(R (R Z4901 u124 124) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z5723 u126 126),Z1518,Z1518⟩,⟨(R u45 Z2335 45),Z7440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3618⟩,⟨⟨Z995,(R Z5230 u87 87),Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2628,Z7680,Z2628,Z2628⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4044 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,Z5263,Z1021,Z1021⟩,⟨(R u43 Z1802 43),(R Z6862 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2714 113),(R Z7765 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4450 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,(R Z5451 u124 124),Z1154,Z1154⟩,⟨(R Z2048 u111 111),Z7086,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z509 u90 90),(R (R Z4771 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1412,(R (R Z5618 u26 26) u90 90),Z1412,Z1412⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7358 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3399⟩,⟨⟨Z764,(R (R Z4979 u26 26) u90 90),Z764,Z764⟩,⟨Z1580,(R (R Z5830 u102 102) u126 126),Z1580,Z1580⟩,⟨(R u113 Z2506 113),Z7510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4204 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,(R (R Z5338 u87 87) u126 126),Z1041,Z1041⟩,⟨Z1862,(R (R (R Z6925 u16 16) u70 70) u80 80),Z1862,Z1862⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7807 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z321,Z4492,Z321,Z321⟩,⟨Z1206,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1206,Z1206⟩,⟨Z2084,(R (R Z7176 u16 16) u80 80),Z2084,Z2084⟩,(R Z3073 u64 64)⟩,⟨⟨Z565,(R (R Z4824 u87 87) u126 126),Z565,Z565⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z5636 u26 26) u90 90) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z7384 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3467⟩,⟨⟨(R Z905 u26 26),Z5005,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1626,(R (R Z6261 u16 16) u80 80),Z1626,Z1626⟩,⟨Z2522,Z7584,Z2522,Z2522⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4308 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,(R Z5369 u56 56),Z1098,Z1098⟩,⟨(R u45 Z1904 45),(R Z6954 u70 70),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2874⟩,⟨⟨Z356,Z4596,Z356,Z356⟩,⟨Z1247,(R Z5572 u87 87),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7315 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z614 u80 80),Z4854,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1493,(R Z5678 u126 126),Z1493,Z1493⟩,⟨(R u109 Z2322 109),Z7415,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3572⟩,⟨⟨Z982,(R (R Z5195 u26 26) u90 90),Z982,Z982⟩,⟨Z1662,(R Z6726 u70 70),Z1662,Z1662⟩,⟨(R u113 Z2558 113),Z7650,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3810⟩⟩,⟨⟨⟨Z179,(R (R Z4423 u26 26) u90 90),Z179,Z179⟩,⟨Z1114,(R (R Z5415 u124 124) u126 126),Z1114,Z1114⟩,⟨Z1969,(R Z7005 u70 70),Z1969,Z1969⟩,Z2892⟩,⟨⟨Z429,(R Z4684 u124 124),Z429,Z429⟩,⟨Z1360,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R (R Z7334 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u109 Z664 109),(R Z4933 u56 56),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1528,Z5738,Z1528,Z1528⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7452 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3633⟩,⟨⟨Z999,(R (R Z5236 u26 26) u90 90),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6792 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2650 u56 56),(R Z7686 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1026,(R Z5296 u126 126),Z1026,Z1026⟩,⟨(R u107 Z1819 107),(R Z6883 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z7775 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4456 u26 26) u56 56) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1159,(R Z5477 u56 56),Z1159,Z1159⟩,⟨Z2053,Z7110,Z2053,Z2053⟩,Z2999⟩,⟨⟨(R u43 Z525 43),(R Z4797 u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1420,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1420,Z1420⟩,⟨(R u43 Z2245 43),(R (R Z7364 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3418⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z4983 u26 26) u90 90) u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1589,(R (R Z5847 u56 56) u124 124),Z1589,Z1589⟩,⟨(R u113 Z2510 113),(R Z7530 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4224 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,(R (R Z5343 u26 26) u90 90),Z1065,Z1065⟩,⟨Z1876,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1876,Z1876⟩,⟨Z2816,Z7821,Z2816,Z2816⟩⟩,⟨⟨Z333,Z4520,Z333,Z333⟩,⟨Z1215,(R Z5527 u87 87),Z1215,Z1215⟩,⟨Z2094,(R (R Z7295 u16 16) u80 80),Z2094,Z2094⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z4829 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z5641 u26 26) u90 90) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z7390 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩,⟨⟨(R Z930 u90 90),Z5023,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1646 u16 16),Z6354,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2526 49),(R Z7596 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3761⟩⟩,⟨⟨⟨Z152,(R Z4356 u56 56),Z152,Z152⟩,⟨Z1102,(R Z5388 u126 126),Z1102,Z1102⟩,⟨(R Z1939 u102 102),(R Z6963 u70 70),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2878⟩,⟨⟨(R Z377 u16 16),(R Z4608 u56 56),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1253,(R (R Z5587 u26 26) u90 90),Z1253,Z1253⟩,⟨Z2175,(R (R Z7320 u16 16) u80 80),Z2175,Z2175⟩,(R u127 Z3241 127)⟩,⟨⟨Z618,(R Z4874 u126 126),Z618,Z618⟩,⟨Z1500,(R Z5699 u124 124),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z7423,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩,⟨⟨Z986,(R (R Z5209 u26 26) u90 90),Z986,Z986⟩,⟨(R Z1672 u80 80),Z6740,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2591 49),Z7658,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3858⟩⟩,⟨⟨⟨Z184,(R (R Z4430 u26 26) u90 90),Z184,Z184⟩,⟨Z1128,(R (R Z5431 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2020,(R (R Z7033 u64 64) u70 70),Z2020,Z2020⟩,(R u113 Z2928 113)⟩,⟨⟨Z455,(R Z4704 u126 126),Z455,Z455⟩,⟨Z1382,(R (R (R Z5604 u26 26) u56 56) u90 90),Z1382,Z1382⟩,⟨(R u43 Z2223 43),(R (R Z7339 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3321⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4941,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5748 u56 56) u126 126),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨Z2435,Z7464,Z2435,Z2435⟩,Z3649⟩,⟨⟨Z1003,(R (R Z5240 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1748,(R Z6805 u64 64),Z1748,Z1748⟩,⟨Z2661,Z7718,Z2661,Z2661⟩,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26413 ok26413)
