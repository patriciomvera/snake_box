import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s32845 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 116561655005256) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 747685508603494414) (lf 13893197963) (lf 13893197963)) (lf 9150666052578913616040)) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 16174817425) (lf 9150593959243499175976) (lf 16174817425) (lf 16174817425)) (node (lf 1745107) (lf 1098968479770247204) (lf 1745107) (lf 1745107)) (lf 1144046262788341966)) (node (node (lf 9731940489) (lf 1080971123556745246) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184553) (lf 129757338665068) (lf 136902151184553) (lf 136902151184553)) (node (lf 761931) (lf 104464611000356) (lf 761931) (lf 761931)) (lf 13872496543863466033208)) (node (node (lf 8191210140627843104918) (lf 9298059812248247402512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559225) (lf 882793497022201864) (lf 12953559225) (lf 12953559225)) (lf 1990891) (lf 3252619))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 136353267253326) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611405) (lf 134149948997646) (lf 15906611405) (lf 15906611405)) (lf 68726792478797)) (node (node (lf 42332338626571) (lf 1008913528579162128) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094058517) (lf 8855446073854818779212) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406084) (lf 1098971778305130538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1974509)) (node (node (lf 5704425491) (lf 1116999922857476160) (lf 5704425491) (lf 5704425491)) (node (lf 16845889707) (lf 950362887414054962) (lf 16845889707) (lf 16845889707)) (node (lf 1826971) (lf 8707691958588081111082) (lf 1826971) (lf 1826971)) (lf 2056315)) (node (node (lf 352291) (lf 131951999451166) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 8707691939896383438856) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3490065))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 139654620758136) (lf 11611185293) (lf 11611185293)) (node (lf 16040714383) (lf 6936714443421567451156) (lf 16040714383) (lf 16040714383)) (lf 130307900154029)) (node (node (lf 1171471) (lf 13690830883) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 950350790235832332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 1044938478381236284) (lf 1777875) (lf 1777875)) (lf 8389566549)) (node (node (lf 3825393673) (lf 1135030264486920288) (lf 3825393673) (lf 3825393673)) (node (lf 16980091053) (lf 12617244732) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 103366038880306) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347548)) (node (node (lf 10847144904496058220550) (lf 12215222316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 738678309214519308) (lf 15503794375) (lf 15503794375)) (lf 16577847527) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 4228177935) (lf 1144014371514466334) (lf 4228177935) (lf 4228177935)) (node (lf 16174915785) (lf 103364025614356) (lf 16174915785) (lf 16174915785)) (lf 1957999)) (node (node (lf 1187857) (lf 16643981347) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 950360686377500692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 91270471270436) (lf 5973385289) (lf 5973385289)) (lf 8523800691)) (node (node (lf 1269899) (lf 123154966773776) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 6051162634893771505672) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 9003074060844199149628) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9335178535360133824700)) (node (node (lf 31338833158153) (lf 15033876576) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012103) (lf 6936741460621285212172) (lf 15638012103) (lf 15638012103)) (lf 108807751456828358694338600) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 138551887888456) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 882793497424855054) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235)) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 131954281644176) (lf 8265096202707324796972) (lf 131954281644176) (lf 131954281644176)) (node (lf 1744981) (lf 828753601639153702) (lf 1744981) (lf 1744981)) (lf 1657386792662171752)) (node (node (lf 10805715081) (lf 1144021519011135528) (lf 10805715081) (lf 10805715081)) (node (lf 136351858475176) (lf 1826976) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007699) (lf 130852890460196) (lf 1007699) (lf 1007699)) (lf 136905775554793)) (node (node (lf 106113677910161) (lf 9298113855443775946768) (lf 106113677910161) (lf 106113677910161)) (node (lf 869299194305118368) (lf 10738532360) (lf 869299194305118368) (lf 869299194305118368)) (lf 1990819) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 131955623329876) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 801728704534691860) (lf 130305886822541) (lf 130305886822541)) (lf 68727060930637)) (node (node (lf 9887797105876965343236) (lf 10940039198) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852154901) (lf 950340894362599432) (lf 7852154901) (lf 7852154901)) (node (lf 9003002017000365523092) (lf 1044932980823097394) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662515)) (node (node (lf 14228299922) (lf 918844288233209928) (lf 14228299922) (lf 14228299922)) (node (lf 1126004373065187498) (lf 950362887816708152) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 104465013653546) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 1466531) (lf 94569274638376) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 103363220307976) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901) (lf 3424537))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 7822176178857304195102) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104396091565)) (node (node (lf 5301854223) (lf 13825761358) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091735) (lf 950367282910494732) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 12751994942) (lf 1777815) (lf 1777815)) (lf 139104933028069)) (node (node (lf 1261056277933637652) (lf 1135043458626453624) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362592287) (lf 1062965523690389572) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 9002857885863061717048) (lf 16980353229) (lf 16980353229)) (lf 114852565098911132447113276)) (node (node (lf 819747502366670982) (lf 113261241024556) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486430125394151096454) (lf 846764700271607820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15503777959) (lf 3211559))) (node (node (node (lf 2751602697) (lf 3449251) (lf 2751602697) (lf 2751602697)) (node (lf 1360147563424301070) (lf 9371954882630858309662) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 16174915729) (lf 129752305074196) (lf 16174915729) (lf 16174915729)) (lf 7584211023)) (node (node (lf 149534722342920) (lf 16912449571) (lf 149534722342920) (lf 149534722342920)) (node (lf 4362543145) (lf 1062965520469164052) (lf 4362543145) (lf 4362543145)) (node (lf 8120967257) (lf 6789203550022498926628) (lf 8120967257) (lf 8120967257)) (lf 16712130791)) (node (node (lf 10551960982613777399830) (lf 139647641436176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260921) (lf 76974940848136) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101272225) (lf 129755526299716) (lf 15101272225) (lf 15101272225)) (lf 14093884496544902398014)) (node (node (lf 10920724715757726105608) (lf 17047142526) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15638012101) (lf 101164465455116) (lf 15638012101) (lf 15638012101)) (lf 128108608430249) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 123158993305676) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601103884) (lf 91268994875406) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16846282987)) (node (node (lf 13624254603) (lf 10939924496) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1116998272918945856) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1098969579281874982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107241)) (node (node (lf 1812127763) (lf 116561320263764) (lf 1812127763) (lf 1812127763)) (node (lf 12819341483) (lf 1044957720103157796) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 101166210285606) (lf 1007643) (lf 1007643)) (lf 136905641107641)) (node (node (lf 105563922088080) (lf 94568603549726) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630403) (lf 6936723444023752441864) (lf 1630403) (lf 1630403)) (lf 7047258181) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 12684992683) (lf 131956428636256) (lf 12684992683) (lf 12684992683)) (node (lf 12322920488879339946054) (lf 882793497827508244) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 68726792233005)) (node (node (lf 112711552868493) (lf 1490979) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825508373) (lf 950362884595482632) (lf 3825508373) (lf 3825508373)) (node (lf 729111) (lf 855785095008075832) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 1126004372394033306) (lf 14161477688) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810525) (lf 9003074050948594499626) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 125905692598437) (lf 112161460944936) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 9003074032256896827400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003074085041038983332) (lf 3293467))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 9297915704756752678942) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214353) (lf 97866467393556) (lf 13893214353) (lf 13893214353)) (lf 130307497500845)) (node (node (lf 113810124955787) (lf 15033172003) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 14161117196) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 1062977066146562152) (lf 1827015) (lf 1827015)) (lf 9298276040563618513108)) (node (node (lf 1269787) (lf 92368640737296) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 15571083368) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 127555697705016) (lf 1040479) (lf 1040479)) (lf 139104664527069)) (node (node (lf 1035927981061849222) (lf 136350985551916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 1062937482385784844) (lf 57729259986953) (lf 57729259986953)) (lf 62129454227529) (lf 3244331))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611218065) (lf 1116992774421282856) (lf 11611218065) (lf 11611218065)) (node (lf 16175079569) (lf 765702107344224292) (lf 16175079569) (lf 16175079569)) (lf 140203907735783)) (node (node (lf 9731956877) (lf 17046986878) (lf 9731956877) (lf 9731956877)) (node (lf 8120639529) (lf 116009483894820) (lf 8120639529) (lf 8120639529)) (node (lf 991321) (lf 6936804524210208047140) (lf 991321) (lf 991321)) (lf 17114783975)) (node (node (lf 88521357615247) (lf 7822176171160722800656) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028280) (lf 8559955857719852957704) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 130857453863016) (lf 1925349) (lf 1925349)) (lf 140204578824383)) (node (node (lf 11342766217) (lf 116561118134336) (lf 11342766217) (lf 11342766217)) (node (lf 15638012041) (lf 103363488743436) (lf 15638012041) (lf 15638012041)) (lf 136905372803273) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 104463134605326) (lf 130305886871693) (lf 130305886871693)) (lf 15772246187)) (node (node (lf 11476885643) (lf 107214598701072) (lf 11476885643) (lf 11476885643)) (node (lf 3825623077) (lf 1144037462869262432) (lf 3825623077) (lf 3825623077)) (node (lf 134705007206597) (lf 846770199171924010) (lf 134705007206597) (lf 134705007206597)) (lf 16175194345)) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 12684976283) (lf 14966620196) (lf 12684976283) (lf 12684976283)) (node (lf 1810635) (lf 104464745218086) (lf 1810635) (lf 1810635)) (lf 1121531563521802424)) (node (node (lf 1008911880453079184) (lf 112160789856286) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 97865662087176) (lf 55530505183301) (lf 55530505183301)) (lf 7852564549) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 136355548954736) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 1098966279941685268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091627)) (node (node (lf 7527046280383705464964) (lf 12886237248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852236837) (lf 14966390792) (lf 7852236837) (lf 7852236837)) (node (lf 974919) (lf 1098979474886524984) (lf 974919) (lf 974919)) (lf 68727597867093)) (node (node (lf 10671546503) (lf 1117009268907638868) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 1071979319478042684) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 6936804531906789441586) (lf 6241820749) (lf 6241820749)) (lf 2072701)) (node (node (lf 8412490009117514285188) (lf 131952670539816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 720654015100207116) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 7449436199) (lf 7600833264370896437278) (lf 7449436199) (lf 7449436199)) (node (lf 16175079631) (lf 9002839851673342902292) (lf 16175079631) (lf 16175079631)) (lf 8855504637150434525356)) (node (node (lf 927820697673220230) (lf 16107044899) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802505322663) (lf 116009215361044) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 15839002732) (lf 2023575) (lf 2023575)) (lf 1135041812513980628)) (node (node (lf 10671579283) (lf 109960827043856) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117047) (lf 15973638254) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 134152767569976) (lf 2089183) (lf 2089183)) (lf 1139548161054703836)) (node (node (lf 57727112241189) (lf 13423263816) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532526851584983048) (lf 6936714439023520940044) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 66527500509225) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174653585) (lf 7822320299542938452008) (lf 16174653585) (lf 16174653585)) (node (lf 1080987069697327248) (lf 855774099891798052) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 9372026984762366017742)) (node (node (lf 9731956873) (lf 878307491057238046) (lf 9731956873) (lf 9731956873)) (node (lf 8120639529) (lf 122607895838776) (lf 8120639529) (lf 8120639529)) (node (lf 15101272265) (lf 8560136017098110894116) (lf 15101272265) (lf 15101272265)) (lf 66528440295481)) (node (node (lf 105014166282383) (lf 7379562399781945344016) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 747685508200841224) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925351) (lf 134156391448686) (lf 1925351) (lf 1925351)) (lf 1148553160883421374)) (node (node (lf 11342749833) (lf 138551351017536) (lf 11342749833) (lf 11342749833)) (node (lf 13893214411) (lf 129751768203276) (lf 13893214411) (lf 13893214411)) (lf 9150666052579048063144) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 123158724870216) (lf 12416524425) (lf 12416524425)) (node (lf 8634004080183119200394) (lf 765699907113009166) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976939)) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 105564660367504) (lf 9371954888128416448552) (lf 105564660367504) (lf 105564660367504)) (node (lf 1728707) (lf 11007164452) (lf 1728707) (lf 1728707)) (lf 1144045712696983758)) (node (node (lf 10805715085) (lf 1134996726899245086) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897448) (lf 130856850292846) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007709) (lf 127554355527716) (lf 1007709) (lf 1007709)) (lf 113643491687329514818043960)) (node (node (lf 8191210140627843104910) (lf 9298077826646756917264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171361) (lf 1044923083607834632) (lf 106115557171361) (lf 106115557171361)) (lf 1925315) (lf 3293443))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 138552290541646) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832738445) (lf 738678309751390228) (lf 14832738445) (lf 14832738445)) (lf 68726792478765)) (node (node (lf 42332338626565) (lf 1080971122617221136) (lf 42332338626565) (lf 42332338626565)) (node (lf 7852236851) (lf 9298167931624653324364) (lf 7852236851) (lf 7852236851)) (node (lf 8117540287063797563540) (lf 11409817642) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1974505)) (node (node (lf 696341) (lf 1135014321366990912) (lf 696341) (lf 696341)) (node (lf 12013887643) (lf 1062965522482430002) (lf 12013887643) (lf 12013887643)) (node (lf 1728715) (lf 101166478721066) (lf 1728715) (lf 1728715)) (lf 8523849851)) (node (node (lf 1351843) (lf 136350046027806) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 101164197019656) (lf 125908377215173) (lf 125908377215173)) (lf 15638241445) (lf 3522833))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 139654889193596) (lf 15906218149) (lf 15906218149)) (node (lf 113813078204559) (lf 8560027921910960783380) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091621)) (node (node (lf 2080514063) (lf 13691543628) (lf 2080514063) (lf 2080514063)) (node (lf 101717107957911) (lf 950357387305697292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827033) (lf 1062952876890751036) (lf 1827033) (lf 1827033)) (lf 139104933028083)) (node (node (lf 3825377289) (lf 1144037463741677664) (lf 3825377289) (lf 3825377289)) (node (lf 139101174472877) (lf 14966816828) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980386013) (lf 134152364916786) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347516)) (node (node (lf 100616656707719) (lf 105564659515436) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 747685508469276684) (lf 13490512007) (lf 13490512007)) (lf 16040911047) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600039) (lf 8855337962174994251806) (lf 7449600039) (lf 7449600039)) (node (lf 13758963857) (lf 104463537258516) (lf 13758963857) (lf 13758963857)) (lf 69826572574827)) (node (node (lf 9346855575561) (lf 16644333688) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 950362885400789012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 6936741473815424745508) (lf 8120901717) (lf 8120901717)) (lf 8523800679)) (node (node (lf 1302559) (lf 131951059927056) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 6124949611188743929864) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 129754989428796) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139544861982818492)) (node (node (lf 57728185999397) (lf 16107618416) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512009) (lf 8707628891700623392780) (lf 13490512009) (lf 13490512009)) (lf 136905372803303) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601153092) (lf 1071944681774759950) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16846266603)) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 131954281611408) (lf 8855446056262632734764) (lf 131954281611408) (lf 131954281611408)) (node (lf 64327135043605) (lf 846768000148668454) (lf 64327135043605) (lf 64327135043605)) (lf 202317723713644)) (node (node (lf 1187977) (lf 107215270101056) (lf 1187977) (lf 1187977)) (node (lf 1116998273120780456) (lf 950357388916310052) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 679963) (lf 134151425392676) (lf 679963) (lf 679963)) (lf 136905775554745)) (node (node (lf 123705863954577) (lf 9298275985030361579536) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 6936714436824497684488) (lf 565315) (lf 565315)) (lf 8929278100447367282850) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 136353669906516) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 828750302298963988) (lf 130306960629901) (lf 130306960629901)) (lf 68727060930605)) (node (node (lf 9887797121270128132100) (lf 13087522846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094107685) (lf 116009215262728) (lf 4094107685) (lf 4094107685)) (node (lf 778329) (lf 1098976176351641650) (lf 778329) (lf 778329)) (lf 16577880243)) (node (node (lf 116558232961156) (lf 1117002671837872200) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126004373065187482) (lf 1044957721445335096) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1663131) (lf 107763548586026) (lf 1663131) (lf 1663131)) (lf 16980599019)) (node (node (lf 1351717) (lf 12215189544) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 104462731952136) (lf 125907840311429) (lf 125907840311429)) (lf 16443547845) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 8264898036627138740254) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214409) (lf 6789203541226405904404) (lf 13893214409) (lf 13893214409)) (lf 132507057627309)) (node (node (lf 87420906365067) (lf 13826023502) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505339063) (lf 1062965519932293132) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728711) (lf 1044942876427747396) (lf 1728711) (lf 1728711)) (lf 139104933028053)) (node (node (lf 10330573028832359645192) (lf 1144050657881211000) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8523358271) (lf 14161576004) (lf 8523358271) (lf 8523358271)) (node (lf 1135030266232471756) (lf 103366441533496) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 14020088509751603462204)) (node (node (lf 1035927981128999074) (lf 116559775957036) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 855771899526365196) (lf 1646665) (lf 1646665)) (lf 9076870068535266164902) (lf 3326247))) (node (node (node (lf 4899086345) (lf 3473785) (lf 4899086345) (lf 4899086345)) (node (lf 1360147564766511118) (lf 9150666011339979096094) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 16175079625) (lf 130851816718356) (lf 16175079625) (lf 16175079625)) (lf 8523735119)) (node (node (lf 149534722326536) (lf 16912769148) (lf 149534722326536) (lf 149534722326536)) (node (lf 532537) (lf 1098994317488193556) (lf 532537) (lf 532537)) (node (lf 794713) (lf 6936777502612443775012) (lf 794713) (lf 794713)) (lf 16712130743)) (node (node (lf 10551960982613777399822) (lf 819742003263946768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 720654014831771656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764448) (lf 130855037943876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884496544365527102)) (node (node (lf 11342766245) (lf 109964048269376) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 7231970430594467725324) (lf 13490495625) (lf 13490495625)) (lf 136905372803301) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 131955086458956) (lf 15772000427) (lf 15772000427)) (node (lf 13758980293) (lf 7010591488410552565774) (lf 13758980293) (lf 13758980293)) (lf 16040943819)) (node (node (lf 10403045515) (lf 9664225296) (lf 10403045515) (lf 10403045515)) (node (lf 16308920467) (lf 918844287360794696) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 11141382182) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16175194349)) (node (node (lf 10134659219) (lf 123158390030432) (lf 10134659219) (lf 10134659219)) (node (lf 12685041835) (lf 1062965521542905892) (lf 12685041835) (lf 12685041835)) (node (lf 104576584825608356753915930) (lf 8560136018197622521894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136904835801273)) (node (node (lf 123156108132496) (lf 12215107614) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 91268592222216) (lf 1663171) (lf 1663171)) (lf 7047258149) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 136354475212896) (lf 11611234445) (lf 11611234445)) (node (lf 12322848423038629232654) (lf 1044923084413141012) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 110016824881924623630630988)) (node (node (lf 112711552835717) (lf 1491107) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852204069) (lf 1044957718224109576) (lf 7852204069) (lf 7852204069)) (node (lf 680007) (lf 882806692772347960) (lf 680007) (lf 680007)) (lf 68727597867123)) (node (node (lf 253975) (lf 1117004870861127756) (lf 253975) (lf 253975)) (node (lf 1548349) (lf 14966784056) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 129753781469226) (lf 6510321749) (lf 6510321749)) (lf 2089211)) (node (node (lf 125905692565637) (lf 113260972589096) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 129751499767816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 9371702681051725103134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101190345) (lf 6936804515414115024916) (lf 15101190345) (lf 15101190345)) (lf 139104127393965)) (node (node (lf 113810124955783) (lf 15033720928) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841239) (lf 14966423564) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023647) (lf 1099005863165591656) (lf 2023647) (lf 2023647)) (lf 1135043461982863588)) (node (node (lf 2080595987) (lf 94567664025616) (lf 2080595987) (lf 2080595987)) (node (lf 12953575583) (lf 1099008065611399276) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 9003074058645175894072) (lf 778271) (lf 778271)) (lf 139104664527037)) (node (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1071944681640542220) (lf 57729259970569) (lf 57729259970569)) (lf 66528037642313) (lf 3309867))) (node (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174653609) (lf 1144014372185554984) (lf 16174653609) (lf 16174653609)) (node (lf 1080987069697327304) (lf 801730904363253796) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 140203907735759)) (node (node (lf 9731956877) (lf 17047249022) (lf 9731956877) (lf 9731956877)) (node (lf 991289) (lf 122606553661476) (lf 991289) (lf 991289)) (node (lf 15101272277) (lf 8707691955289546227748) (lf 15101272277) (lf 15101272277)) (lf 17114783927)) (node (node (lf 105014166282395) (lf 8264898028930557345808) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223011896) (lf 8707529810309797806088) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 134155988795496) (lf 1990885) (lf 1990885)) (lf 1148555360443678942)) (node (node (lf 15637749927) (lf 123158187999296) (lf 15637749927) (lf 15637749927)) (node (lf 8560262138234951729288) (lf 104463000387596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803241) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 116562057658446) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738501) (lf 127552879132686) (lf 14832738501) (lf 14832738501)) (lf 9224444023324234301610)) (node (node (lf 13624500363) (lf 878307490117713936) (lf 13624500363) (lf 13624500363)) (node (lf 3825623061) (lf 9150503904843137646664) (lf 3825623061) (lf 3825623061)) (node (lf 121510330671253) (lf 882798996190953514) (lf 121510330671253) (lf 121510330671253)) (lf 1974511)) (node (node (lf 7748434236364146507923) (lf 918841539252813888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845873323) (lf 1062965521677123622) (lf 16845873323) (lf 16845873323)) (node (lf 2056413) (lf 127554489745446) (lf 2056413) (lf 2056413)) (lf 9187586568371679461560)) (node (node (lf 123158188531856) (lf 113260301500446) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681079912863791333380) (lf 6936804508817045258248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 138554572243056) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 10738630676) (lf 13893198023) (lf 13893198023)) (lf 132507057873101)) (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852236821) (lf 950340894631034892) (lf 7852236821) (lf 7852236821)) (node (lf 581655) (lf 12349341752) (lf 581655) (lf 581655)) (lf 8389599349)) (node (node (lf 12282224791) (lf 1135023667417153620) (lf 12282224791) (lf 12282224791)) (node (lf 8389107757) (lf 1098994320172548156) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9002839868166017318962) (lf 8389369941) (lf 8389369941)) (lf 68727732019261)) (node (node (lf 1026913085091496068) (lf 136350717116456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 720657313635139596) (lf 5302198343) (lf 5302198343)) (lf 16577798375) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 4228210703) (lf 8855211861385427648542) (lf 4228210703) (lf 4228210703)) (node (lf 15101190289) (lf 101165002326036) (lf 15101190289) (lf 15101190289)) (lf 9298240007368015970476)) (node (node (lf 927828394321764490) (lf 16107462768) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7010591510958326464662) (lf 122606285127700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 15973220462) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1135043461982748884)) (node (node (lf 10671579275) (lf 112159850332176) (lf 10671579275) (lf 10671579275)) (node (lf 140200686117023) (lf 16376291444) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 104466221613116) (lf 1826975) (lf 1826975)) (lf 1139548161054703804)) (node (node (lf 31338833174537) (lf 13691699276) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123534344) (lf 8707601870102859120652) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 108807751488355205487820872) (lf 3375425))) (node (node (node (lf 900812293645844612) (lf 3441021) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953395345) (lf 8265042157312772997160) (lf 12953395345) (lf 12953395345)) (node (lf 1080987069697294480) (lf 882795697656070180) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1144046262788374758)) (node (node (lf 10805715087) (lf 900827138461597726) (lf 10805715087) (lf 10805715087)) (node (lf 106115288719529) (lf 122608164274236) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711950553) (lf 8707709969688055742500) (lf 16711950553) (lf 16711950553)) (lf 66528306077753)) (node (node (lf 105014032031887) (lf 7822320286348798918672) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575609) (lf 765699906710355976) (lf 12953575609) (lf 12953575609)) (lf 1990887) (lf 9408965512754617893054)) (node (node (lf 15637749925) (lf 139650862661696) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 130851279847436) (lf 15772262603) (lf 15772262603)) (lf 8855486620552901755048) (lf 3490121))))) (node (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 131954818023496) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 828750301896310798) (lf 1679437) (lf 1679437)) (lf 7315742763)) (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 131954281644200) (lf 9372062974519473537064) (lf 131954281644200) (lf 131954281644200)) (node (lf 1990867) (lf 765703206855852070) (lf 1990867) (lf 1990867)) (lf 1974385)) (node (node (lf 1187981) (lf 1135014319085289502) (lf 1187981) (lf 1187981)) (node (lf 1116998273120780456) (lf 134155385176180) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761883) (lf 9003074047650059616292) (lf 761883) (lf 761883)) (lf 13872496543862660726840)) (node (node (lf 8191210140627843072142) (lf 9371873810140984098832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953559201) (lf 1062937482117349384) (lf 12953559201) (lf 12953559201)) (lf 1925283) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 139651802185806) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480269) (lf 747685509006147604) (lf 15906480269) (lf 15906480269)) (lf 68727060930661)) (node (node (lf 42334217707533) (lf 1135014318145765392) (lf 42334217707533) (lf 42334217707533)) (node (lf 3422855189) (lf 9150593983432754987092) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406036) (lf 828760198708920370) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577896691)) (node (node (lf 10000416900) (lf 1144021520621748288) (lf 10000416900) (lf 10000416900)) (node (lf 16845791403) (lf 14161428530) (lf 16845791403) (lf 16845791403)) (node (lf 2056403) (lf 8707709972986590625834) (lf 2056403) (lf 2056403)) (lf 8523833459)) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 8560136001704948105224) (lf 117111478853765) (lf 117111478853765)) (lf 16443613413) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 819747501761691678) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717199) (lf 9002749779680795328532) (lf 131405532717199) (lf 131405532717199)) (lf 132507057823949)) (node (node (lf 43432789811215) (lf 13690830915) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669491) (lf 950363984375562252) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777863) (lf 1098981673909780540) (lf 1777863) (lf 1777863)) (lf 136905641320661)) (node (node (lf 1261038683465875464) (lf 1117024662070427760) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 138551351550124) (lf 1071979319612260414) (lf 138551351550124) (lf 138551351550124)) (node (lf 14832804045) (lf 8560136028093227171896) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675216444)) (node (node (lf 127005875314855) (lf 109962706092076) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 765699906978791436) (lf 15503843527) (lf 15503843527)) (lf 16040911015) (lf 3326245))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 9150485867354883948574) (lf 7449403407) (lf 7449403407)) (node (lf 16175079629) (lf 107762072190996) (lf 16175079629) (lf 16175079629)) (lf 69826572574799)) (node (node (lf 1224988445433233416) (lf 16643981379) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 950367283447365652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729173) (lf 8707628904894762926116) (lf 729173) (lf 729173)) (lf 16712130803)) (node (node (lf 34636696870935) (lf 136349106503696) (lf 34636696870935) (lf 34636696870935)) (node (lf 1144019871287656606) (lf 6789032397843495747592) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 193520556818520) (lf 130854501072956) (lf 193520556818520) (lf 193520556818520)) (lf 2089087)) (node (node (lf 57727112224777) (lf 16644489336) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 93467883945996) (lf 128106595147913) (lf 128106595147913)) (lf 136904835915977) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 113263388508236) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 10738581518) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 15906726091)) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 1080969475229286544) (lf 9150666019036560490540) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 102762974726248130400632900) (lf 1044926383753330726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 202317723713640)) (node (node (lf 1319057) (lf 109964250497096) (lf 1319057) (lf 1319057)) (node (lf 136352328261800) (lf 1004403882979688484) (lf 136352328261800) (lf 136352328261800)) (node (lf 1007691) (lf 93469628776486) (lf 1007691) (lf 1007691)) (lf 136905775456441)) (node (node (lf 123708011454623) (lf 9372062961325334003728) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 8707601867903835865096) (lf 581699) (lf 581699)) (lf 1876069) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 138552693194836) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854107422429315212) (lf 846764700808478740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722466349)) (node (node (lf 95117487743115) (lf 11275624488) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094107669) (lf 1004392885984198664) (lf 4094107669) (lf 4094107669)) (node (lf 729159) (lf 11946688562) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 116558232961156) (lf 1135017070347386952) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126004373065121946) (lf 1062965522885083192) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056347) (lf 8707908131370195288106) (lf 2056347) (lf 2056347)) (lf 2072827)) (node (node (lf 3020234789) (lf 105564391079976) (lf 3020234789) (lf 3020234789)) (node (lf 125908377182341) (lf 107761266884616) (lf 125908377182341) (lf 125908377182341)) (lf 16443547813) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 8855193846986918133790) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101190349) (lf 6936777493816350752788) (lf 15101190349) (lf 15101190349)) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 14228414548) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107859607) (lf 1071979316256817164) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023635) (lf 1062957274937262148) (lf 2023635) (lf 2023635)) (lf 136905641205973)) (node (node (lf 1261056277933637640) (lf 1144052856904466556) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 69823350956063) (lf 1062977069569114216) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 104465953177656) (lf 794719) (lf 794719)) (lf 139105067245805)) (node (node (lf 1035920284480454790) (lf 123156845821996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 882793497290637324) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 1360147564766478350) (lf 9372026940224896368670) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 15101141137) (lf 134150351650836) (lf 15101141137) (lf 15101141137)) (lf 110621361578709332567834702)) (node (node (lf 79724190736521) (lf 16912449603) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120705081) (lf 14161182740) (lf 8120705081) (lf 8120705081)) (node (lf 8120901705) (lf 9002812838871671652388) (lf 8120901705) (lf 8120901705)) (lf 17114783987)) (node (node (lf 10551960982613777367054) (lf 9150296708473952649232) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 8781289765007005958152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 134153572876356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884494345342271550)) (node (node (lf 101716168335525) (lf 112163071557696) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143177) (lf 8707709956493916209164) (lf 15638143177) (lf 15638143177)) (lf 136904835899561) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 136353133035596) (lf 15771984011) (lf 15771984011)) (node (lf 15906480331) (lf 101164599672846) (lf 15906480331) (lf 15906480331)) (lf 16040943787)) (node (node (lf 11476787339) (lf 13087408144) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177395601554) (lf 1135019268498227276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311307415701) (lf 801734202898137130) (lf 119311307415701) (lf 119311307415701)) (lf 16175194349)) (node (node (lf 10403094675) (lf 138551552819324) (lf 10403094675) (lf 10403094675)) (node (lf 12685041819) (lf 1071979317867429924) (lf 12685041819) (lf 12685041819)) (node (lf 1827037) (lf 8781496947082539794470) (lf 1827037) (lf 1827037)) (lf 1121531563521933528)) (node (node (lf 123158188531870) (lf 105563719991326) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 6936741458422261956616) (lf 1613893) (lf 1613893)) (lf 7315693637) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 15906218155) (lf 138553498501216) (lf 15906218155) (lf 15906218155)) (node (lf 12322920488879339945998) (lf 1062937482922655764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 110016824881924623630630956)) (node (node (lf 774698310208405636) (lf 1491011) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852204053) (lf 1062965519663857672) (lf 7852204053) (lf 7852204053)) (node (lf 679959) (lf 1044936279357980728) (lf 679959) (lf 679959)) (lf 8389566579)) (node (node (lf 10671546515) (lf 1135019269370642508) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 950367286131720252) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 130853293113386) (lf 6510321741) (lf 6510321741)) (lf 2056435)) (node (node (lf 774711505958748292) (lf 116559507521576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 130851011411976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 4228210727) (lf 819749700784979998) (lf 4228210727) (lf 4228210727)) (node (lf 16174932169) (lf 8560117993903508357140) (lf 16174932169) (lf 16174932169)) (lf 9298240007368016167116)) (node (node (lf 711647915559436422) (lf 15033172035) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617327796375) (lf 116009215311886) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023623) (lf 15570567272) (lf 2023623) (lf 2023623)) (lf 1135043461982863572)) (node (node (lf 2080595979) (lf 12214992912) (lf 2080595979) (lf 2080595979)) (node (lf 17114341567) (lf 15839420524) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 129754720993336) (lf 1843423) (lf 1843423)) (lf 139104664395965)) (node (node (lf 31338833174565) (lf 139649520484396) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534404) (lf 10738565132) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 66528037642281) (lf 3359023))) (node (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953428113) (lf 7379562412976084877352) (lf 12953428113) (lf 12953428113)) (node (lf 1008919579920498832) (lf 828752502127525924) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 140203773485263)) (node (node (lf 88520417992841) (lf 100066498166814) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362543145) (lf 122607493185586) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 9002839860469435924516) (lf 14564368585) (lf 14564368585)) (lf 16577781943)) (node (node (lf 88521357582479) (lf 9371702673355143708688) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421881) (lf 81372987424776) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876163) (lf 130857722298476) (lf 1876163) (lf 1876163)) (lf 1148555360443547838)) (node (node (lf 128105521160359) (lf 131954281152576) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 136904835670185) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 123159127523406) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 129751902421006) (lf 15906480325) (lf 15906480325)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 900827137522073616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852204083) (lf 9298276015816687157320) (lf 7852204083) (lf 7852204083)) (node (lf 134705007206549) (lf 1044928582776586282) (lf 134705007206549) (lf 134705007206549)) (lf 16175177961)) (node (node (lf 1220629) (lf 954870336271843392) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 14161362986) (lf 12819259563) (lf 12819259563)) (node (lf 1810587) (lf 129753513033766) (lf 1810587) (lf 1810587)) (lf 1121531562716496056)) (node (node (lf 303139) (lf 116558836432926) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 7010591485112017682440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709733) (lf 3440913))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 139654083887216) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197967) (lf 6567779561946705330196) (lf 13893197967) (lf 13893197967)) (lf 139104127639757)) (node (node (lf 918828891447050372) (lf 13423108168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852040213) (lf 116009215295500) (lf 7852040213) (lf 7852040213)) (node (lf 974871) (lf 855787294031331388) (lf 974871) (lf 974871)) (lf 8121131093)) (node (node (lf 12282159239) (lf 1144030864524427348) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 12617146428) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 101167015591986) (lf 8389369933) (lf 8389369933)) (lf 68727329366077)) (node (node (lf 1026915284114751620) (lf 138549740404776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912860231) (lf 6936642381429482881036) (lf 6912860231) (lf 6912860231)) (lf 15638257863) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 7449600043) (lf 9150359766565317345310) (lf 7449600043) (lf 7449600043)) (node (lf 16174932113) (lf 8560136008302017871892) (lf 16174932113) (lf 16174932113)) (lf 9298226494919463764140)) (node (node (lf 927828394321764486) (lf 16107044931) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9076653869361651925158) (lf 950349691261059092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 16375873652) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 1302683) (lf 113259361976336) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 16376389748) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 107764756545596) (lf 1843297) (lf 1843297)) (lf 1139548161054572732)) (node (node (lf 57728185999399) (lf 13825917006) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123517960) (lf 90169349013516) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 108807751488355205487820840) (lf 3408193))) (node (node (node (lf 900812294115631238) (lf 3473789) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16174817449) (lf 9371846801737359360040) (lf 16174817449) (lf 16174817449)) (node (lf 1080987069563076752) (lf 1044925284241702948) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1080995317913796814)) (node (node (lf 10805715087) (lf 918841536971112478) (lf 10805715087) (lf 10805715087)) (node (lf 136902151184567) (lf 116011631378500) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 9002857874867945439268) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164312)) (node (node (lf 105014031999119) (lf 8265042144118633463824) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691389089) (lf 828750301493657608) (lf 106115691389089) (lf 106115691389089)) (lf 1892547) (lf 3162371)) (node (node (lf 101716168319113) (lf 112163608428616) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 134149814779916) (lf 13758980235) (lf 13758980235)) (lf 9150634525732254580904) (lf 3539273))))) (node (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 136352864600136) (lf 15637749897) (lf 15637749897)) (node (lf 59928551710733) (lf 846764700405825550) (lf 59928551710733) (lf 59928551710733)) (lf 7449960491)) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 131952939434128) (lf 8265060173910305767468) (lf 131952939434128) (lf 131952939434128)) (node (lf 1728659) (lf 801732003874881574) (lf 1728659) (lf 1728659)) (lf 62129856946281)) (node (node (lf 10805715081) (lf 1144021518340046878) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 1728672) (lf 136352328261814) (lf 136352328261814)) (node (lf 680011) (lf 129753378816036) (lf 680011) (lf 680011)) (lf 13872496542763149099064)) (node (node (lf 8191210140077751713934) (lf 9150539902853831098384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526433) (lf 1098966279136378888) (lf 12953526433) (lf 12953526433)) (lf 1990851) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 123159530176596) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 765699907515662356) (lf 130306960629957) (lf 130306960629957)) (lf 62129722662989)) (node (node (lf 9887652990688889487364) (lf 1144021517400522768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852154917) (lf 9298240000213807661152) (lf 7852154917) (lf 7852154917)) (node (lf 9002984002601856041108) (lf 846774597218435122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846332147)) (node (node (lf 116558232961156) (lf 918844280247222307) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295240175770) (lf 14966734898) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 103365502009386) (lf 1728667) (lf 1728667)) (lf 17114833147)) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 8781496930589865377800) (lf 125908377247941) (lf 125908377247941)) (lf 15906676933) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349229) (lf 7379454321087469649950) (lf 15906349229) (lf 15906349229)) (node (lf 131405532684431) (lf 90169885884436) (lf 131405532684431) (lf 131405532684431)) (lf 139104396091597)) (node (node (lf 5301739535) (lf 13691805772) (lf 5301739535) (lf 5301739535)) (node (lf 105015777091751) (lf 1004407179904008204) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 12617777212) (lf 2023641) (lf 2023641)) (lf 139104664576213)) (node (node (lf 1261056275651919880) (lf 1144046259834699888) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 14161526846) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 8707709980683172020280) (lf 16980353237) (lf 16980353237)) (lf 14020088513050138345532)) (node (node (lf 127005875298439) (lf 112161729380396) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503777927) (lf 828750301762093068) (lf 15503777927) (lf 15503777927)) (lf 16577781927) (lf 3162407))) (node (node (node (lf 2751537159) (lf 3424633) (lf 2751537159) (lf 2751537159)) (node (lf 7449600015) (lf 9371864810638310735902) (lf 7449600015) (lf 7449600015)) (node (lf 15101173905) (lf 127553281785876) (lf 15101173905) (lf 15101173905)) (lf 8523751535)) (node (node (lf 149534722342924) (lf 16644595832) (lf 149534722342924) (lf 149534722342924)) (node (lf 1515577) (lf 1044951121959649300) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 93469494558756) (lf 6510288969) (lf 6510288969)) (lf 17114800375)) (node (node (lf 10551960965571011592206) (lf 138548129792016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 6936606350433440595976) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 134153036005436) (lf 15101304993) (lf 15101304993)) (lf 14093884496544902529118)) (node (node (lf 57728185999369) (lf 16912924796) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564270277) (lf 97865930522636) (lf 14564270277) (lf 14564270277)) (lf 136904835915945) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 116561923440716) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124504285601153036) (lf 90169483231246) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 15906726059)) (node (node (lf 11476770955) (lf 9663963152) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 1008911881861857344) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1062940782262845478) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 202317723697256)) (node (node (lf 1204243) (lf 112163273752652) (lf 1204243) (lf 1204243)) (node (lf 12819341491) (lf 950362886474530852) (lf 12819341491) (lf 12819341491)) (node (lf 614427) (lf 6936804525309719674918) (lf 614427) (lf 614427)) (lf 136905641238713)) (node (node (lf 123708011454609) (lf 92369580261406) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (lf 7315726437) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 855771900063236116) (lf 1695823) (lf 1695823)) (lf 68726792429645)) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852236857) (lf 1004403881100640264) (lf 7852236857) (lf 7852236857)) (node (lf 974937) (lf 846777895753318456) (lf 974937) (lf 974937)) (lf 9224480056519836713138)) (node (node (lf 14228299908) (lf 1144024269602144328) (lf 14228299908) (lf 14228299908)) (node (lf 1126003272882405530) (lf 1098994319904112696) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 9224371956932425629850) (lf 127554758180906) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816755)) (node (node (lf 88255274378863047984037892) (lf 109962437656616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 127552476479496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 9150341752166807830558) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174932173) (lf 9002812830075578630164) (lf 16174932173) (lf 16174932173)) (lf 139104127590573)) (node (node (lf 113810124972175) (lf 14228676692) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669479) (lf 1098994316951322636) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 13154648132) (lf 1728663) (lf 1728663)) (lf 139104664461525)) (node (node (lf 1261056277933621256) (lf 86871082516496) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341855) (lf 15570985064) (lf 8523341855) (lf 8523341855)) (node (lf 778319) (lf 107764488110136) (lf 778319) (lf 778319)) (lf 139105067180221)) (node (node (lf 8486322021408760414342) (lf 131952938975276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 1044923083876270092) (lf 40136939708425) (lf 40136939708425)) (lf 62129454243881) (lf 3162411))) (node (node (node (lf 4899282953) (lf 3539321) (lf 4899282953) (lf 4899282953)) (node (lf 12953428137) (lf 9372062969021915398174) (lf 12953428137) (lf 12953428137)) (node (lf 16174882961) (lf 747687708834709540) (lf 16174882961) (lf 16174882961)) (lf 140203907735787)) (node (node (lf 88520417992845) (lf 16913031292) (lf 88520417992845) (lf 88520417992845)) (node (lf 466985) (lf 14966489108) (lf 466985) (lf 466985)) (node (lf 729161) (lf 97867541135396) (lf 729161) (lf 729161)) (lf 16577880247)) (node (node (lf 86441664369572064459407374) (lf 7084306408210998558736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 720657313366704136) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 129757942218856) (lf 1892581) (lf 1892581)) (lf 115457101795695841518534718)) (node (node (lf 12416524455) (lf 113262583201856) (lf 12416524455) (lf 12416524455)) (node (lf 14564270217) (lf 9002857861673805905932) (lf 14564270217) (lf 14564270217)) (lf 128108474212521) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 1053936882281627786) (lf 138552156323916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 103363622961166) (lf 130305886871749) (lf 130305886871749)) (lf 16846250155)) (node (node (lf 13624270987) (lf 878288798419763216) (lf 13624270987) (lf 13624270987)) (node (lf 4094107699) (lf 1117015865104990304) (lf 4094107699) (lf 4094107699)) (node (lf 134704738771093) (lf 828755800662409258) (lf 134704738771093) (lf 134704738771093)) (lf 16175194345)) (node (node (lf 12013707411) (lf 139651064447102) (lf 12013707411) (lf 12013707411)) (node (lf 16845873331) (lf 14161313828) (lf 16845873331) (lf 16845873331)) (node (lf 1810643) (lf 103365233573926) (lf 1810643) (lf 1810643)) (lf 1121531563521933496)) (node (node (lf 1008911880453079184) (lf 109961766567966) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 93467615510536) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 139653010145376) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920488879339913230) (lf 1071944682177413140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 110016382146554406048989228)) (node (node (lf 918813498284261508) (lf 1597622) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4093943829) (lf 14161084424) (lf 4093943829) (lf 4093943829)) (node (lf 778263) (lf 1062950677867495480) (lf 778263) (lf 778263)) (lf 7852679253)) (node (node (lf 12282159251) (lf 1144026468625399884) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 1062965523153518652) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 134151828045866) (lf 8389402717) (lf 8389402717)) (lf 2056427)) (node (node (lf 1026915284316102818) (lf 123156577386536) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 134149546344456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927719) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (node (lf 2886000655) (lf 7527046288075924013086) (lf 2886000655) (lf 2886000655)) (node (lf 13893181585) (lf 8707691946493453205524) (lf 13893181585) (lf 13893181585)) (lf 9298240007368016167084)) (node (node (lf 7600770206283894702214) (lf 15033983072) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642742935) (lf 14161133582) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1099008062188847212) (lf 1630359) (lf 1630359)) (lf 1117027414004498644)) (node (node (lf 1270031589404983306) (lf 105562780467216) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691372703) (lf 15839518828) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 130854232637496) (lf 1827023) (lf 1827023)) (lf 139104127525053)) (node (node (lf 22542605918217) (lf 12886392896) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 6272631652368769122316) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 62129453998121) (lf 3522863))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174817453) (lf 9150449844055423057960) (lf 16174817453) (lf 16174817453)) (node (lf 1080977173958426768) (lf 846766900637040676) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 140203773452495)) (node (node (lf 9731956873) (lf 107214598815774) (lf 9731956873) (lf 9731956873)) (node (lf 8120705081) (lf 116010826072120) (lf 8120705081) (lf 8120705081)) (node (lf 16711885013) (lf 101166076067876) (lf 16711885013) (lf 16711885013)) (lf 2039929)) (node (node (lf 105014166282391) (lf 9150359758868735950864) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575613) (lf 738678308946083848) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 134156257230956) (lf 1876131) (lf 1876131)) (lf 1148555359906676926)) (node (node (lf 12416524453) (lf 136352327729216) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 127552744914956) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063176) (lf 3424585)))) (node (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 131955220676686) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758931085) (lf 130851414065166) (lf 13758931085) (lf 13758931085)) (lf 62129722712141)) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 4094058533) (lf 9150539935839179931724) (lf 4094058533) (lf 4094058533)) (node (lf 134704470204565) (lf 1062942981286101034) (lf 134704470204565) (lf 134704470204565)) (lf 16175177961)) (node (node (lf 172051) (lf 1080971125838446656) (lf 172051) (lf 172051)) (node (lf 12819194011) (lf 14966669354) (lf 12819194011) (lf 12819194011)) (node (lf 2056415) (lf 97867943788586) (lf 2056415) (lf 2056415)) (lf 1121530463204868280)) (node (node (lf 319523) (lf 123155906297886) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 8560117987306438590472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (node (lf 16040714439) (lf 6789140490831622602772) (lf 16040714439) (lf 16040714439)) (lf 139104127639725)) (node (node (lf 918828891648401540) (lf 13423370312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015777091763) (lf 950349690724188172) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038938879508502) (lf 882808891795603516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389566565)) (node (node (lf 819742003734659206) (lf 1144030866671910996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980123837) (lf 14161510460) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 9002857882564526833714) (lf 15101305045) (lf 15101305045)) (lf 68726792364093)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 81373255860236) (lf 13893181639) (lf 13893181639)) (lf 15638257831) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 7449436175) (lf 1008906382693105694) (lf 7449436175) (lf 7449436175)) (node (lf 15101173961) (lf 9002857866071852417044) (lf 15101173961) (lf 15101173961)) (lf 9298240007367613317292)) (node (node (lf 927828394254614662) (lf 16107724912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925142) (lf 950357387842568212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 6936723459416915230756) (lf 6510288981) (lf 6510288981)) (lf 8523817079)) (node (node (lf 1269907) (lf 116557896908816) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 720652915320127496) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 127555966140476) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548160517701820)) (node (node (lf 57727112241161) (lf 14228570196) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512069) (lf 91268860657676) (lf 13490512069) (lf 13490512069)) (lf 108807456308923179341512744) (lf 3440961))) (node (node (node (lf 900812294115631236) (lf 3506557) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174620817) (lf 9371900844932887904296) (lf 16174620817) (lf 16174620817)) (node (lf 696403) (lf 1062939682751217700) (lf 696403) (lf 696403)) (lf 1144046262788374734)) (node (node (lf 1187983) (lf 954870333990141982) (lf 1187983) (lf 1187983)) (node (lf 136901614297257) (lf 129756533358700) (lf 136901614297257) (lf 136901614297257)) (node (lf 778333) (lf 103365099356196) (lf 778333) (lf 778333)) (lf 13872496543863466164280)) (node (node (lf 8191075032088930599054) (lf 9150485859658302554128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575585) (lf 846764700003172360) (lf 12953575585) (lf 12953575585)) (lf 1892515) (lf 3227907)) (node (node (lf 128105521160357) (lf 113263120072776) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772278987) (lf 738678309348737038) (lf 15772278987) (lf 15772278987)) (lf 9150666052579047833768) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p32845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c63a47e58fce1f92767c889101b216c4064ecd8e4e1dd2765c06b02993b262a18e969d8f1aec3804ec58ed239bc2b14db99b720cb2761c55b06c213fa760c4ed1d7f174c3824ebd8aa20d3c72b4ebb856a051a75cc4850a5d3ade2df85fa9d2f0cfc74b4eb580d6051a759c4c91d013ac631c872b0eb13abe2d181b69d03156c740456189ce1582756c4d309b23a061a984fe894b151c25247b38fb61f8c44188350f6620cc74081689d57199c3464dff890237fa754c55f026620dc0b487bd8fce1ef2753ccaf198a0acc63b4ea58a5a1d72751c2b919dd3a864178e9f90d21ea274ec6291aed3a6e37486e50b1538a671481689d3321e443b87468ff31fe41ed43e187c2136a74bc72d0eb938963ed87e3110620d43d9883302d214142b148819c4a220274ac55906b6060429687749d27110433e4e918e621cbc2c54815890a1cbc35747bb8f7620541b7477b8ab21ccc1b0877a9d1f12042a284a49d1b120425243a187421282745c7e31c6a05aa744c59d0cad3a1e24084a09b2f20d4419407f9b2e052203ec07d000601fa742c5430eb938e62f58e389bc716e42ce8de29d07154c061816c9d0312c42b14e7f8b9a0b9c38e4e7d9086178273dc6e70ab21b0c36487270ee639e633786710b1539de2ad83570276060273ac6dd0e39391e2a88e469cbf155472f415b82b6032c0bf47a785d61e9a722c4e508fe3912739c833102b20d43f147a788fe1394099812302921e943d3888310f21ecc40a81690a0a1242733c5331ccd39c627e85f10e3939be4158e6d91062202735c72d1cd31524323875e9ccf048c7244e6582ba156c27f832b026a04ec14a4e6390563622730c35d027613fa72fc4f70a7e15aa72ec7691cb722044418e598fb60db272bc6670ed539561a685531c8f14dc7108e4710ee12bc43c882d0ac538f62aa8e3c9ca736743a24e5190f221da727cda10921393640d883510fe1d12725c3dd0feb205443c87f4902f21a440b4e4988fe137c2488da11b11391e2a887231c421da443b88791109391624881491c87205443c87a69c831ccc3738e3f8ab20d543ba4e3d89f638c271dc5b90ee536766ce88769c731b9c2ac85e30b161cc433787729c6f1b0c364858a9c6b20d43dd4e338dd61c62718c5430ad538be26c87189c5b1c04715c833106a21b2714c36d1c4f1ecc712c8830fb5388e2ac86e70ee9388639187449c3f13dc38c4e1d87760f5a0d7c031035d386e2a283a10945172617b84f10299171e2e485c709b5386630a867a9c2f1ccc70ac6f30ee91c7e0d285c90e3d384e2c2857900aa0732708c03b0179383e43687ad906a1eb2706c59d0bf1382e2ce86589aff03c405a425184a235fa05fc5a50eb902ee05d8005017d382627e84da9c0f1a7c2ce85bf03e617e2702c60904a5380e2df81f3109d380606a805909b537fe29f84a49bfb025410b4dfb871610241cf4d7f807602f46bf83449bf306a435482948fdf20a43f74df78f8e1efa6fac419085614ba6f9c753068937c608b8def807604926f6c37b051537a63438de89bd7021c0554de98c0618d26f3c4f509b53796021849f0259378e34885fa8e3f01840e747178e2e131c38f4de18c12195a6efc16102be007a3c9c8730f2537762a4875c9bb7160433d477d8efa00026ecc15f0655185e30b852e9aff1d5c3a7808c876f0e3c21483b68f5f0e2c2cc848b073d109e0d18d7e882f109c20b852e8f1305343b1c7890f5d1d6e3ad851b0ec5375e1c783b69bab018426d4dd3834600f412581b4909f016c0e647858f0a213a3e3c8710f8d197e04384090cbe083a6e8c1a3008a16bc0dd44478722017422385c30791373e32a8dcd8c16183429741c78b16007c0e3858b003e1bd409e82e29b97068c2d686a9037a001c14a4dc183d6068c6e481b90ade15c46e04dc9800600140e68579042d371e30782168f231f3c3c84dc5871e01142d783b29b870e3c02285af07691f3e43887ce9b83073400682169b7f1324171479790521e5a6dec7950fdb21843f64dbb834601142d781b8907b212c3e0c8610f811e063c0883d0ad936e604a88498c2a085a32fc6370f9e21c4424465b8cb615c432f4db78f3636d644187b281bb169c3ac40db81b6003406e498b8d521b5a4c3c9870d82262a62ecdb51ae5310e62e8c43057633e262ec2b9057a31726dacd770d0e35e26d9c09b0a5d29961b88a6390ce21a43ef46018c02291c53285d514c536c642d87f88c03180452785d3149918062eb85d914d517fe300856f0bfd36be2aa848109e6136a6d6c55509f615aa6d5c08f046602d2563c6150cf92b165628ac709b536a630b82169b4f12dc33c4da5865e368e39b87350b15184e6c881870c23056c00f44b78c26184429744b5896e12d425885330ac2123c6d0c82d1b3f21e440a4d9d90f220b2200c4010891203e0d181a504151e1e3c3880e9b3712f425b87689b331ccc3bb46818e5a1d8233fc6810af219fa6cbc7b311061e926cac7691b271eec41a888a865318642974327865214b41934d91826a05640c34d8f8b3e17da6c6c63d0c9a162a6c5c63f0c9e162a27fc15d030112ae23f84ab09fe12426c4c54d09be14cc2b14a9185d62a426c3c54d09d615926c2c5351b0715342afc4eb0abd023604680910a5d36062c285711aff01040de4d7d822e0a526bdc19d035d) (ReplayFast.packedGroup 6 0x3e447cb83950d6212a27cacf9502993e6e02285af03793e5674f8f949c5738ac2b24f9989720f527cbc5d30e0d3e5641785649f2720ac2b24f919e96209c2e983d509721c127c7c7270ee53d9e7b387729f1b0fdc2184f8b89aa1c6a7c4ce871f0f010c1d94f858cce1d9a7c1ce43091d3de620a852e9ebf19942184e498e463af2712c6eb0e3537ee1dd80c910a137a629f856a9b933a7c4178d82910700d401c84a290f304f443bc05709b521ce1d38e8690e319a43454869826e007a433c62910c3102c218885b900e1ffa428c54f1ef10e8e24083a28cbf165432f48478a6e21da2a6c54d1c491ece2a687b28c27156c309483f8a6639223d3c5530f4d20ee15d8f5e835f166c0d748398b1e37a241ac5951bf520a60d38dc882d7154c0b545658a9a1592107c1a1041d0e6e1c5839a873b0e2c1ce439f87160e7a249c47f092510ce2a78432892311fc248448d88fe12323b4c5510ed105be2a9816e82cf154c0b3416d8aa605b23b5c5510ed51d9e2a887668edf15443b744398a9e10e221bc54f086d10c62a78430886b153c21a477f906a1dfa3d0c8350f411fee41a87fa80032184000482190e620823f5c8730fd5200e42d88028f3f216c3cf44bf90d212fa3e6c8690f99209e43488668f6321e43d8480190f22002289c8830a251f5644187d48fb31f6442347f18fb21fc20abc82902ad1e36414878c8adb21c42b6477d90e21df2412c87110a115b641c856c904720fc2b64821907615b2289c8250a251ec64138512897f208425f477f904612fa0abc7b102ad00063bf8000838316d40cfc19f038115862a6856082d3154c0b44f0f8d5204641618294874313d42a283a08edb15443b64e3b8a8e3c3a718c5591c751ebe2ac8e30805f00bc3d74dfd834e37f2427c1a5109d3e062d6898a9eff17145634da9834e36a26ccc5591b3110062ab8400837b068c0de41bb834606ea1d7c38f075d0ed61c783b48d5f1214357411b890e046a0dbc1a3036d06e60d181b8836b068c0da41cf834a073a0e8c1a503a115ae2aa856a839b06940e641cb834a072a0e4c1a5039112a624084a88947120425144a78902129a201c39308050ec61c783b087670e3c1d943c987220f2210bc1a7042d11262ab84488ee715643b947778ab21dda14ac1a9052935f60d48d7c830b156c0c2417f8ab605fa27fc55b09fd06062ad81808307156c0c147758ab21dd23bcc5590ef13bfe1ae8efe9efb1c9c7114eed86b23bb2701c1a51c0537061178dc09b23156c6c841878ab6061a7bdc3c109b53de60b3850f08653dde3148cd89eeb18a41fb840a9ee7003c0954f7189d6157e2a6814d1d42157a7b7c4fd0be21c527b6ced70e013dae01980748213042403e4f698a6e1c8c36f88769e1f12043678f0e9c771bc471d4f678d9e1b1c73c4f658e4e385279ec1231e793d8e31c8ed49ec3155c1df84da9ebf0ad415e8cf082b7156c0ad4f5d86ba04ec16f4f5b88fe1b042484f5989760f6a797c68d0fef3cbc3fb480590fe20d44024f378fce21fa419c5a30bf51ea62a6855f106620bc41a886910da1ea479b47f990b612e43fc40cb8196033400f4f3789e20be403785d91e6d158e2a6856290ef13a443b4f5785ba1d127aac14d1c1e1c1243bc8770e893cfe2a98f3e9d5f068c7574f5391020dc27a8c7db06dd3d3e39587290b153d362ea86df0e093d2e43487f69e93190c7a44f379e6e05327a4c6390b153d1e2aa8e309e8b38ac3824e578aa2395a7a1c48709b538562ad83631c29128640387f2891f11fc24743a389420e841d186589e833c741b94f3f826605a279ec6bd1c893cee2aa856b1e7311c40c84ee78aa63b9a79bc4bd0e093cd63048ed49e67201c3cd4f3190ce3cbe43488569e5b0474252c4f709491a4634887149e571b9c38c46918d220c3c3ad4783800220a43c14ea98aa63aa2424c1a710913ca609981489e4f01a40a6481b83ce2e3a3f3c83510351e8e3f387a29e4b051474f879c9e4714bc26d843d012e017406c48079106201a790c03500e93c7e01980b49b8f154436f8f1e829f069c6e34145829e12c40a24f1f8cce1a343b68e399cda214a40ac715102a38e278ec1491e373a7c3ef44a5890212921d0c4810741386e2408e1a9e330eec1ed4f17906e3c563f2837290b3216c42c4e2f899238ba789c6e90bc61c52788c5490eb13ba62ac8ee914a93c3e1d184a09b731bcc6dc877a9e1b0d7477f8e611e1703f40cd4f0986960dc2252c6cb09493c1e2a4875e8faf1f9c3eb4e298aa638a243bc70105bb0b7443b4e8b8aa6030c745836e9e0b39443ee4db98e660d7c0ae8db91dfd36562a88d949de313c47784f0385e61c02770cee10e0139762a88e5c9e031ac43ae4e1786b2156470b4eff8ab604ec0ae81869dfb174c1ed4efb87f214ba77cc52b08593bde2ac8ee89deb1b1c2c54ef38e020aec0a44e2d89d2362435e8e2c9d8b153429b87231d893bc60a48e0f0e013bbe1a885551c2d0b7643c886485b70b6c26c82dc9b2b36540b44eed8de63b362ac8ecc9dd7146c28e832a9dd30d7c70b4ee782d2389e71383709dcb110406d4ee391020dba730c55b1cc13b866cf88649dbf0bb476ec6bd0e013b6e23f839709193b6643287009c9f11fc2998d890d7a393a76bce6d10c5207e441881f097d3b5637686f10b153b4e73983709da3)) (q (ReplayFast.packedGroup 6 0x1ac81b50c58a06158a859ce6f0ac542c629c849087c30fb41f045bd8b7a16ec26d50ab89d62a923fac59f0fe93a8e85590b11d463502858c2a3054e33fa855cd0b2156359a857d0b3215e0a8c85850c38b52093c0de50b3998a42cc65550c18d7a14e481d50bf96ae1cf45ae448f872e123a79bcf371c4142f616e8e209edb1aec3918f6d0ed142ee8338700a17313c44138e9f0e0a12f40a446ab8d5635f285bc6a91af936a61958da9064d42d60028216a1670a7c64050b1857231ca857cca7054e31da11ec23d029d42b628285031b2942ae14f8d42a153084c2c550a789f215aa852c3d3199d428e2a6836ca1430bf43758e70825f01a40a24129825e001c094509f8d421d6a84ec1451d3e20bc2b1509b8d721c0284cc28103253e9e36f834f1f4d40f614886d89ffb001403b4f9f89f63dc617e8e32951300f405a47f58b3a1d6a25ac9c3151212d40c7818d12a626444e789cb026613943fa854308d62714035872d067e3a5c73486b1138e048c29c8f9e8feb2644099895313a61fd44e889c11dde3ff44ea47f593a614ec27284fb08ca271c4e082fd0dd639c438c871d138a1ac42e6806b072e1fd225aca89138640f44e789cb139a270477689d5096a274436f82f31c5912d64e089cb139a0bf43758e71138a14cc396833f1cd209f44e382811352048c1cb895300d20bbc25a8f709e4f0be47935097811e085a7b5c0551ed541ee34f87169d0704cc7415023872614ba781c6bb1e050f361e687029fff01b40744f4d906e1e8c0744e4b869e3a0a544c9c3151206344c889cb02663d3472589d113823bb47ff89d49c9713940c689910266063c4a984fb13820bf437587190e3a1ac42e6812320f627140358e4b028e271c3d2844d1b6a201c81189c8a0f7139422f85f5138e26a429c907a9e9b270c54489cb031a26440c7895313a627047a689d1212a3bbc4ea509582663ff639186df1fe53d364e9853b09f60bf437587190e3a1ac42e68ffd1e9a27127fec4e5026601ac3fa8397138e113481889c89e9b274c34285f508be26a432d89c700d218a41f88bb2951327347a689c11512272c2998563106e1e8c4e2909501c201ac0c98ffd1dfd425608689528e6313640c3472f8eea1de4795871d0e621cbc2dc859f0b153d367a684fd1396273480889d0a127186410b50838c32026c10b4269841a19841344f4d9e9a27327ffc6df1ffd3d364e1903d1e9a2a244e585331b1220b46cf89cb1382420c0918490a107272c35886bd2105424601e81bca11b1b7c3804f4d951242347a689cca11f169436b4f4d93963624417882705ce270417d82fd135227547a689d0a11b3bb44e0503d939640f44e9482390461fbc1cd508b8e660caa844c06921020be443690878f5a0532842ce6d1c91420e71989d0a1030be42ea8706a09703148258434a0ff17d438e4f858e463e1281eca89139a40f46c4507d8c52271a544c4e509d62a2283dc0691f3d41e63f887c4a0ef19dc33a858aa0eb169c1d94f0186663c02837c7730eea19841a3906f086d41ce1e484daa0e303147ef4fcf891a3f3c208506f90221ef40b5506d897e221a826d04d02cd41ae2d583aea0d30ff4216506790da41966cb8562a0c7022c05a5061904e3d2c7cc4f638c863d8a82fc3bb1f193f2629984df072e3f2282ec6fb196d408e1dd9022a0b7031c21950598e4e415e3738772a0ab0a4435750538bda162a36dc3bb0db541462d78dd6a09f2034418504d897610ca825c50f02cd41261df8478a08f39b440387230cca1d9c25c8436a08b182432c4de989e637a2821c3950d623a1a820c5411b5940fe1b18180a07b20b46cf8f5a9c970e5c29c8e4b091d40ee77084909ff73fec444503988623b3c3b35037826603140a390359d3e3faa819c4d9030140c61dd80c5205e3faa7cfcf9f092140be7a583daa05b048c7cf8f5b8a76048c7ad502b89760532814c5290859409e2fa85ed076540963968758a0131c8c36f9008a0470314428502186c2406a80fc077203b003c092501b8e661dd280cc7750ee60d1c330816d086a405e40687b8a02b048c72250138e5a14ba808c4eb1c9f048c727500f8e461d9a806c2f30292402e25e8700a01319943b35007807602d2802ce430289400e2868766a00314443b44fff85e61af40918ef09ffb03040744ffb901a10d27fcc7231fef1b7c3b34ff5864a14ba7f9c0c3069e05b46c987689fe3005409247f587ba1fd42464fef812a21227f6c4bf1fd71edc40588509fd312ec1eb4fe78dbe1da27f2c66b0ed9111625b844508053f8e204868a9fc31b7c7624fdf877610ca7eec03907613f6e2d286569fb30fec2974869827a21a27ebc88b1fab38d40b64fd382ba061a6d0cda109193f463a7852e9f9f200c40c4fcd818210d27e5c4371d9e1daa7e4c48f1b3e20b42b14fc78cd23f1621886890f0f1e1c42e4fc387763bf27e0c135003d3efe36f8fbd8e461da27ddc15d02fd3ee6314868a9f6f0e5c6184f8b9f160fca7dac5ab07653ece1dd84368db719a421b46d58db615cc36a4ed989ca1ae429d84911c8a367c25e8ed89f63143c2194faf8b2635ea08dc13502353eb625b867c9f573bfc0ca4fa98e4e1dda3c1c78310453e9e79f8e3511163e96333876c9f471bcc3ba4fa18b420eca7cfce43028d3e667cc86fc9f3b18a43444f91904e) (ReplayFast.packedGroup 6 0x1540e451bf80aa46f62df81cca17f42fc5a14a4594e60d3c5224473879611ca8ddd1810ed546e60e680130b1546de0f88055236b17140e651b3809a067a8d8c0e101b546be2ab85590cfd46b62d985dea357038405b51a98fb21f2a8d3c6850cfd46962e2884ea3470ab41588cfca34313f403d519f805a0e6c6de80a8a33b009c6bd519b8c1e08d46fe51998b2e465c41e8636a21316cc2c99109232d3a4e30485c50d263a4a8cbc02b1af546561f58dc49897465462582b719d14656150829f187d44ee335876a85a700cc076913a823304641698294a327182432a51919876320c1588cbaa31f13dc2a386cb1d0d0ee61dc866108913e2e27e8f8a9f9f13847e7518d8b3a169438a518b89ce44ba8c4c4e70ac9461e27685d320c1461633291810ece12bc25c85632307413c21851819112222c4068d97086212b42b1517f8bda1c6a8bec60f0b5208ec32c517b8baa174c53d5115847200f405e508f91be174c45f4ce58dbe4452178cecd0dda3df419f908f0eb6339417885750e4e1d7c2a386d6a2f31a5432c508fa11e339417885490b0615d419f87270eee1a5432c914b846a4462847cce505e2160c19f8f7d2296423a899c4e9226615928bbc859106144ce8998830a2eb151c2a48dd6a2d70f2c2fb4ce5834e0cfc0d4832697c7169c2d5875a97c328142ea89ae8e0726e42e989ae85e30cfc76686f10dda1b743938f7d1dda2f845f18ce51b1609bc3af875b0d6245ac4d585430a6227944f082f10e0545ae7be8eed135644c42ea89e4a2633bb44f14f358a9219343af4b83970632340eb8c7c99cb339419f91191e6933965f087271d9a0cfc2b88ce497c71c9c766833f0ae21bb43bb8eed0d2a09dc5f150f5820a02ea879d0f319ce2f941138d26a1e73494110821b17b934968b58cfe99cb1bb477690f32261338e5ea822719052f8e87a875e97c30cfc76687270eee45d476a4bd997c6338c5f0821f17b1338e1128ce297c72fb467d821d1a492f6e5ed8221044e33925edcbe304362f6a8bac6090c2a44643af5153800a454a85dc4e9217545ce0b8809301a945c600c800b017945be775875ea2db16a40dc50678f4620da381c4e920ce1c0a8a5d14b1d9945ae5f8821d1a4d45a62d681b6a2cf1fd42fc5165978a086c5e04ce38456338a8b1c03d036945560a583089e6b0cfc76684c70e4e1ddc7be908f0ebe037479a514b898e1c9c2a3914b01bb151c36780dd1d0d452e8aa8019229545861538c6ca2bf33641128ca2a2bb0a6464151558a8e1c9c76a86cf22aa1d628adc4e90baa3d142b1515983f206d28a9c0150259452e263914d22a63b54009914aa2af023488780b4989f455c6278ced056a30f2627c2b30562313a8abcd3b18960af46745155898e446c74385a722a7006c00e8ed4a2a316a40db514f807604b28a6c00900163b528a5c125003e0e3c251514989d2158a8a3c5470c861b3c3ac5145886a450e28085629d231ddc3bc86f11d21450629a8562a27f034c068801ea27b00fc89dc08b016d44e602084a8a26f010402284a2a26b15f42c1867c9ecf15c433e4ebf8ebe3d9c3ae4e2b89d238ac75f513390b21a2a898c3270656058410b512f8a6e158a896c1a9034e0c9a0a4c4f1029144ae2868430a23f13cc29f911d0d5235f488f51298d52449e2d286d2a24b13cc29f911b9d0e446c74651239b161d7a890c15d0325447e36985ab094544767468e87022e446e0218124a233146c28e832ca22f1c8c88ac7011dae1d9a889c5c703a1386e27a8e1aa2231834201510f807600fc251510d8ba635c2065d10301953d9e3938f631ecd032e0658611a20606140c181390c21430e01e90c2a217022c06c4e3f8e6638fa884c5df220b1f643e2510186a605741954e4f82ba060a0a5d101029613c47279104a20f160436b50cda20e433415282a118ed441e6148ca7056e31ca882c2fb13bd3bce2b1882f104e3a7c779510382b204d40c0510186020bec4f250ff8d8220fa87ed079073543ee6fe832c8237056408d50f986a6060a87bc1351d01052e0a582fb13c143d628e8eeb065a43ce14a8015042d43c62a490ef8ca61d7a876c5df00e243ae3c68844a1d31ccc7568774a1cf110423c50e587ee10d286fc2950655435e278900c9de3001c6fc4e458d623bc21bec6490ebd052e17382fb0602435c4f2818d06fa264c2a989df13d2138c35e812320661b7c722814b0a72276422f89da86fb0b9c17d830121ae0e0c1be89e5031a437c4f386bb13be40cc865c1232195438e396832aa1c319943b650df8a86423a86ec0c301cd436e0af8294a11f3b3439386ed0eba423c3af50d98d5a0a527e0c1391f813d7e1fb83bb1ebd435e17d89df0252048c61d50338266264a74ac6df13d126164c2856b098e132474a49858a3a146c1ad903306b61dd22a7c5510a9e261286ac1291875434e35c8ee0a1a30e5c6674ee19dc21232867c5810cb13f3e29c83971f9d4336616829f1845432e29d8e44a06f0eec81b4e4d9c9a1242864c7c10f29431e264856a9ee715ec36b481f80063dca40ec0410ec716b40de43cd8ba6371a0a5c47f079a204c40e8d9f103e1d8c432814b07a21c0a03fc13300fe3cfa255c7290ebd124e0218dd6879f3b5c38243cd88fe12ac24983cf02961e943b1881f10de0f321e7c3cf07a6207c4318702a06f))) (q (q (ReplayFast.packedGroup 6 0x1ccc6d9832d0807186420152c9904e402a963c8551f714b1642a868ea0e30fdc83842c38586136a961c56f0cf937fe2798dfea58312e47c652bf85ee389e0998e26a57b0f4425f52bb8f3603a2948c79b01cd48c608e91dca4470d3c3135043814a2fe2698c6df24391c1e3c9878a87ab209c7a5870720860f523fcc2f709e21b7c1a692908f6b173410547b1a46221923d5cd310ff21eaa259c55307ee0314911816709661ec43da52b9872a1ac48fe4e0f872a102a37fc4f100d6174c0a68e0f0dfd39360918e4ca56f16742fb52b5869e3efa959c6cf0c9e1d82313cdb51cda189a958c80708714abe2e9868ca55b1c9c1be5229819248a2955c80d10313cc637f8f310d114aa601e9252a54f352415b8cf49897312c6788d39054a314a952c5750b0e1b4a93bc56f24ed4a8e2ba857d0bed47de2be83910b060e4c8fb503b89c640ea950c2350cb54a7e58c8aef054a2c9a828c04520a14a763498772a53701ac5c4529980fa2e2294bcbe3075d459e7189166a52b01040dd52938b4a4782948c70110c636d473690011e7d4a3e0348d30a51b010492c528b8baa32d2944c6f50dde362a7f9c1331fe54a1e0e481cb00be171a942c4f31bfe3ed48ee5283839a017c16f528186f633221e1c3c31ac1433e2b990ce882306a414781c6881b10342808410a4830d54920856a9daf3b5c7605279a4f2169c29787370ca93e861f48fa0a4ff16bc213527d822e0caa93dc43d0a5d49e62d3860d0ca949de2bc8654a4eb1cf46b75273898e132416f527188b6100a937c5710b021b4a936c0c5086549ae02880749f470d647d15267a4ce32da934c5710b021b42933cc3502862e12932c2430cb5498e1199256a4c31bcc3bc525f898614ba92ec5a50b4e12a292dc3f70cd646043b652598b5206f292bc08f01711da636f834f0ed14956108832c9edb0d3c7b652538b5a06ea7b6c6df1ed949462d286d0a49f3a7c793524d8e4e1d7a925c557077e3582860c2f3218149261bf8d4ca48f0d546cc5245856e320a6dfc4c71b7d34b61aa83889a43348469652438c620294207500d89d2158c41788271d3e4032824d04907e54906263901a8927169c2494da1872e36842b1523f88920efc23e4db38ab21ccc6d9832c9e7b0bcc79e523d835a320a883c571220d0e8e27a83a28ed32c543b4523b9b923ca291cc3d301d548de288816aa46b21643f05233866e0db471487dd0a2248c672883370d761d127a9c34b1ea63efa917c66924521e1c3454f3da18212f479e522d8dbe199c8e8c34b23a148ae33492290f0e3ee2914c66921c9489e782836ea44b000c00280d49c4f030c1a48e2702d9488e1fb80c502ce488680b8432829304cc36f834d029220866da8e6d1041487e19a8372a43b0d3471485111cb9052617b87db02920db279ec5391e79486e37a83c51b5d052617b84f110c61e9438082bb0291486635d92178c521d0a410c34d0c4f3f9c2888f3e8c3f189c30f88209eab13c417b87049a6313c47aa4d219a421bec69852158722120c26d4be18c5a1a2a381cbe10bb21c0a909ce0d0b3a4712908cbfd054e2f9a2fec5710af217f2907d151036e16b43ac520d8dbe3b82905c051006601e276ec4e31db9482646688cf003d481e45b88b3003d0e66313839908151bfe37f84af0e0d431e3b688f79d9e439247ac8f511ee007a481c903120a007a770c4ed0a720e5c35e8ee0830b060c0c2851d218d481637986ed0529430627881232181123e29c848ea37306948dc51998456466288bc6df222d432e36090caa05b13948164f2789e23c9a840c4f121013e5e2738f969d170d2474551e18c1e47828d1c2b5234543a61b090e8a15713c485550538b56414a7b5c1f11ed544560479114a2b300dc8ac4f2b89f63caa81fc13b207d3d6e2728f5a835f06740d74835805a20d28eec4f323b926160c689849c7713d471d52038cca44ac3b54de78ac220c442c868e9ac312046f34d53877610c2222c52f012e1112430c3f710c1219e1fb853d10cd351e0ae855b0e5a15242974d0580d603a267dc3f71fbd33ce6828cfb055e0ae46794cfb9a8e35841598cfa9a0b354c68282ab1ac1480635e86bb127539363608e4ca3ff22147288740a3fb13cc29f8e869f9f225446788c7117e02947e751fb89c213b449c51f9989e316414c8c44a3ef19ec22451f583f206e28f9c52d0ebd47c6334866b128d47be3b491ed897a05a20d5c1ab17b208a45ed431f863e14ba8f5c72d0ebd47a60fd91cca3cf13dc25151e58246233a8f1c13b05c5478611a865882930bdc0a451df9e321fde3fb868e8c17464c32a860b0ee5477629f84a2a0a7127c1da474b8bce414a397c4fb0dce1cba3a1c7430a061d2a8edc62b0d153f963de888d1fc92c5628185111d510ede01f85a7076d2b365668227162947665ab8b4304522c628ebc1a9034e0cba11ec08f04793dae0808f6aa3ab15e410b51d38a42147c2ac855b06ca0caa8e8c37111021db28e7c54d06e145b601e916ca39b168c01e81b8a3973c5c6c451c9963e08745694365858e0d928e3c5bf03952cae0068216961b16fc16381ca955f08ac5ab4aad955a2c3455781e5165547162bc8658a3871a7c146518587ee1c8c8c24f5582663d52588c5c503952ace02d81c88c6f180c31b4aad955a079c0f08b10955b2acc0f18aaca383) (ReplayFast.packedGroup 6 0xd346c4866b26e942b66c190ad0ac948de6da923726e5405e06293390aca141428084ad02d6405c936537b8962059a91bc0c3246d4de62828d8282cf03140b384349d171444745537783e60a2a856c4b1095e42b299ccd831f6220aa8a1c0c92671214606284e70ac20eec4159143100e21429bac82b23db36d473690c58ed61db428891ec9b370d343ed87e30a9a39b46cb90c51b35379e2eb8de6a6b30cec9ac53739cda36d41a78d9b1c954dc6374871c967320ac6c14acd959a2ce2877c72d21dd25c64b8806b14f14dbe2d286d8a6db0e1c67b536b87260e3c21653698e820abc3a34411852210429b3c7230e8d3aee75d814ca6c70d3c9b15365890e121414a52038eda12e4901534f81924d3a9b1c72322763f5444584b11b2e44ba7ead13b111603247ea53618e461daa9afd04f08654d7625b867aa6b70d3c3338b150ed6222c79fcd971c6a360c2828f3ea6b318ac3a3535789ee3a3a84dc4eb21354d561a7913a9f63201c6da80c502da05ac25d8fb0a6a704cc0b6535189d644ba707c61d1c1d39ce7398564a61713a498552fb962a04cc27486df0c4e4bea92bc03d24ad4d3e1a4816ca69b04cc7794f9185ee3e429a5c2ed25b94d261fe809ca047120c8114f699ed2222a9a3c3370e850fe621683f908f54d166738d07044a2f729a1c4850dad4c1632987609b3b36743a34ec785da3b1a7b4cd970ac93bce17986df09d214dc35d8ef31ed13bee2ab8efa9f2b01ac7ca4e459c360e8408e8e449f2313a42e98565105e4c147c853418fd6210a825c0c520954cfe17c915aa097412c25d8436a67b030c68251438f7236d4406882b228610ca99cc7730eea19841a3932f02d614142878563209e10d2826c5350ac620ac6da880720993ae62c58da31d7141361fb80c520994cbe3dc8db5101a20ac8a253138ebe1d7432186d6a57b14346a9525b8ba6379a85cc3c509b5414e29a925a9ebf4c4c41547698cca27ba382c63d042d154e004801b0249142628484670e0a154c4fa850913e642e44fd86df08c627ac1798e2a8aa711a4284c70509e204cc2a989ed217227ec36f90530ed211b44f5850908b627ba284cf5f0cca0fdc1dd880b2072142425f50538e0a42e44fd89ed20a61da295bce8d095213d46e250b98e0a4c6a836c5a71bad1da64f98d85105639b43b450538e0a11c44fa4fc7822e3726020812c9b1f2c2429748219c624adc6c787588ff3010c82947b78386018a382c2ed265e37243fc8fc70e0a28f43db8a370a8620842338a1890431c1451e8f3d145e13cc95e47b78ba613b42b29011105e28bc85c8547023a3e42382c13309da154c36f834d10421edc43187a50a1614448368704a65f1bdc176932e9b930bb46e4530b90c64c2c436506d8b923f9c1e8906c9b934ce423887f91b924cee0a48a369b934bf41a48dc9019211745124dc9826605b46da882b231101fe03f8f290a0a372299cc6f7265d4cde1dd9189266b20ac4038f8c8bb3176466a52bd87aa1f7c96e5065a0ca1f8a6cac04103691ede17b813309da154c36f8821069a365443187a51e7e142438285c9257a1eda999cb891906075c649533189d21f6c3f1930b9cda365c9854f0186923322773d1770d191fe67738fc70a8611b437b813305ee1cb49978a0b0ff23c04698532f9dee0c1c65d53278d6237fa773cee7264e0bdc1a4813306e21f6c6da816d0192115c50e532d8d8e4152995c123145d3b9e17b81332656360c2828ee6a6570bdc41b87e525b94ca677b89d8a64f0524992c9d91dee282a991c51b0ee94c86332867f19b54c7e1a7816aa63b394490c531b9dee275a98cc5a70b4a3a1a98bc3bb01924bb27e3d2f31f8e27e20b3c8110f7a059a989c80724513f1e989846725e64c4c98c89f508da116c4f6862913d63f1c4f75313a6264c5a98cd31308e24c5e97989f2a6274bcc4fc92f30a6e360c4158e6d13ae4bcc3b49312a62b032487253139dee27ea988c5790cad4c36986886ca61f209c37e530d9b2e4be2980c66904d548ee19d93009c9b14ec7264ea98a6e3aa284dc53724752626271909a93071ae496b4981931226041cb8982a61743147f353099b6e03a2964d2c906d94c1e2ba801ea60b047485c52ed8cd24bb2981cef713b54c063158742a5ff3a643ee52ab872e4aac82f47bb88164ae43a041698f7605a297ec4e9069a1b7c0998821162a4bee41592f11b294be6274912ea5e74bcc974814914854bde3d9836ea5eb07f46e943a7874e47f2979d2e925bd298e531836ca5e314142b151838a1a0eec8c152ef8a6e42ea976c68d0f0e10da773c3491dcd4bae15d8f28a5d30d24919486f9e2a21ba76cc1231db149c62339270a5cf04cc8655233866e1aec176836d0fbe209c80592330a0a38a2805c4b120154b269648e28887f10fc26d4fc787ee0eec2e98fc6a5cb04cc0b352e3869205aa970c53d0e8e14342055231872a48c2964c7df09624b2296fcef713cd4b761a4837087ab174c276882707aa12e476052db8c5228c2969c6730ef14aae95592d2a5b30e5c96952d78a720e5c2e98f98a5ab0cdc90c52d389c614e424652d1a59614ba7bdc6f51ef5488606283f72441495e11c92568ef31bcc1af8778a59f169c1d74f9989da3e62966c3f7077603242195221a44205b27ccc48d1032367c6d888651f3129965328700a597)) (q (ReplayFast.packedGroup 6 0xd348f654779b263af283fc4fd0dd60bfc83f5079a0f206ba9f6c34d27d951d602d80d8a8db51b42475139808a44e2a39cfc109b51036052863108193f2e3358fcaa4870fdc9214d9b8cd6366c6c453f38a1a4fca40ac6e7102951c69988370882f151c24084a50d96463c3ac8043082e41d2a37c1950a1151b6409880720bd51ae373901aa8d3063c6d654679d9e3e32a32c18f1bd1518e40287469feb0574297432386463fd278dcf1b028951861758144a8bf066c663545d806601dc00680b6a8b706347a353a78e464e9aa2cc5470a5d515e2578562a8ab19ac66d54538a92194c9ec5451818e10d2a27c0c3263d5136193832d02be37e2833d0671b05512e1a59052a89301ac07547a18f421f8aa23c4b1225d51162d08714a37714d48dd5443883e44f2a20c4410cfd4e962d69295064e44643548dd1274950fe2d69294a6471b9c9918daca87b06a40d282daa87726fc1a7898f1cc226aa9c8c591272150e60ae873306c20cb2a1bc2050bf550d61a68133244150ce5da8d7107a635aaa18c6df0ed950be33393eda7da4b72a16cd651a4e50ae12c8d16a8534d94297503b8d7a0bcc81d54278baa1a3286bc6bb21ad4bb606392eca5e724049798944953f1b0454f5421a4025082a12c09701b136f66de80aaa8470f4c8cf53118ade4c424c3c9870d7a257aa10c9390d82252276ec6df1db949ee0bd927aa51f175417c928e9ceb17341738e749c1317ec2fc86eb1c11507e6a58cff03aa345a953c0bb0a92023293ad2751ae5459e6b386fb1abd314e39391669077314c41d92a699d30ae4674541d854633b269ccd39053a0acc6754d3999e20a9c69c541b83f63abaa0cc3511af9505e8cd875a85e30d541785255803e377c92a5415a68217826fbc027236637dc6bd53cf83ee4f3aa09c23f22b1504601a8203281f03dc935540d8b2e08ac8cb50f9831a43e27fdc66b018e3fec3b346f989da3d2c74f8f190df23b2a73dc5431cf5502e33287231f72214c960c8071cda4b02a04c2fd0dd60b7aa03cd971b054bee1a792faa80b0d3ca01cd4d1ab60aac1568d01252a318aa00c12918c14ffe1a88388a7fb064c1c453fb83e646f272bc7231cad46ee33583f723754fe61b08f7c9fc313a47f053f7869614dc9fac4eb2717158c41b87e527154fce25c8438a7e303240cb8c0ca7df0d3491953eda3da1f6a9f5cfd90b154fa617b922ca7cf01840e6529d8dce408273dc7270dce4a7473d8758a7cb1b9c9ca500185d20dca6cdc43510551ece3ed8d9b0f6639b42579000a7c7199c8f645bb8eba1c5c38c85bb1e9d4f869b68c82a7bf358c67f821f1a4d39ce17584eb1ce60db29eec54327b719249ecc72d06821d7a7a8c34d23da3d42322c6450b154f5e29f888325094f562ce871690470e2c411497b92f630b466282b5195d25ee4bd8c2b055e30e24bdc2ad057632e24b8c97100de01a44bd53d387d20eba2dec5ff0b3e3c3c35485f90b7a13d436b53d1843219620e7c4c9059a073a9e7c23f036d470e043871f8c0a083a0e7c71f039e017c26d4e0d8d3e38325edc24723852f66006800500f12f5e006800500e91c4e5ec8bdb045a088c5eb43ed8e260fb42ff53cd998e0ddc66453cb8a5a061a765c4ef1d954f261ad82f0a78f05640bf5291818a412c9485005a00a123a9e2c123200a3d6a9e1d3c305620a9469e53c398b60a6462853c198760a9465653bfa772412423e53bda77a4efc62382a119dd4efe15b829f18a14ef667f8c61054a35029ddcba907a635729dcc4fd09f611f21ffc3ff08914ede007801501b14ed62049198a767199421a53b18a6614d450752ef8d764bba9d7c0a5260f3614833d06701cd4b461b0815d2036366426c8fef030d451e0d1930703753f4601b8f598b4606ea77ac487090204b26a4c7571fa134fe2a391471dea1d6269dc04b0046038c038473186c20574399855925a11116222873099fb12c47ac414189de12ec0a083da99db33f46768d3f055634ea67ed3af19fa0a646a453af852e0a7c67a53ad89d2159221ac8071cda10d29d5c4f105ee1c02993c11d264d4ea63399058a74f39b4403866b25834b043b353a58db2479c3694c3f987e0aa467a50738b8e41ca9d1c7271d094e86429885d100e365c6c185650a0212b4218539f8a8e1c9c3ac539d98da35641588d0a822b0454092539b8902121436c539986963e92801c3670a1110d621b84350972400a9bdc6e71b5a146c34d8772a3a319ac8e85379a09620ac9bc937a8edf05b40b584bb097a143c28884391d9e1dba9cbcfb1265e20ac97853958e661dca0f6c2c703d94e4e011858f08124e461e9839a847708ec92c41ed83da0722629cc5318b20ae461f538f8a8e1b2c74b52ab8cc24aaa9c6c337069a4e2e175836ca713183c6fe528385b615ec3779282a5e305b40b584b125e1412e4038db520954cbe3dc932f101a12b421b537b9b061594280937aa02f3ec4415901690e71b3427b8872a2ab45541835387867e39aa82ac6ef20a9123e270848ea41703b490551578902455a844c4f12111418627690609ccb44b4732465f8342197a2f2c5e50e294e161fd861aa7071b2c1d0537d89ee4df29c0c6a90db14dfe4159237869e48da9bec6cb1ee14bae29b84eb105e3a7c4168e510e821d1c9b492eaa6eb0d3c3339374a6e70d3433291eca673) (q (ReplayFast.packedGroup 6 0x1e6c3cf8807106245125e9cf391bd12f2e2a387271d7d2e1e09189ca8efb37343ac419f8c1245e2010d1a9190600846428cce8043067c11291a90432323c010877d190607dca0d8dd3179d1df68d4877d19052e1612b8c6e8efb00840cf822504322dac5e78cb5007a1d8c6698b850efa0a746544b85843200f43b18cd3196a0ad46194b6b8432506a010cc8f033e08948d4821900420f2c1e98b8516d62e1c0fb8dd3036a00dc5af4b8797822ddc1c0810529252e165c28bc116ee041401d80b520c62f645ff825719412e16020941316be04147f880b496d700841e98c8f23522dac611941316dd2dae8d48c8300420f4c647861d170a2daca0982b516f92daea098b8680430084647819f293a089410c8dd316d62f2c1bb8283050a03fc5dc825f0d362f4a5b5c25504ba096c5e18bd3234a2ee20d0c101017500860cf8225235208640d08021005232845b58bc116ee0404831825717fd2dae650822503f2095c5b54c018fb217820d0cc950b6a067c1128219034207dc0f58c89178600f43b18c91056a0a746128c870efb045c09241a1a352067c1128c95180216d4650804b011216540d08219178231bc0f78cb30efa0e6c20290f48efb0e2c3f4877d021e050c6f78c229803320c2da821903d62f0c64e8c00992b526464a81d30b2a067c1128219293a07ac7088bc31802178401e808b01e2210c05c87eb282952768d48c82a933074c2ca819f044a46a410c82572932210c42287eb0f1a0e6c2028ca1009601c4070949d03d602ec5e0549d81762f0aa4cc1d30b2a08642f08c831c2307dc0f58c8917861bec01e8763192132866508b7903d62dda650c1f103f231ba64ac1d3033e08948d48257192a2dac0fc8c8296d708645bb8b5f16d6327601e8d7e992b32548fa8840992b16542ef862d272247d43f44c8f833e088c6634c8584323e6a0cfd1a918e208640cf8f9b1935067e30e91a918e252640cf81d303ee07ec64e858f03d632142da8b7b07a60e5464b8219170a3284a4e86fb0082323c2f08bc510861fac708419fa35231c410c819f283632720cfd1a918e208646ca949916f646a463882191b76326c6139163178a4e4c3f487c7036a001c8b481b7194215cca4e82a9192a0a541608c85009a16d40ef819ea93b309c15a8c969c2300a41e9839d27221224202812d002a3842a4dc037036952668d48c71292f08648ac549384060a0aa47c077290f003405a5415880a0e6a75bc1f31d6d49be102870f061935fe0458d7ea353087c6514cb398ea087c64b4b85843245a440e85ad0ec6424401b91a9170a07dc6599266a3eb1f1c8d94cb3844a32ca8d4cbbb16be07dc0a18bc6a0bb524c5e48bc504462f42705c48b199d335e34f8e0a9933080c18645999932166410c8cd722b22e165c2822516f5335e2cc82190b522e24668c03723e916662cc8c99994608746414c8b89aa1c52618c7150dd61b9414a4bdb870208145ed4a9b953631c41138c989537088410e8c768b33086454d905118621bdc668822119ae524c65f85a92352010440e81b9198a074c0f581fb0b32322c82e9498a35333441108cd729260864616921324dd335e6688c311536414410c8c8f19ae16a49e791a928361c5a8d4c5a90ea619748afc5810db1335e112806519ae16b49e7926699af089461a9051199a521c66b4c8f8432323a668ca9b20a208646688c8f903a109c2c685a9191d33466598cd1043207dc1c0828299a30864a4992131536414464d8cd119421664a4985a918621bdc10c9415008206e40e981eb03f6321464e905d8b6a0f4c8d44cd1a9260864a474c318432457c6188cd120ba3284a47c81d24265056613926f8286525a82ecc311536457c8288c9b0b52417464b81f7252a521c613505d8432457c618905d193a1beca4a4cd18b52109c9e78cb3984e050c64b4c318432457c2d48a9b20a20884a478cd1197e109c9e78c31028632ca909c1f722a1334610c915f0b522a6c2138cd0a35346cc8d485e099a3334461d505d8d3e07ec9094cd1844216a4a438cc5279e050c65c4c8f8432506c011804120ba06d40e981eb24de08946688ccd291a323c2da804d0bc2210c42287eb0f1a0e6c0528070a4df327c64e8c9b190a4e4c1e985b528292a6e54d926f22be523e2d68219204e328c1108cc6a4df16b410c84f70d9606f40db941b000e44dc0fb851b0a3a49bc38e86eb1b960cba937c34506ee1c7419886eb1bf1409e3a9926f0cb92a6e10c948f1536524c813949592ca029450a502789ee4a342538dbb008a409c93fc1f70e2d2a6ea478a9b24fe2592a46ccd107a6333293fc21909ee49fc2a3821922be16a432d93cf20f52a6e10c80a51536523293fd2b724fe3a1a54dc547256e109c2d78e3b231e01ac54d548da91a457a82ec219292a4172a4ccc9d04423302a4bcc97044232ba82ec041084e168c2d481b503ee4172a4ac0410432089465084270b4606d464e81f72929523e10c948f22bd525637d8c96a0bb335c82e8cd0a927524c64f82211985524e11682251931523ea4781f703f6524666e8cd50df632eaa47c5a9037244e42a3948d8d42196aa45c6bb12cd52262c0865ca90f122ca42c95f014a283aa41c219017552061e580768f5704cc27882f70ba601ac3d58ecaa8ff0bdc1b84cfd99fa3b2aa3ecdbb094d51ee0c58e60a8f3) (ReplayFast.packedGroup 6 0x214447d93e50cd6241a47dc8cb11ce225c0b2871327ca11bc4a684e711f645044158807259923ee7c6893690a323ec82684e7266e3e34428504d88de4f944a6cf8d125d23ee23788fa8e2711bc46586610e2623ee47e933711f51c4e23787131252139c46585830afa21443b2868290a324dc373873322851c4e465866108de4cdc45f4165912e239c46588950e2646148f680c702ca198446588510dce406c1a3939711fa2414872904f26a1214633088cb26f223f448289070e4646020b2c165120a4f947c6894c82cb4ce40b293e5120d059629b93e5126e4e9c80b8917214224bc273885102ca41329d3c9250692405a99ccf8d0e4623f433591818a6a0fdc8c092c10ece20aca2b51eda30a22542ae88cb071e0e4423a84fd0be20fcc03280c70e7252cc7a68d88a30b157423c471391ce4a7447988e7230a225c1c7918f276222544658d8310561c4ca28518591ce225c8c294cf12294616465929d299e243c48b85371b064e9c4154f8d819219ac1a7932f0edd366e0cd8e60913714d48c248999f1a12e4a25489791ce53348f6838f29aa22948c7895f29ba225c46580c91132226c7208d9b114d22668f694dd112e232c1c794d5114a463c4af88992672229a44cd1ed1dee2262a6ac01323da0064a6e80d7112e157446580c926c6229ca6a8c0ca9bb47b41c984831a8e2294275912f105a367c7ad94d912bd53567208196a99b239c8f6801329aa0064a6694b6a9b720f4a5b54d5a3da157446580190026035c0c988ab29a70314606531f81924c7a8f6d4d50aba534ca5c88cb11e6360c415866b069e47b278cc5d71e31534ea6988aaa9b30e3c005801d024a535e2a291e6a9ab15f42c1873320ae11a433e54d39196160c2be94d3253a1a0c7309455122d534e005801d0032004c07e8eff240d534607e8efea98b19f4a6250f982ba43e2a67c0190026533606c8efea99720ac9d654c38016004c22f92a3117e423c23394c3112953260648c1ea98f13d42a3838f0016007409284a2a37724fc35c894c9283250449a91bb129953163348c0aa98701dc0358baea983341c5fc821d1a652c7e10f8b1ea0b70fdc1dd905aa97f477440e91fca97b15740ca53cb86c6385409d93ca9b43031c0744cf5900e3eca627c4df1b4130fe67a8c4f053a0a9c61f47138cd6232a0d5c1ab0e2533a667694bd19d234e2a5ecced055e34e2a5dc2b11949240e1c7800b003a006400988ff231e240aa5cc8d70a6e52e2259c133096552e629994b2a96f002c00e80190026481aa5ac069175142968528cd4a9670e3c005801d0032004c904918f11dd52c61b18f7ca95f01ac21954ad8a86408aa55c6eb2955408e3969022a42b139419b8e4ca3f313dc375921499a73bdc8108cd2a047156c0ae902299eb313c8fc829b054a33d2a55c55509f64852a54c2fd1d7d3f461008fd099430624650483d8dd620f2a53c38f0016007409291dc907b156c09d92148a3f149428f84da8c6b180c2cb8635107a46728f9c51d23e545be396916ea02b0bcc80a54a5847e45a2a51c5471d0d40c60999030a9430cfc19e865aa89f13ec38a541787760e5c433537d8b5a4e02993c22f19a107f60fe9252a25700b40554e1da4a61c52219c3bb072e0fdc70e84a1086543566cb9350a12744bc2578fbc9b5336a410b8581052932860ae872d1d020d4c19f818307120cac650832c9fef033c4e44db1868e393a68cce61138132a6444880d20bd105e3968416970f03840c84a8d8e5a1b2c3ae40979382025c52ecef713a92086393882090f321e4441807492ef0eec332912b1fed1e9603585d31d8221ac4368db10f5a33f2313c06b19510f366c9944e812f274c31383cd021a025ca0b83cd812e3ddc71e83cd0f4a38f404b83cd14ba0d2c2388a8d05d650ba1e6cf7706960d9c04b89770a1211c41e68a5a92ef025c17b86df06ce0a240a4845923a229623d2ca5d12ee030c91b806b2575189e4e989c3170e12d464a937d069e274436f862710c61e9417984f11e524c9c3804b879bd22e1c86a4097812e2d1e64789c2812f0d9c730818b051239840c5834b0a861554396835d1dfe05745a3852f012e424c1968d2906660d2c1b3836f05061f6c736949f13a20bdca188d4d04b207bc68c549f89f6527637585f305fe1c7276bc6df05ee3b5ca18549986960f32a49d44119b550d60c68de89cc751e47314787877619a495787871f19480e3329202a82f0d9c0c8541581823bfa9ffc6290e464d9c3329391a58221d2961cee30ed54a1636f91d09eef271422f89c709f23d1c4e9845f08d6196c7bb89cea3533acc7a34ca985d632a28bcc2eb02463ca275ac4ef1d6945161dd9434a06b0d8c9304ecb818a0eec09990351d9544e630492c3208941ce89b8762a06313bc03590309bab375483950f5803a002c0929284a03f1bac26d432986520cc2646cc8d03c631ba802c6e90bc61c723bec5470902463c36584a50e2e387c1c785a10086154c26986e90dca04542c58f4f0ef937763948ddd219d3b466528ed1195d3ce601a901e9d7f0cfc9ff4e1180524e42669c013003a04fc90a443780d60eec06380e91e6610da223c447030d32ce01a812a9953048c8024ca19e1e505a64ed15122d21d6a64ac18d13213246062904b2575323e0c68e60990f45a489c81b4984b13ac03480c701d2))))) (q (q (q (ReplayFast.packedGroup 6 0x73e26c81ce9f2b13bc7ca4d798a7635e24a0c0311281414e29e9242a09b058ca5e503789de40da811c4f327ad334e2a48cd2989f14d46274605844a18121cfc59b073d404e0c691a896db1b9ca274b0d81e6510a0fac1f516191cd639a8b6c9fab47dc06b4fcf88b6035a0fec03703f93e3612091e8849f093c8b644038136100a439c54510e53d7e22e80d69e07113406b4ecf889e035a72bc84f0af237f20e3d43d038d37ee28c92ca9b67031c9154d7989c6434a669c33f21dd31ae2788f0280ff13ac03f4c0b818e48ba32fc1611b651816302865e96db1bbc996437d8a860df21cfc031073d2ce63b38ecf1f652a7e3cd879f1b6a20c497849778066418a4a6c73520a9251e8b4947c9287181404387e90f9e083a4a0c59b21fa06ba49accdb19b21a1c66a492d854a0aa468549299746075c67b49258ae2457a48bd161188d24560d380050032025430848fd8d762a7a37cc4bd0df123ee2cb919c919f0a94a5d48cb9d8613643bd48518696395a0b5c4091ab9059e06492e282cb0d3c7ea40df8d061b7c98740d781be05941c788ef122a235c06b86b10d7247f446740d781ae232c0b2816702d6245446b80c9118e22fc1dd81331fd6205c96c90f5119d035e48a88d702d6231c06f88ef02ce058c4658583003215d4009846b11be1954236862901ae22540628c1c82d7059c0b188cb0032004c0b5885101ae22540c994d290a3037c0b588d702ca059c465885108c622fa428c8ef25f220ac4038db5026637ea0b5c16508ca1bdca6140df82ce232c06f816b11760bc446b8f8d11e505ae42884710e7221449ee809708d61194396854301be22ec19f8e970ebe529c358861d1f9d037e42881671196037c2358465118e22fc0b58471112905ae47e81510016007400c8013018a41c440887bd240e05ac77b834d11e5037e00c816702c6004c06f836702ca232ca37836702c64fc2428c8df11f60bc40b3816310a205942c185090026006406b88cb0afa225406294c491f721442c1857d0cf2059c0b188cb0032004c06f91f111f522962638f8e90a3214446f85830afa19e44928915114a059c0b288cb122e199447949179252250c0b189170dee4a8c886892e92531b7c1a690e1111638d4064876e924b229445d491788da064248ac91510a223ca48ac1671f1a232a452c5830afa0bc433c88df11e6232c332816702c6006400994c901fa035a0b3c8a502ce235a489c0c7182d22964558019002652dc73088a51dfd225e6bc88971ad5242e26c9020914b062c06c46839016221c4bb41679156059c341818911492426952812509511a0e1a980190026393c06c8ead02ca1bdc484890b1942480446585830afa4084140868323e235e2485c5870aea328436849099d021324482838f0016007409292a5094d2296a6788b682cf22ac42888f3114a24140b288cb02ce20ac97c88ee82cf39b4484889b02ce2452484c55d120f066c73094b6920b151c811490186963f82452c85102ca1bdc465800b0b06161c00e80190afa15d400988a50da223cc47789012411240e335834b0ed9240635c86830cd635e2452c8bb0726120c6a3885111e6231c0b286df2896232a44bc48b18d5214677b88b682cf19ac7fc416582ca22ac473889709f615544288167114a24943738cd2914b059c4738e4111e5059e44b81670ace2292453c2951dd5229600c88a50026059406b8765119619ac46588a711f7032460548a78b0615f434148a5912e22943b288cb0b0615f40c784710cf251520b3c167114b214445d4167912e529c46788e7112e51a4465889509ca031445288c702ce199446f846b295e22fa0b3c8cb07ee04cc44b81672096054440988fd1eb623ba452c8950026059400c80d70eca225c465800b0b0615f4232845f0cf2237c45f80770cca01ac5b64851914a239c44b88b71196229c342885111e5229e77b894708d6527c497890905ea3b2c23888a6914b239c44b8165119623ec48188df08e211ac23283671202229449a91451259240e44b88e7116e232c391834d295604c47ea4901832238f247dc8cb069a225c47388b7295604c447d934e91fb15541c984830a86404a47dc7b90f7a2034446920290a3239c2c1857d0dce19f49ca416582ca214447e88fb06ce366c48948fd91f2239a47dc85111ce225c47d84fb107a242a47dc0190026036487c485191ce214447cc4fb29b5214647c816510a123e60c5889782ca235a428ce6112251c4e2a0818b1b59059647381650e26214444b889ba9a2398244bd29d122d2146473889702ca1c4c42888cb0a6a19ac44c944b20a60d1c44d80c111eb10d459c489b9dfe393c0c4890a913314d425784b9266a158a428c851253a24da428c8cb113224c423789291136214448d489ba31220ac4038e6d0cd60d2c95e913a9133232c428891b0cca1d941a588991b06243c4158eff018210d244cc55d0a62140c29b9023128121460c48e61121d1c4e0b2889711ce1c4c428889911963e3489a89370ef2243a44cc8e7112e05943898899113644d43bc89e29137232c42888991f1a251a44cc8cb0a6a21447af8d8290a300740058013003223d42c1857d1202232c47e885111f219f43bc8907113619944818d891056201c44c48519202232c17e83511c82241c44d8905067e04341c4471382ca225c47388cb0e26) (ReplayFast.packedGroup 6 0x44bc41b87a3105603049eb8a291a0a411c500844b143550162ae8e41145e3cd4516899d21f713ac897882b1cda4d8c7248a1b089e28a279ac3510a921cb419f8cd31e9a3cd431e940502ba43ec77f540586a20bf475f833f1c8228bc4ce819304f65012a21cf27097a4cfaa12c52d1c294f8e3358434a7af0bf413e93c3909e380c2b7903d0e2d426684c8388a73b133c7e95323a5a250e2960c34f27c541962819064a56f3b4c2b2490b92163b0a75dc733088b05742ad8361204211146cc46bf8cce3d4235ac133069a1c8c9c686b50d7e0bac3ed87dd0fbe39747148db528f2394474f84af0dc6054c0aa935326ce3aec7948603009600943c14fcb859e0b346ea47ff87760d3c0648fca8f771994391853d0c520fdc96087ff10ea1eea78cc4ef00de3c6289bc4030a5d44d689b913524a64ada075c06b05d63c94075530f80ba132c2978443284941e683c839e9feb107c8ee46ad8ab60a549b286ad1fe94c165d48cff03ca357a94acbf11ac60894693528183b2345a899d3b10ac54276275909c95230bcc5484d3da26634f467782b31a85496666e82bd187544ce9eb8cf7054e35627b7c6430c8e463c74d80431ede41d2876d2590ec61d6a874c003001a02f286cc04d0b6a43b2839c72d065d322e28e832e898b13146454f95a16a06e269cc2e7195d1ca629c8d388d8f151c39486c70eb93d3619f91ea9de34bec5154c81856a3202768c48128b132de0108cb69d4f151c7cd907329453a1e2a384a89bb741cc7434cafa7864c3c6234ca7802a001c05a4c8d806a0492644d39d19120acc15a8c469913316c15e8cf6986f16b48484c35870a3362618cc31191a3222618cc31196a075463e4c3183b2077463a4b7996ee07645bc48a5914a3d1a523c06b148d2a161a9838895073d346c34a7f986a30dc3438c32949b364c7254a4980a22f5c06c497582ba0cb2200c4530cfd06164ba835106ee061413782a314921004778897a94930a8ca0c90b70ae64a5452442a3854629fc6538a4d05560abc639943f195529fe14c829d052e0a6c6628c77287e30b2151ccaf194a3b4415082a3185650fc65c4a4d994a329c1568c28880325ec9298a4c81a303442004a7d8af6376a539d2370cce214c3454a538e4647fc7244a51864e43641964a4d949a32bc63b82b1185929365268c75056e30aa526c2ab055a308a524cea714920ae41578c74949332e41558c80948b1cb42a4930492eb061419e8388830b09d413b826f07020dec940897514920bf49918dad148a14740c08139030a440c28d84fb22323bac73293971bf230c42b9857b08a617ea524c97504de4a046f491551c2e50ea4bad281070209d413b826f14e60b9c8748a4505fa2c1c5848a4914a62a0c4ba8a85018604cc8088c0d1f2a29fca288a7d109e0b34525c4f51ef529261a78a4d149e292c3339011226642cca218a490c3a294435885470d0143a677b8e41061129ce1bd827704de43a47278e6114e551466498263292529ce4f18a730cce524aa27c54509ee3a1aa22c0c71f95510e36f84e9217633962818ce49eaf062c71e49898a761c8c17b86df0d723d5c4c4542f86de1f6c3f18e6d1b2e424aa0ec34b1dc63efa9f8cbe719de087468f53d785320a7468553d3842e420c0b0852e888b133422244b7899a12dc74d474b86021d2c38b4f87a3fa3e1c6ff502b89de3d2c74f902b07ad422e1b0908a81f3014422080f9272d18de3438636a74f1654016839aa72f025406c534f8b2607946bd53398006375a8e2c56f23891abe36186aea21703c48854c9f80422f4464f821d18fd4cde2a28efaa66b13dc26d42c98592136a996c5a303f617ea2fcc5a303f617e2126c5a9049a109a207c50f0a22518c20750ab89ca42aa7edcfdb0cae16a4674501d80064072987ccf7053633ba971c1c505c53fc60028ff0a5b3171c17252bd89ee4af43668714a59b0954649472f86b21cba87fc12321fd39362728e4ca597048c4f84c5985e6048c35e8c58a4d70bf49358f70a57b16842cf8e868e5f0bf43975227a44e1d1a95dc195198d4a961328d16a5471b9c27d8f2b24d7167c38e517f8d9a45fa7acc0411eb1345612b825f1a2949868d29260a4bf0abc156883e82f305e407e8196a48716849e9522f87d63f72903c5170a4a1d7a901cae916a6122c5a45201834e1214241860f0b52162a8f8d1f10f7d47de3499192a3e31f3c38f40f581ea49aa0ffc1ff1eb147b624084871b9147a615f832ca37f164c0ec85b50bbd46a61e5807ca30b040c0cd51818d2a45b6304867ca2c307c48df4edb8ea63b6a8afc481090e32ca8a2c481090e453a558cae302862ac28a1c4c124bd44d66e2943f1d0d391e19b8e469db716949cd467b8ade15c433d4d4f8026006406a4d3989c23b6a676d37f1b11110e2ab84cb088614ba302cd231a9e35543028be898bf0dc4440876a907720ec62291a318820acc62f4ce999d234e46764ce9a83a33a2702c67b1c3238121fcc3f908f9311641d91a305560abc622510d86fe03ec0bc81909bef14bc3968dce8b6f16dc6fb43218a82150c8c9431f86420c7a6cec5650a6e3672845c15d211543f61a6942ea1eb0ebc8359444a1df48dc06192baa16714dc27490b31ff1439e35c92d8a1c301ac5d950d387a60e72079c08b01e61104a3a50558d36439a3d9c34d0f65)) (q (ReplayFast.packedGroup 6 0x120443985451fb3368c9f54da78dd23a6c6d18fd88b87413c87244b7896e369c2e184da9df73bec39b8da31d3642e2a25c34b2895538e37582ff1c3d3c7672e836d097a12bc78e544b8cd632a489d48998cd62264a2554e189024c646e754df8aa6537625286cb0a8e12042ad815d0e5a105c3ae8759068237347b783a2a09f413c6c154db84ae349aa6ac2571a2d105e2ad815d082d534e0868cdaa99f373432b443389c210ca784c2f500d23c6c7844ea58a3a3a92a66c31106260b7aa64c21f17f153161a08282a98708ac5e454bd8a2e148c21654bb86960dba771cee3120552de17a8f08a7e70d2c33593f312053c8e7918efea7e74fcc3b554af8cca10d43cd53e789b6171c9f354ab8fba0dca792cf251a09528e3919214a9270d2c631547d8cce0d2c39192c2a8eb199c1a592c2a8d341446ae545984aa2f7aa2bcfb31e673ccc6825451a0424f5c3788ac69e2f0bac78b53699b220a528f1c0fb26fd3316379836323c532fe6168cbf091633123bdd3690ef550167c7863f1da94f5e1b08d98a6ff40849b4c36109b23f4a99fc36102ba0cc299ec03317b202da914d3051351394e729912ea31b46342a186c90eb11ed62bd913284db031c13680e90d1a06fc03287b4a44f3d9c2fd51338b0219f284cc5d70d19354e3348d52a0df0fdc064906f09764062842c629244d40be39c93dd012d23de33588f71ff13f863348fc3818e3eca778c34f28b1371e8258862888b057439685430aaa0d8476684451b321334378844d1f5936de3418f4b1b3b13c40358fc2888f395c1b1813b0de6117c2b48e15206a14b4223851e8f133c6403787890ff9328625c902e98af17546e3488d99b209245ea454d8c5a274a2a5cd971b0913769bf8d848943421443a40df8a96037c64789de81bf152c2a68a0f133a04cc25080df0502257c17893dd145e272c0528e4b1b6e437206fc54b09422674099854d141e28a406f895f05e228bc62b8e4b14021ee4229880d2452286a06fc54b0942150c0c7846d08b651a47a38a01143628ac26e85d305e23a5c51786b101bd12864ce8133145a12846ce895f194228bc72587b90f7a203444692b514563bc485089de9de3257c2a5854d141e2804838845914353676238854a894315345078a290942257c4ce8a2d0c5229cc5178ca18a963bbc4ef4c578266152c99e879b13be36d47778e4b145d12864ce854b04f611b44da854b145215345078a0118ae48a42508f1898af116c50d4c458e5a0cfc2a187478d421d7a31cc57f0b0a19f2305c6e7231a182a2a5c54b144e153450786390e8e32844af8d85106e1e8c4ef83531dfe04ec17e86eb01820b8c7018d050e3a13f450047478c72152c1788a2f067e289c275854d133a44cc41589df1cda0d4417e9099069e28a458a8ebc8c73277c2a5872d067e1d1c1a9815d065a0bc45178a2b0dbe15345078a270a6a3bfc04a812905e642ec3588c450eb6192431c8216988b1534507853505e228bc36f82f321761ac419f8a29267e26d40a5883b22fa1d6a3a3c54b05e231122a5ca270a961d1c4ef835309d6153477f813b2266515c17e86eb28124f5c171474793be289c275854d226620b4728854b145a283c29a83511dee28bc3918ef105fa4264199833d0e8e18c44e54c45945e5014513454b93be51440ae855b144e153450784eb145245044168e51145a18a42a585351cc2062409494571c820bf43758a2f0e461d046ce93690d620ccc15d8ae1188a315c9dc8fe11b9d515e4178827145a515c515545193be2674513854d141e13ac5149141105639b45168ef11c8239245174ef1933a289c77b8ef1145d24fe1a9872d067e05741968eff02760bf43758277127d04be177812ea47f48fc23c5331821a3afa95bc44924831464294875c99231c5c37286d88a9b1534a288c912026267271cceab1c723fe22a6d4510a9a119422f904102c6119c4af844d14524cc45154c91a8a2153423290410a8249045148a2d145628bc36f8c911ff239d6443882718d53246332844d14351536a288465080a153495b8a2928a2063c4af8e7508be0bc45178a01089a01ac50d86651921518e2128bf09ceb51440c7895f080a1534a3192b7145228b45158e4109f6117c2268a2f1402286c3918665018a40c47658e751671518e4ef9451031e257c202854d1dde28bc95b9095145951661e68fa4a8a310142a68a26a66328042e99330a84b0dfc6ad5331933a28048188a1aa56f289c0c6899ca07f13a495b4e57a84a40fa49fce5705c524f649f893d003d43ee36f933e9cdf39bc9a850d5a66251fa1acc35928d5191631d8644948b0d045224fe18b4616b438d4f358892035a382d0d510fd153650789df0e0a27c42a68a2b28a20bdc27593e9069628a4998930b1fc20db48468a2d06661ac42a486470d01153638289f10a9a28b479a833727ee4a745174f358a9a28b44ce90fb28a11536382855d1dee3c3451789f109d62674099834d0a9a27c4175836d066a514c4e5470589d63cd45158705145a44bc417882728af5144a2ac6df18d5514677b8a2e8e0b3cd4515835109d61524776872d067e28bca28815d1dfe0cb404a82f31b0e20bc413908d0d621a045228704a8a33cd47768a2f280b3bc44ce4f3586a2157437582fd1e6a501409d8e611dfe3d740c482e312be13ac5168e41145e) (q (ReplayFast.packedGroup 6 0x27c04382530e3e37143e98d5d0f2e102489548fd81f20a2c47e845301b62614647951913c53e2e1f58d5c91fb08cc5f880f9051608bc6b1807d175207442048d5d064214fc2b39243260a0612190cf4d2a7618a44b389bd00da28220e8c95b136201b44fe40f98432074c13780f9046a09241218d2717e233fc04388fd237e150c29f911924ee3e2c83685a700060c846b2845304b2036c68b835d03a13e2e6ae8453035e46043df8d650f9e181c10748fd9a4e18740e98b3f168611dc47e8ba91f16357483a92cf000637a4882853f246a305a882c0e3220a258a91ad10d22e60cb43969278a20b038c12f89570d16096c91a4f8b8056021c0d787bf0f861f3c3cb820f2a72181c60b84411ac923f669381f11a2e095c60b8441285903e66b180f9220a54f48df851b0a3a150c29f832f2a5e07dc0fd824120a24df46a58f8b17e235746b39167147e102447e552faa7a2ea46938d6303a6086467f825311f61efc3e7871f0102022405b8c170006114c88551bf88a6036c75d867f2a32359450f866b1479441607c83cb1ac6074c10c822f046633fc5f8940d0f861fbc3c690591aba0fac5d48d3b182e46fc1e5845301b64e5c1f48ebb00b6082ca8c9104a37f159c66340f99ac654bc23b80f92a7a2ea48df953aaa5f09046e28bf11aba54bc20489fca37f54f45d48d271ac609bc0e9821919fe094c47d91bf0f7e35943e7871f011254fe2208c16aa7b349c0fc81f104a6345c169953784ae305a07cc26f043208bc1198cff01f22fc2a9ac2631ab503e60e9940d0f8a1f643e187ef0f2e1efc3e3802b0b2e11dc07c8ba92a6a3574a9c8c172a6e54ee4b1806b140954dea9b84411abe1a1c6b255398106038c0535537840a3e846a5804305623182a9ac40920b201ac4ad40f983a6080c10381f11a96357c68b85b501f227d417b85dc81f31a1c6b280f9182e013c0e0553385823a8a045c08b182d54c6a6a8c16887710ec26d552f83f207eca8e552d89ca45e2a95c6b51c423c149c65529a336305aa93c441158d54968868cc6aa472ea406380e317e2090422c86a3260a26ca4b9c07d175225cc53dc06914f51da63b489faaa43345c1328d64aa3f031c4f7551da776357aa8dc5432499546633f8d6526ef199ca8651bf8492358c3438d5f26ee50aa882c1d3040a080c0fb81ef1abe2ea467f8d170b26467488291be948f3ec472c491380d2291a06dc0db122525f612f8d2692e725f4037897294f701ac53d40db81b6305ca8bc0c301922572489c99b129e036c48955159332265c1cb899caa2726844d185d3132d48d691a836eaa23097c60b50b182461394858550f94721994510550d947a19a4512550b94320e5c5055509843a2fc2a83d1b71a2d54164ab80c513dd540e4e68a1112c202ec0528bf0aa0327dc35c8670a987196c5538d62a83f14f484253678a7a4d9a96dc1f31a2d41f63338968954f2a9c4e78a130c6228ea553caa1012e18b450b4aa18c5641f2543cd4b19fe507c0f091b7175115365438aa70a9a2a8a545ca3525b62842543caa1151618a4543527d8ae6160432b4fe980d613bc7a58e9f1fd1330e092811524f931de66194c318ed53fe10c8288a91f00cca474aa18c5618c455054cfa632533aa7ec7231c9953ee27d813b28f63c8aa44c573291153e6a128cc69fcb0d3c7f2931e9edf18c45fc4137a23a446c09b9408986301546184a758cca43924bcc6eb0d963dba4b7ca7512de01bc4bc4a7580d601a453a46ff8f4a12f437f54ed9b4653b2a7bc1891cc13c8680e8f20a9eb0e1c6634fe99fd23ad29f5c48127d51bbe37782911eb9431e33580c7218d4b8e37a92e294d30d241a58a68a9e71e4438f51e3832e32ea8abc0bb0a8a455a7f3d1e312150f361e68fe691034e6444094baa9e3062c485426d8cd209b2437c86f0e0153be9cc834b1cb553b6854832ca7ff51ec4f153a98ba63542918d23120554e9e1a58bf29e733ce4811534f8a7a4ffa6fdc52b1bf518de2c7863681df03bc831526b8dd649aa869c59121a5251e6ca8946a0ab03fc82a41cf899e073a99fc733267d484e013934ea0b310249d3497781da25da4f8c243242507b602d81ec8ce3037c4f8466fa0b219bc33893a901ae38da772c0ff1dc916f638785bca4f7155c93d4dfb8a4637ea128d14504a137766ee875aa04f1694813503b824640ea8f8d1f1232d4b6678986f525b153ae0b083fd1d714a1617b9284a97f3e6ca5f54e9818e3b8a654c66b1952240a961c4651d754ac617583729dc719ac1a594bb1dc64b0c3ed84b90a1a4ac27e1c66b1f8542e62ab86f5217123d633588f4a73f19ac2e14f3587220e4c79a53858d9e1a0273cc6e71f121b1473c52b9a572485a73cce7927c93dbe6ff91fd008613ec6f487150322119c7d04f139b460ca42c54eb19bbe413a69fd18f0d960e3c27b8f130a8e3ac42528f6f0e5a34fa357d18f071e1294365854709ee1b9c7be90590e4e4e7c95e87150eba1824718830f0d5e154c2c54f8989ee1b342f587148c37186c9c285191f123a328fcc0d70aae47e2a73c13302d1436e33993e49d330c9c86d832c8d131a247e288550a1a3a6297bc34925ed537e25294a729bd21e62408878a76f4edc6c8470988b211ac38485e3079236ba7ffcfff0f420dcaa72c34b17553c8e0ae855b0dd63c8a9f5c5c7209f) (ReplayFast.packedGroup 6 0x22c5f88d63045607441e5820f07d6101c6ae41d18aba181c6af810b02ae1a1434d8d6503a2074c03e41d18b66180c115819d0b1e0194a06910923324ed43df87c509ce35743c287d9228200e47da88390bba20bc6b38f4b0d660f5c1c6856c810b036c0fa808b17e22ea46b180850796074460b80e312b610246ae83e91abe07b40e98dd083db163c07180231a7625443c581eb0f26345ca9c862d21b107460fa8ba90142157482a8d6504b6357c16981e703be352c68b81ed1b820742169c0a10aba41546b2825b1abe16cc6b1858f010a0f2c0fa8ba901162fc431a884110861f1c3f590591aba16bc02282d3043206e40f591b31a2d0b4e042825b0142157482a8d6503ea357c6b1858f079618d442087cf05a626a40f58cc71a2e4434a9a42d381162fc46b1822f2386349a042c08b17e2358c050855d010a11f212dc1f51752022c5f88d63014207ec35182d307d23574204895b00d226c20fac08b17e2358c05081f5010a080606d82d283eb022c5f88d63079612fc1008d5c839f1a5c0fa408b820a358c050855d0176090467f81cf0cda022a0e7c0bb048208cc693855d1752073c3198c1704b6331ca12819a8c6702ec10c824119fe23ec3e287d90b2e08cc693913d20aa35746b2863304b211f468b83cb1c0618d46af470da2ee450235bc2c71ab519b63038d5f03b23dac68b40b9859e136a045c0330202498c693821f0b2e181c6af808b07960fac6ae839b035e35943e287d90c69022e019810124c6349c0ab808b241601e460b805529a9022e019810124c6349c0f882731a2e02e412b808a8c0f1a8c1f88156839f33fc5d48b3f1686074c98281d703c21a8c68b8d4b08f211f42df83ed039e0efc30384da8c6b1a1c8d646338d0a1a8c34d8d5f1aca0f4c8d64607859e4a1a2e7ccff17e22ea401185a70796144c05383e90b26357a289ccff1752086410e819f1a4e3594307919b23c2335c60b86851abe4c142c985b31a7643ac2ef44bf99fe08ac5d48023079602842ae83e91abe4c1490987c30f2e54e460b90551aca1a1c88444758b52090c6684407a0b21fbc42685950142157407c86370106359482a8c1687c308bc7f743d1967e2d0c12c8d1704ba07c44278ab31ab60b5c2e3439ba0aa46dca9840f9805a36f41cd40a7814215740538d5f24261f0c3cb9539182e41548cd8cc71aca349c88680f8814f1a841ce80a10aba2cfc5a1859d23c2349c1e880a70f2a1f048ce81d303ae078468b8d4b1c0e16fc0e7870d07c10f4607080e308f2305c2208e032209080667f8ba9005a102482c822b12821fc498281d70f32345ca9c8e03182d07d62dc82011065055e085847c810b1a145d480a10aba1a8c34d8d5f1aca0214217847501c209e413f80ff182e020c0888d5d1b8a07d2088c58f0812508a042c6031abe16cc2c78ba901422cf45a085cf1aba371467f9305045623ec8cc863522121efc3e187c50a6a101c8c584e707a220943ec882b105e19b42ee8e6d0dbe1c8c95a84bf0a26044404281568b9f180c2d9858f004610241e99393124e1fa43f78823104a2134422866d0c66177c2ed86df0a6e079c35990ba873b021c04195291a4d0b4e2ae847c8143028406dc10d198d028e3c880a681430284051950308d6036a0b5c6df10dd036e0b580a1014602ec5f8950308b21a6c6b286a11ac601f40fc80db19fe4c8c11589c90cd627520b5cba9014602ec5f895030142116434d816b1ac907d667f822b245105ae06d815d264605e40718cc7182e44346ad816b04ba349a0b5d08302d505e64ae866b12d105ae59f8b4301c6331c60b85671bfa1cdc29740a38142028c508896102d605e40fa8bf105a6305c0638455143907d60fa820f88123e2a0bcc0a1014609cc4b9416b84e626dc5d4806d140605e45f8816b03eb1a846b14179975208cc1208d2719fe4c140f081d70d32352c68b8d6503ea03e20b5cba904ee038c6638c170d3605ac0bc8d6503a3349c07cc25d1ab5028e050846b01460284139807c8147028423580a10d4202840518bf1048203e4351930481f309cc4a889af2a46305c89e86a32a39028e5d480a104ee09cc38f822f08b21a6c35180db260a4f5c4a889ad137e26cc0718ee281432cfc07c8a3111a2284446a89612a0611e410c847d079607444db87d307d60fc41f78d5d1abe16442e785d5146627c411a82490486349c5f88cff0142028c0ec81e31a2e352c8db8d650c0e083c3e887ed0f020e7435b84891ace1c2c7b08f0f02524ef24f8ca31136e28446b18a8b08121a1c3ad8bf11aca4aa48db928119fd1f4e4db8ba90fa609241218bf119fe4c1407181d7182e380c68b47d3975226dc5088b3f1686358c545872d0eb647cc9ec854702d60cbc3e98bf1048233fc98281e10b7a352a3e9cd63013e1024a34825282d708bc119930517e20fa40b541d181f2540c137945e81f303e4a6180bb0e72150c396875d17e2025c3af85a523c2349c10e8cff13e220746688d4b18c2050c5d440f9a256074411a80f90fa646fc895c1d1048603e403e8ba911fa0c82882d42b1ac923f65d48cff260a075c2ce8eb71a2d0c864a8806b135d074607c88fd03a20c843e9d11905160d4c22980da864346fc0e8c8fd01f21c7c5f88241267a33fc5d481d11ac60a2c19091191bda0dfc6a581e103091c7e6938d630432)))) (q (q (ReplayFast.packedGroup 6 0x2cfc5a191b703e62ea458881cd00c2017c70485710b4619ec33e86f308964f9c22883ed150e0c82013cd65004e00bc68b8265182e466ca16402f8066357c013802f08ea090c042840503d6093c6dd8bf11aba4eec1ce8591233e038435082868067073c017c027010a33fc019802f182e466c040402faa4233fc0198027010a00bc040cd27043a518a017c08119fe00bc013919b182e08f45f880a703e21a840858286814f357c042840517524c1407180a9083a4eea040ccff005e009c0428081285a02140138cff005e020468b8d6523360682040c59d0d3e35947018eb7182e112c06b897d1c0e16fc0f981a50b3a1a7c3078e892372471c71b894c806733fc0138085080a00cc6af85930102349c0538d1703b210945f880f184b643248cb40a7804e029c5d48d65005e07c44d481e31a96097c60b825d0d6e2aca053c085080a484c3e187970fde096c70880a6810333fc019802f004e35948cd8c1701024a92053cd5d08522fc2040ccff1abe164c0428405047a053c5f8800d000a0054040802b01561e543e08d7b03a6078c0e48d4b058204949de40338066349ca1681ed1ac900ce0138d652336305c0199161254900063f6819d07160e7c0008489021e04846598c60806702140138cff005e1a7c3078e890a92466c60b81a70b3a35945a18ba90066075c47e8d17089616fc06b94eb029d00ce4d4826525b500be0138d65010a101410c8249046a192c5f88d2704b61e543e0825f285a097460b8d5b1c06357c2c99213232e2ea40e981e301ee37b46a540279aca358c0138219005e00cc693821f22b233fa019c219006633446e085711a2e37f40d040339ac633fc115803317e100be01382191aca358c0428405005e03c4693822517e200f47c68d5f0b1e0804053820f83a606d2100cdbb03d650aa078cba91ac602142028dc11a2e03c46af858f03be029c20d90831b82345c59f8b43063e54d2078cdc11a2e07ec35181a101fe0a1a017cba9004e08646b28d63010a101467f859704562fc40178d1703ae03c46af80a7041e0682078cd651ac6009c10f8d2704562fc410c81a1010a03c410082050d460a1a100cb43167e0802107c03f1afd08066fe85830b0215e42b8908301e2069c04786a308460a2418f8fd9071202d40019172805f358c0138cff04562fc42cb8d65010a10140178d5f260a107c053cba9014e3572017c0270432358c10f8d2704562fc404782170b0615e42b881a7167e2d0c0f991c71052073443480610d463822013cd651ac6021420280271abe18dc42587ed0402083c5d48267285a07e4993822f0b5a16bc6b38d5d005e36546304267806e07e46e08d2704be503c60b420f8402359404284050c6e21343cb884b0fda2cfc5a18e111aba083c68b942d04c6104c20d80a0841f021420281eb1b8236ec693824117e2021c01180aa8403359404284050c6e21343cb884b0f8233fc9098ba90402349c12f8c1704b62fc4107942a84b700ac6f5420f83e20144885844b2415080604284050c6e212c3e08cff24262ea442687970d0e180c1008d1703b250341328bf1182e08cc4bb420199fe484c5d48085080a07c470991c103ea2fc401591990156078c0418d4b182e0b04a0893bc83eb08cc84b4027804e073e6b281f503f608bc75740279aca07d40428d651ac6009c5d491611a2e068410380f700a24e5c225807c806704040198daa804f33fc6b281cf17e208040138d16840309941318c172a4a356a013ccff004e2cfc5a18e0303e616fc60b81cd238e54e4030805f0f2a1f04a0686a303c238246a5859f2a65073e6b281cf03eb349ca1681ed9c0654420e7c085167e2d0c11981cf1a2e098c6ad908308460c7a0e7c2331c0607cc60b89a9238e07846a582c704ce356a0d0c265182d055e4bb8c1681b70fc40e740a98046020c69d8707015102fe225867c814f4eec70893410c69028618f8d5a810b0214053847519fe021405380db17e202842ae86a10216055c23c83e30342196c05f896312b6254c10e8d27233647842d28e3b12be3624418885917c2198495b40bf810a1a8467f81a10cb6029c050855d02ae0fac6ae80db17e202fc10e80a51a4e47842d28e3b1ace283c2459400817f068405380a10aba0214350815707de0f8c08584790c3a273c4e380bf0cc21a2c2a5885c817f196c6b281ed08920ffc28c8529017e19620f6d19b07a2349a0d0c0a70142157404286a102ae0fbc11a8d27073635941e8951081b709240d040a7810a029c1218f9b01b6021435080a70b52090c0cf80a10aba07b4932941b1aca41242638f8f040207d483e896283eb021405381f517e216a4121819f1aca029450986671431080605380850b52090c0cf8d65139e199c4ea41f58b52090c0cf9115007a093c6938d7f03d6345460b40a7975233fc01380850d4207445f881ed0796173c6ae859b014e086410e8513219e349c2d2859d2336359c6af9305182e34ec3c5878f0fd61f6415982bd21a61af47518d4b18c217846be82c10b6a345a0f6c0850d42080405041d1820a092405d408b9ba23572042c08b17e2358c050855d010a042c3038d5f0b1e074467f81f9232a35740168409118201f41e59059080e1fbc10c8225108a334469385ad1b82359c3ad8d17142e16d455086230bb61acc41141d18142157404286071abe) (ReplayFast.packedGroup 6 0x19847e6484ba5d2253c17b92e906e6117c3ef89971e963a7c3c5484186e64c743ee483994724ba44d048339472284c79e8a28904b237446c839987322682411ceff01820bac1b987e10f3e117c6828a0a903f19944ee47ef9ca21f3c3f74169826614f41a490850a2205a23f8d47d14311fbe33192170d8228ba3e7c6291ca24ae43d847c78fa618a440f813305d61f3c3e390cb145d1f1e31482eb0a7a1fbc1b987db100e1f3c09987f108a628943e383f7095a49b240fc9a7100b198c1758f0506e51fc6314813305d61f3c3e384ef14151fbe4b48893111e54aa3e3cf4106e604743ee87c723b91f4e50c88c511820e644cc47bf87ee1efa3e7c723069a04cc0b4836f0a0a4bfa3e3c3950f611efe402840a8f63200472892e08f330c6c89b47959eb6257a1ccc34d0731198e3149366873354ac28294e682a70d9c144404b869a04cc47688e9243a38a41b684af0dc21b8c282850f0a22054c0aa87db0fba1f7c78e8db526e651e44008e9f26a6288c331814d00960094229844d0f0628241cc8a16859740ac3ef42c985960b223c9c8570d1d1e4651e94e9143d1e3e51e814913411e2e17b85d300d633f238fc6df0e3e27b23c2c34d0f030bac09194e70a223c723b8c7230dbe1ec4763471f8d7631ac29e90bc8e0f14f450746b7a7de253a359c2f7148626940998d308d2f27b487389ea8cf748dc3ed94ba8cdb29043358a208c6f01a4037897e8c6b01bc50341d1884a0742319c24322a102e616680b88c0f181c5b34623a24214ba303cb95043a2e2a09ac135278d176e30785da8c0700347fe45dd887a100a2edc72d27a5173e3968ed088fb00dc23e45b3977a2fac2458bee8b2f1b0c6ee456d9ec63e3a2a5c5a527a9144e54d8bc8811300d404442d382520b4a1f8c64f280904261f88108898f08ac5f843b387662dfa12dc5bf237a018412d44bf8ade15c459581cc88fb468470e44078006521a1ffc219042d08e6047823915110fb639390f087c3090454443d1879611f21d9cbc901c6301a1cfc05310ed0e7601b92528737015c06a4071809a01c21c6c11719190e2e1c3828a85a732fc06f426784c21d7a132c1b7036a15c485a42618a3640a212fc37b05fa437a12dc05f1c11093e27e807c841f2ac4594419d81aa3802090c121033a35140ea8cf8840301a44c041ed839e33ac14d8c40839f0a641588c4c833b067409041a1834233e45c581e719e106860d081e103c62e920d0cd4503ca2e6a0cec1dd03b233c20bdc1c9039600348ea415789024cd2090cd1319be078c687411189e644d207cc40901f1043e0358a0a81ef116c91340db8d8a387a06ac55b28e502fe0918c2c815321a417040a7807a011421640a18e2a1bac181408b899a14943b94089903e01d2038c02300e10216062843281032cec59a848b15c500be0358a9c80530f2c1d9402781c20352000c0270002020423a82430b522ea4a0d8d5f0052074c0ef81b91a2e000c8da40298002021420e8085080a009c0008081048611d45d486950b52182432b941b1abe00a468b808917e20e745a18b3f0a9200bc6938d5d277616448cf825501c253e4144408988ea2ea420284291f1a093c6ae8d5f03d6384468b87e90b6a47d2040c0270002021467f808103a602245d491b71a2e07646af83f11bc50226304869500ca4c1447e85b9017d020667f8001004e02142028b3f1686107421284211aba2fc40178d270093087412d90c9035d00be3048695046a4f4c39687330cf6195a000c049004e00045d491b71a2e07e4085869b005e305ca6d804f845e0a1a017c10b08822922000c0011abe013c68b8085004e358c0178bf1167e2d0c0408c170106038c0888d5d0826106c12b82610142349a040c0270d3602146b180011abe00bc5f880230092101459f8b431dca51041f08d2701521e543f68e1104aa35746ad8413083605ec3b8852e809f02140138d630002357c0178bf1009207ac8d28dc1182e349c04480e30222022a024c0011abe009c67f8049260a0764a834049810a009c6b180011abe00bc5f8802b04561014a0687c30f2e096c0558d270106305c018c69b1dca549ca2085c1204100be0178cff007a0904107802f19fe09040198d2700622ea48db8d1704ae055a018c02f19fe090401e84050052345c0198d2704ae35fc60b402980ca17140f581cd1b7601246ae93bb1c2200a43f8878f00e2038434d8286805f00cc693821f005e2ea48db8d170066349c12b8c1700a21104885402f880a484c3e187ef1c22107c6ae40019ac6009c0178d1701022fc4018800101b6009c0e985a3021e349c1128087010a101401194f30151000601881d3004e00bc68b80810d3233fc0eb8ba90002349c1298257182e03dc1434001805e345c0188cff03ae2ea4042802701022fc40158d630456074c2dc8699080a2b1ca938c170896013c04185fb015616843ca80011ab900c6013802f1a2e02045f885b90d32358c0188cff0b4607ec996810f1a4e029c06dc0db1751029e04284050046029c3ca80a8821f08bc30a8f948153021c11280aa814f0f2c3f6905907d23572018c085004e00bc68b808117e216e434c8d63080a08ac015940d0f861e5c12d80ab1a4e020ca9f8ac6800300c400040818066349ca9b80331a4e331c88682551ab500ce30a81f4805f009c2dc8699010a)) (q (ReplayFast.packedGroup 6 0xbb44b486df0282256c19984f12182257c06e94ef12c50376279872d01ba0504199846b1f0e1ac443744e386ce19c435c84e30e0e388443a887f1cda1f9c24692b52a29212e22d846d0dbe26245008ca9143520e60a08a168a0f266ca0589a681d703ac28383851bd11dde61d8e0b19b9141e0a088390e0e1ddc075833301be290450a87230d823d6c40b887b0e9218c4283483981d61ddc19f8a3e8eef03ac19f80eb01be1ddc36a8a430d721f3e094932b18d91dde07580df0eee1b7c86046b381c202ec04b80a50d6611ac32d8aa717f11ace3598a088eef03ac19f814114320504507833329fa285a38fc3bb20e2488440684bd11123ef234bc9ed13f219c429c8f370d2d1be655386f88d6701ac1cb8b691fba2fd20b5c7cf295503ae07589f701d60504199816b0e3e27ea0b5c0eb01c205042aa88bb117227b44fc85430e5a0d041798f3d138602ec33880a515a237a427980dd1d4e2fa40c88bdd060e057477f813b06ba1cd476885dd25b22f9488e821f204e2fe2075c33302d603ac520947d02d603ac34280e10d6628fa075c16b02820ccc07582ed10821fc2075c16b01d603840a0833305da0dcc3f0879f0eee0d0405d809710722834229841713f920e607080a517d22f540738307282a06423bbd3e914851be632d904282d703ac0b58a3908b228820b5c0eb066605aca0e877682d703ac37c834102d61dde512845914791be65118459147505ae17680e1028202ec04b816b014a2fa45ea830703220d749d3416b9426116450640eb81c203ac342816b0d670d040a9416b81d60504199816b142a29049a78a3e82d70bb41b987db1cda05ac4209009143105ae52189e7150e1aca075c0e102820ccc41c86f90e720d0404b816b142a525403582eb0c4e51240758a2b24621e720b5c2ed09da1cb42a183cb085e03841b987e10f3e1ddc0b586b10eb21a8423b477794320294a2446f9828220e419986f929d2290237cc6f929d227a237cc3cb0eee4ba4a748a19134e043c77f80c119f6202c41386f918d520e6199883929d2282a41cc46b29d228f2411c83914751e46176834d14c63b720a0c46702811dfe52084b79dee2792165c2cb06e5105e03584ef05ee26a21cdcecb1cfe40c20a0c541028213ec2b583850a82050427d856b03224a742a0814109f615ac0c8839b12ae275c22f89eb089a27bc23289f50ed23bfc060945687370e6c2a0814109f615ac0c8845f066612dc20b895513b201ac95889df05d6260225bc33302820e6c25b854109f615ac0c88739089a117ca2984171dfe025c060877f141625a4087932b05d63c923bfc77f12ba4ecc17587db243d1dfe3bf89ff14360bac90f806b13011dfe9d987db256112de23289e308ca117ca9d84fb12c615042b5819105d6117c2328a05082e3bfc51480c102463c921cdc541028213ec2b5819102ba113406b846508be1554199877f0f2227ec3b489f913d622e44ab806b29fa19c44eb848110e60e6c09d84b717691e46199879113d21ff6a3e89e68f230ccc3c8897312cd1e4677f80c1089a117c1998823066651f45048a23295e34123bfc44d08ca258c3c889f48eef53a45214141889a05021bcc06b205905063fe845f0282281c4b28a2109de01ac1dd8379130a268c09980c5206e3fac08e8f4b07ae0e548ee812301bd0de60a087fd08ca0cfc1bc454f8bae2dc21bcca39148228fc1bc80df1bd206344a68507867a27421bcc333118105063fe833f08ca1ff41bc81410a0e385c4aa45078a0e3bbc4ee4507930a23a470b899282831ff4232837909e2150422f88830eee258c4ae854f12d2174c1dd86df0cca1a0c39190092072209c7a5888b0a0e3b040a0877e8eef1ddc4258a1f144a1b7c17987a49097212c4d088e985e63b2a425c5d31b6e40c44d34777831a3acc2b5437989e2117c5028a0912b227fc4748a0b130a265c42580df1bd20de439987750eee0bcc35d86dd0cc2371c38048e98dbe39d4804484b8a761ae409990148ffb113423287fd08be23a44f789eb12ae27dc4fa884b1b6e27ec7b289d6950f50549d948e98ffa1194a298152909727ac4ab89f713de27d447489948fe70f5c3f980c70cd233d23fec7fd1dee212c4eb49a986e61e942e98ca10fbd212e3fe8ef713ca1ff477b846513ce4ba44aa83331dee279c4d4884b134126a617b8ef708be0ccc9bf93d720421b743789527267e2a1c88f89a8950f0bdc27886b910dd1ff622687fd13f611943fe89f708be27ac4ab89ef1b6e27d2526c76913e91ff6226846508be0ccc5268a0b148225a45128a3d1b3a0bdc78a87fc949b117c232888306662934199941c949b51f451c49f1918228aa4d4ca290f4a2802441ca3b147e290c50489671b6e288a383c53b0e0d015e279888300ae01da4c0c1231e35015e02980571b5d21de27886df20761af46724603940a11347e18a1e873714fc27d8883090205742aa887308be369c301839b00ed1c4e4ca871310ed25fe1a080968097290c175804a92fb39844f34977a8fa269a4b9d47d12d125364b289a32a1e28848ed80c5208e214a493c4ed1df923f62cc8bd09183230451f48ed949a3922474c5d3206123162eb8f2f1e312306a7e8a4091272df45e380e31809223e24094ce894327b4250866290ef27b44fd845b0c524d9c39189ef0ed24e42426c7791dfe) (q (ReplayFast.packedGroup 6 0x5ac06280dd009613ec0a08333067e063c1c1896712b6258c331862912aa21f437588590e3a1734347416b81ba012c062848f08e2253c27d813306f237a471e80df02d6259a1bcc0dd009603142478471129e04cc3be895909f6050419f838312ce05ac06f8f39067a11c44b3895b09f6254c31889550dd6527438e89510d3a01bc1778ba082d7432c1778955293a2542062c0c501ba138c02540c5809603743898de901be139423f877d0aa2123c27d814108b203141cd813302d6103c1bc89fe82d7050406e87131c7a0384199816b13cd0e6e0a080dd09f6012c24785510efa1c4c6f480df08fe139422c80c5132e266c03586b6818b27f44cc8a0d026603141cd440f826614f4391855106660314259840f0a161e64277839b87360eec36e8fec8f330cf44e2440f814a18c429e8723081e12ca3c2c45914451df602580dd08d6138e3898e3d02820cf4a5084e28e270e14025448f81ba012c247818d1b5a147473b89e88e130cf44ea46b7818e10ca247c48f0d6e012a359c6671ae91816829885b21c9123e025818d01ba36b428e8e7712aa012c19e804b01ba06346f484fb091e516c0a0833301be53f4359448f8096063406e8dad0a3a39dc0a089da80bb3bfc9b4404b81ba050402e804b1eae11b424789fb1432269c505828d145e25e44f4448f80ba0374025845b09f63d5c2a18f3b08da050430289ed132a27ac52689ef09de417c404880b1b3e3a7c18b848f1e5219c4173877c8c0b0374025805d08b613ec7ab85431e7611b4199860505d60d2c72c899328f2207c4f1460589f6150c79d81410dd625e487a812902820ccc30287851452286c3328f508c0b2674a8a84a182463192025c04b13d201740258a430c0a28f40a08a1913f60ccca3d8169134d012e02580dd00ba0ccc4fc847113ea1c4c0a084a08bdb196c271caa719b1012e199814109c617b4302804b104a05a44bb460588e201722f6c7d3142d138e02e833308e2138ca3d89e7100a278a271c05d028251ec4ed4317823a129496540eb96962d542048ad080bb01740758341051108060628fb10f3605e605280e681d7037402e8e3d032211ac075820112b2037422c895d29be257c091817928d9080606e805d1c7a0644075845908d61a142a1873902821554396834129be057409480bb012e02945688bbf0f321a8410091591b8a483c0fb8b690286181216ec53d05b90a3627784e2840302945ee8be50d425322042c0a51edd0176075833300ba25a44fd8a4305d60a3451e8201032202144d3428d8fde52aa100c05d13f60bac4f4896901ba0ccc77f8317018211ac4df8fff141502166f48a2f08d611640878a0b010a289202ec0eb01ba13ec0a08555066601744ab89f929fa19c46f4853f0322057410089f529c218a43dd89ef08a627ac79c90e084030ccc4fc94fd0ce237a40c88957028211ac22c89eb1e7201ac4eb853f090213ec0a085550dd604ec1ae8317257a37544d681111f0e0b8c5c98b8f0e1e07645d7405d81ba0504199805d032237a4100816b0f9d0806100804b9476012c4d242018f8e20920b5c6eb1bd213ec235949f00fa43d41468b89199e0804a7e897080bb03ac06e833300ba05ac3fe89e282d70ccc77f80c1062e05ac4b3896312a2198c782900082d71c240b543178dd613ec17f8f5d0e3a1c6418b85ed207a4e6c29f94fa82d726e44de828d05d605aa384c2f500d20dcc3f0879f01d10a364de94fd1369017606e84fb02821554199828d12ce2554a7e82eb0dd604ec77f949f12be3e246d7846b12a201f4240853f02223e1c02e895900de11645c7870917462ebc7e5879183b22e4a146c34501ba0a3423582eb04e61e423e7c9e729fa277a3c8c3030d2f01f40ad8ba2851b0d74a4f846b00fa53940adc069064103ae075854301ba13ec0a089ed12b6056c4fe806b051a463c3658f39223a37145db8b99054e2e3a146c2eb141e04a40918b7518b6080c03e415b828211ac4ed907f06820a32075c333028220e44f6895b14321fc4509845929d2283206ec333028203ac06e815a89c30eec430415b92ca2904270815a89c714e409183971f0645e2270c54308da13846f4847108b6062ca8789a31ea251944fb44e1940e2854515812902460e5c632906b259e40920adca15147e14f4520815b08da51945038a2b05bb0e5c27086c11e6e12320adca3f0a7a290447288e113ee27c4a958de90316268a06ec0dd067e037407581410666056ca32895b12d2522c4b3853d0dbe388416e8c6a82b71f3c06e80eb02820ccc06f86d502b6138c34b8a4289c711b406f86df09c61e423e7c0eb01ba06346f480df0d6e056a3c8d0c1142d1ade07f90f882b70ccc4b494fd12cd03760758141066603740ad846d0d6e1dc60868de88d6f1adc50c87079e7a28ba35bc6df0d6e27b486086708d6f1b7c17686b70e0e04cc90e4707932e3b844ce46b78292266234bc6bb0f9d056e4ad894f12d2255c1a686df0d6e0bb44b385430f2239741b6895f0e5a1444281850d0fba4b2440086b123fa383c3ac40dd81d6050419980dd28f627a4236818b1bd2056c38389db0ee2540434b4771831637a4425415b83163d1c264815b0a8637a40ae872d228649c4883860d0eb11c1e4fc8a091486285c51682ed241903760a0895b12d2255c06e89670a7a13c43b840dd92ae) (ReplayFast.packedGroup 6 0x2ff208fd1771f710096012812f023e2782097c15505fa18844f382fd04de26ac17e833d025e09d44aa412f89d644bc4178e9f0f9a20ac736872305ce01a409794f5029a0adc25e81e90ece098c762462182aa250c17e89e882ab00941378309023f0e1c7304025804a250c08f82fd13c100964a1826f05ce009417e89ab1326279c4f48537069e3cfc2af888b26c601bc72489dd13b211544f14025928609bc01289bf13764bec4c740259286019c1738973004a268c47a89a6804b14dc0aa8025269a11a451c93751b05055629b8a411b061aec3d4882f1416209c840846f1479047e17389891465019e51f8a4325f62692012c5370e464d3447288e1142a13ac84d8d830abe4bac1a78ec5004a047c03386210c5e3aa437186e102aa1e0a4b9c97f14660b9c51f896512e6268a4bfc2e712fe26264cf8a35146e26062788f6c92ff0b9c4bf89a7134a23d636f88f492ff25fc97d8a4292ff14dc97c882b1cda4ad44b8c97112d125e64b289a30186201243ac019001a001400a887492ef14cc8ad49439dee250a4b9c53712e301a42af494d870e33524a1ce4111ef09bc18448f5a61a31aa474c99313c204cc4f38ef313d1230688e8dd92235220e9228c3a90fb353c7ea487b85224a0a43bc22f27491fbe37587ee90eb44b492a455f89d604cc2af486f9f3a45dc9a8486198e60a6c63a485b8d62103a09bc4f7026d20fe275840e87b720fc62d82af18c10ee603685d710460ee41ed484b8566308a420c667216520e60368da0904b031c47a48238ac2175c7734821870253d240fd15d195920665b48be903ce2fda409c55d1b35202648285471b164e142c5480580d22a0a206c4f706a60cf4896883d0819200e1088a50881b0cf427b848106a605742ad813b05fa1bac17186ef081a171c8bf94ec8fff120499b47fd89ee036c802904e8fe304ec1ab855b09ee0bf4375949d0fdf103417147e781fa39823e9cda914a11f3e5fb8be90df62ff23e3d1671a950d6e1ad8cc524c24f2a0adc0e102b51efe1798ed88f6f0bcc43b47b385ee2a3a3d3c04b1abd1e860258d4a822314fc08841cf8556073a09ec13d0f6d1b960258d2c81b71b9406d437d80960df23ccc04b27451e262ab8efa8efb04ec7914771899a369a35ac3370d69186e2b8861a8e9313bc3c445358a6a4e7a194c73706511ca611289428b8714d42e14713920a5372384c0c711ed1be6268930e8b6f075c2db44e3869a138a35bc0c726011a76335843689c30d34270467d80962782331cb93171e07545d1460597ca08ac6734551809628da285c51d1df1138e1b784e18fb61ecc6da8e6d0a0a140c8f744b39cc2268a247c195199112361a4938a88ff06a40d3933e881f14dc729440d890213dc9f3439b89ee1c521bcc9f325d2267a1bac16328dd0dae1c28cdc82d3008466c4141a53a064206ec53d0f7d0316101871c8097012c0a08733018a03740c7946502d2150c1a18281114a38f422d91390eb2441c33e816b8ade3dca0b4c0c501ba5194025873302d213ec373847128d6415c1ba845b25463cac38e86d91c6244ca0b4d4650daa037c3998fa30252455462c89e481bb050406281690a860dac7ab804b0e66415c0b58ef70d5e51ac1a386e709f646341a0904501ba1d621b5c04b02d603140b4854308da208477b830706d627dc17989f513d61dc42e98129259631521b5c0c502d2150c236816b0096208477b830705d6278c4ec93a913c905ae23880c482d30ccc0a0804b018a11c477b94f113ce275c4ed899302d2278a06ec6b113ae264c3d389de818b012c06280dd02d60cf4100ce4113a105ae062820100963bdc4aa80dd0282012c1b58ef70e660ccc4eb89db13ce264c4f2853d28d60d1c187816b13c63a2c842416b8186415c33086e709f614f445988b708b220544ee86b11cf20fdc8259019252241bc4ef881310ea12c4288816b09190dae77b929d13c90376025873301ba3e8c062833d13810376062804b1dee080406e895484031ce44bf40dd80963bdc0a0833304024c0c06e89d70dee0bb4411884113cd08060258ef706661164100899313ae0bb41a48a472466288a100c04b0282037648585671d750316025873304023e8c06e80c50282086405d89550096050410c82f10df1080610c828901bb03740258459018a080472082f1248e25945108a3f0cc2031c30242018096037422c80d7018a08640a083450a863aec1b58379073608044fb88b91cf508061a482008737116406b88911cf625921bcc45901ae28844648e7a86d7116406b88a91cf6268a06ec04b01ba1a6c92340dd80963bdc4eb804b08b2031410c814106660d9c1a285431dee3aec176895513260d24a8b80dc85bb0e5c29c84e082f3333c2048cd881bb0dac3d08178818b0504981804b818a037402581411432290c29e87131bd2037c360877d1416542c394881910060b744b4847108b628f47ba8a2485bb012c3898de901be031406e8a430d82050450c877d14161ca440c88032a161034384416b88121d2206ec33f009503160a080dd0096123c3be80c506f20e6c6f480df0666103c16e840f02820374025848f0efa03140b58379073637a406f8e3d12ce28ec22d8a230cca048ca36440f81ba012c3be83791bd2037c71e833329fa28221cdce3d13fa266450b895b0e46116c3ff8a0c86f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278c4aa89e90dbe1b9231bc1630c03064c0c243cf846a3a620c2c0f5030a00941a18a84830b03d40c294a9079e264a0c2c1850c021e0c31b8e61152d18de0c2863701e9061607a83430c0200944bf87ef01ea0d0c300802512fe03d41a180250ece03d430093c90f061cbc13b8a990a86429c0c2826f00fa17fc2ea8069175d18de2a190a7030a09bc03e86368c03180407a80251d7d18061e7802501ea09dc1a1872d0f2a150c853875f030a09bc03e85ff0c02090c4c047958f060f3c52f47838f061e5473087ef84ee278a3cac3cf0f2a12cc4f287958f2a1e0c730878301ea4f244f44783879e09dc4d08783079e268c3cac667275a20c442c942703091e0e1e780f504ee1e0c8988a6c8f070f3c07a87831dda269a3c1c3cf01ea1e0c1788a6e8f070f3c07a8277068629840c2826f0baa314c66a47678f060d1c1c4472f81ea0d0c0128389079e25cc1a9896a879f1e5407a872f0ece4e3c3f783cf1c7a52a44f047ef868600949c78e3d146e037c1c4834729f2497c65d47958ece03d4a5489548ecf25cc3b3478398ae06123b3c02501ea09dc3b38543214e061413785ff00fa4f64121898113c6175431b476784ee278c4f2872f13c227a496094ca8e5f0bc407a46e59fe614447784663a6124d4a295c0c3069e3062283c6f70bfe01f453d82f322f62e7a206ce9f104e435a200cd111726078467040f584de03d21e7cced01bd0d6e2f39370867b324438e429396b62d2c2458aec82ab05546d18ddf003e0cac14994ec81eb03d44de82770dca0d6c0c6833d01ea22b44a888af1372263c09983cf0e5e23b44df43cf8dca0d6c0c680f5067a3bbc3c1435b81ea0cf41e7835b136e4d444168d9f081a3d6c06f435b81ea0f3c4db89b913760d6c42089be86b70cf4012835a879f03d44c789b713724d444158e6d079e39244df43cf9dee0cf64d580f5867a03d21dccba30802355a07ac27701e9096e0ea8b8e81eb1b941dc818d12ee00941e7837f04b6290c4d2806901860d3c1778c13173a489407a425b804a1b944bb83b9079e15544bc85070dd613ec7cf871d24d64e6c12d82db0d521b6443b853f10f201a43314507879e063429580690a0e489407a82ef1745141e0c683cf0a0e268c1a780c305de304a283c069031a0be460a8ba300fa117c22995170a0d14ae4d38a3d148204cc4a143cf831a253c4b4834f05de49221dcc3b90dca00944bc827703260d5c29583cf06ae04ec37582e30ab61fbca0493c31dfd0f3e1e78a35147628fc17c8802879f1d9c51881391466238417c85d51ff21b7c1e747679dfe0304402452b8276156c4b3896112c614dc27590fb225e259441687ef1b3e1e521dcc9790dca064c1ab8977004a25a45218a3709d614dc897882f1e963a7c13b84eb0276156c51e8767100a510c0608a41030e1bac293852b05c60ee49f384fd141525e64bb89890dca06344f489e713261c8c099816512f211644ee498992ee278413b89e70a6e27a44aa89e30cce30946c3882313ba20c44ec885908963ee44ed49779dee25da4c0cd031aa207845d749778dca25dc13b898513020dfca3549819c7e1b744aa899313ca4a3c4f149779c8209dc4f289e113ce255497c8537105e25dc4f146e58dca25ce1a8833d12e525fe1ab838891d3428494c46e58dca009447482770096279c542897993d2278c39189552066264ca3b8e4a8dcb009437288e9830a23a44f0827712aa279c4f484eb225e20ac736872313c6201406086671d7a1dac6d8899291d3390447444bd85f212f24bbce9f288523a6012833d1a5a27941c4835311d125ce012838892e3199c71c494d982a30440ea8c0e8a0f26844cc850713491ede091909c8bcb18fc6c58e9b0bc912f66c387b7105e12f492749438d76422247bd2ab136523960c98cc691c313ac2788a3290071b7c3dbc4e90baa3d142b2402584ea0092317c1290eed16f64d18a392582290228aca37146604e43db4025804a0cf428a835105fa0e1c3d485bd0a8637a414893d88b7b09dc0128515070e0d443d49453030a0cf439682fd04de0b9c31784810a8e1b3c9ec91e104860c9c19682c10a4216f4649894d03b2320a317ce6128a6061413b82f10c5d0a4632782350dae0a4419347cd931e26ec4df8fa7137118be06f88330c5e28cc79e8a108c5f037c4bc93b112ee1b7c4b889a68a2b00941bd87a9067a1cb4a26823522de37e4003800f04de09dc3af85170a2a16f42a1945305ce18bc364807522ea4efa317c72d05e20cf43af854701be18bc4f247a9867a3a5c8a5875a8f3b0f041e284768ecf2894a868c248803100403e462f9d2a38b44f041398cce28c2012c62f004a06347408139099243e487b8ead06a609bc647815d067a09dc13a856b0a363bac88c8f0f272e114c3b383088c6f18dc5c447678e2a097c2b9857b286d18be13a802504de18bc77782fd0ece1e0e4df8951131e26f484a89ba8ecf18bc17e80251dde0b9c3b38783134e26944d184f10d76445c333827713411e0e0998069018603a43cd879d1b6a3a7c7258f2714811d9e4b28969129e26044b3462f870e18ba370cbb7175a122c5ba462f804a09bc17388f70c5e397c06f89ab13ce01a49e2462f9cbe037c4a792e712cd188676a901a82ab05840aa41e9943228f43148a4282ab0054401414d8ae60a52097cbf90e7a) (ReplayFast.packedGroup 6 0x3ba44e7853f258518de4ea86350c6e1a5c52d8635012e119452b84590e12296234bc097286a270c340c2f71ea518de4ea85d312e2025a31ac601138627047778097212a2752300d2e9012d171e19b8a3a8b7b4f7c2de8d070446339a2dec21b045234ca2afc8eb11c648cc45445138a8e4aca283c1a72151075e5d781d71a3513d658c8b5103ca2ae225ec2e3061e0b82208c9fb069e2652207d1c916310e8658c8aaf15a50a461488229044e2f42148cbc1045a31fa13ac84b1855067664b8c2702862dea0c2c2211a4504de113822119cd019e70b806704f606141a88137067e00948b491510d02099488c4185804a067403394f7050206120cec19d06a20e1c6648c83035a50ea0cec1372662019a0c2c291132104de09b806729ee0a040c240679c2e0d44012855d00ce0cfc0ce9387017609f464e8275070e39844728bd51992320c11389d5069e264213ac27d1d7e064c49f83a0833b0d6417d8067033a09d41d0c72d067e0d44012855b02ba3bfc377832d1bfa466c84185710eb63b4436b427585f60cfc1a88274833b0d6417d8067067e4e3c06f8129033909dea7c8d4d05563402033c3a104fa04dc4b3802513a626f40d6806905de019c9b6949b070e2e8a033c1370742259c730827700cd0e8609b8967148600944e9855d1476361c41588370f460e840c98eff01824f8c68293af144628242258a1687b741fc50443a1826e39849ad89a48707102483c4137826e43fc06f4277a14209f40ad88e884eb15749fe4137826e385c13a802513a223d44ea427584ea0e8413b827d1c2e04dc20783db070609d21edc3db09d644bc4178827004a10444a3949b09ea2e24037863528aa282a208d23d07b5103e13b82811c2e04dc2ae819307b60bbc65d43cf89d21aec1e7427784ee0094207813713a21aec4e7813b0a6e53dc4a982f3201a4bbc37f811d0dba271470d924b138e36cc4e4440f84ea09dc1d0c3851cc109de13b8137004a0e844e789d113224be435d82f3213604cc415882f023a3bcc403882713aa3e5c3bc89c50cc2115c70d89c9262a271a1d0c3a1067620821d0c27704f604dc1d084f51c2e17fc29b83db05de354438195130c6a157a1d0c137004a251c70b83db247a0cec1d043db937e263c9a689ba87733e6c6ed43a1870a00021acc025050d0d5e54d91650a2509de70b8137004a09dc4e88991269a275213bc1370aba064c0129351105620b4728827705f632ec17985bc84ef0d5c27a8277128e48ec64181ad13710d5e2ff8cd50e0614dc4dd8a07147218ac6f342778e721ac413b83a10cb602ec04286bb14290d0e1598cdc84ef522c4b2427586760002115cc8319b208ac5ea41558566320a09bc1370fe21bac17e81371c3e009427b949d22d2157414090a105fa064c65d8c8311d207841904137804a0d6409b89cf147a13ac19d872310b60d0a09bc27506ae0d6427b86eb05fa009413b89d50cce055438d81370b9a151443789c682ab009413a835904ee2754391813b09ee0d5c17e86eb05c650f441e86c502aa18a44e3855b09ee05749f5427786861ac41dc41558a6e1ac40aa427586b200941a186b104ee0a441dc827514790f3e391840e877314dc91d940710fd0d0e27b8f708523273c9ad89d484ef26444d38275867609be391883e839f05841089072833b048c1ed402584ea00920c2c9a514864d6c51d41558e0a1d02054c007003a045c05441099896073c1568297187903d606180c71335011e2ca80f8804b0a4407a815506a21ea436483430e5a21d413782770dd63904669938f030a0094094819d0a8613ec0c68f4d0e3a042443e863f046a090c124804682ab03d43968291030a0d0c0aa85431e9a3a5c361837f079d055613b815485ab353c79a415581ea1cb41488cd3030a0d0c890819323ae0d4c88088750f5251349b286c904260552023d243064e011c208419d81ea1cb41a181852242475c1488cd3004a064c2ad827706a6440413788750f520cb435486c9042608d47a6851702aa1bac09d82e323724ee42e341558ab637e40078007003a4edc6c881551d360f149dc819c85230b5414880f50686009425e8507030a06342a18eed0e5a0d449ee88751e9a21f4327863f046a09bc1938411244a18045378a6b149e199c03482ef077118062958a4085ab0a440c28507031a25b407a84bd1dda26341a18025069e150c1a88f4d0c9e09bca01429181ea0d0c01284bd0a0e06140c685430aaa3bb43968351225a4f747a694530f5221f411a8243251209bc148832d064e21ec27981511b1621e43ce8daf05aa1f3417c89290801141e300850712ca12f45198eff0182201413789ba8a2b3d3c89145078d2e09dc51880f50e5a12f43008357068605741968213004a1bbc34b943d04ee04ec776850725c6202428a450781ea1cb425e860106ae0d0c0ae832d04260094377869712c250f413b8eed0a0e18dc28ac51501bd18de09d855b0c6d1a5e25e860101ea0d0c01283570e5e50f409d855b0e5a3bfc0ae86ef065a084c179901101be151c40486f90dea4b8c6b086968e5f03d477689690dbe03d4012835704ee258ca1e813b0ab60d0c396815d0dde0cb410982f3202238ac06f89590c6f12045258808897b18dc25e8185031a264a25ec9e512aa278413b89e3097a09bc4d5463793ca03d4178863727ba)) (q (ReplayFast.packedGroup 6 0x198422b93d705a917e646b80771272047c499828901ae11544959421189d047e06b844f023e187446b856111be165406b925b089622fa2cac07711cd158614485330a6e24ea08fc11f04670a2403b9420823f01dc2a782890b0e15d43688d770ac2047c10c838f1ada165420288d7046634dc2fc828b048a08fc0e98bfd1a16021c8f845f99a6e08641c78d6d1aee01dc2be88950516074c32c82410bf207e45fe8d73176e1ca47084659871e35b403b857d0aea06ac685809f128241e41e58d890bee20dc6b987a3247108ce03b854f0512161c2ba86d11aee158410c838f1ada101446b80d70afa08c411782331a164dac228844b0a620a2c2fb81d31ae6250483c91fb07a636245db882d0406367c6ac91a30921158603b82890a9e161c2ba86d10b06006404b83451ace088c10b8d368a9f196446b44a791de0a2625382890a9e002c00e8019002623cc90488ab11ae158432cc067116d1586676889500ee239c45d85091cc6198407e8f34894f153c1298fcf10fa0a2614480250032160c19f872d094d0a2614494ad11ad0a262a7800b003a006400988f3241201dc47384e91176362441788270511153e2a780d7116e40d42208efe8a9f153c46b801d0026002c00c920905e222ec6c488370fca22ac03b934b11cd153e06b845900ee114c3cc86b10016007400c801311be239c90488bf25ae3c0c46344a7842e0d4c4ba41278812283a08fc45101ad01de03b80d708a2047c25388d700ee035c39c812711be231ca598d89106221642a786e71f1e19843468be1012e09c422b88af0bae22fa2a7c12700ee03fc7ea411f894e52e4093807701ae115c07f88d701ae0e4c1c884490cc2237c45f88c711de047c2b044a79f9e01da093cf5f00ef01dc46b812704a7116406b40778cb222ec1298077066e4fda129c8f3024e436c06b4077824e035c2278077091252ca03bc55d024e129c03b895f0246094a03bc8c70016004c00e80192412002c0098127094e01dc1c7854f00d60e5c5d6454f824e22fc253c45501ad08060919460828f20dc098c2eb066e3c52093c895024e047446f91e50cb222ec1c7848909ee529ca6c84a72966051c46386b1105a18a47289346824f196406b800b003a15f42ba8013026201d445d88df115e0bd403481451d3e20bc0a394a708a6049c45f85fb0a9d051e46b94b91b0504c606b85570016120c1c880130402019403b84fd08a6235ca5c84eb0ac620bc74f81470262136c37588b684031964100819b11f20642100c0d7071e002c00e801900260804a53844d08a6049c90488c71f6e22fa100c0d7071e235ca5c8d83105e3a7c45b86ef117e13f410046ef801600740358eb516de04c48fc81268403112c1004659804a002c2ba81bd0e0a160c0128019042e15d432c86570ddd1966720870510fa160c0128019042e0e4c24185750dde351c32c46ef804a002c00c80b50dde025a382c583004a006410b800b016a025c2ba86a104fa06e4377c6010c6f0e1464f4635a6d6113c32b46018b06006410b81aa84a7227c4af88a11f9222720d5c2530356025a2f6d3c1190512d617986bb108d0a2636f8ede840317d4824415398421cf460e40979382054c4e18097069629720a9c153040226440c48d18840327041008e1713a908061a78097840218dc04b85ed096a273c100815328ca3ddc71e9041139611b44e3865b154e116c1cb8d69139241ac921828916da275204bc5ed096a273c0a989d10c6a273404b8f770c02260c23389c68c6b18d410045ed8402054c0c78636896b080431b847102a5080610089cd012e1ce402589c302a611c4233865b154e0cdc6b14289812e1eec33294171395080638289c3138208044c884e105d60dc2100c153040212bc2b2882b100e39b477f80c1019e4fcc4e4420182a613ac2b2882b1cda3bfc4818ff682a7270410089cd00ce054c6cd899082a70a244e289530402273403389c3231220ac377923702a62752144c6ef12a61c6c4e184b510560a244c8923713aa27040a9d2d302a50a2614489d109fa080438d86ef077e17b42ab819b138204ec58384da8e37080431bc635139917b614489d10dd6270225ac2010e362732144c2010c6e0a221ead25f06e10a264e08a5d0402273468c89911382019c97e89c2840308044ea82891386025c39c86ef12a611341ea818d132211644e78aa714e50f56377844d012e1ce422c85ec84030a244e182010dde11644e78289012e254c1ea8601096a3ddc4c1844d138d0a261b386ef08b20a2238dcd8926a246249d68d851396274c4e289d12706271a377c6ef0e0b275477b89c08ddf272437789528df34d5437acd930edd1bbe063866b0df2273437a86ef16723fec4e283f708be271a377c0c70cd61be44e686ef13221bd425c944513820d2c5a346f989d610d47c946f58a061c8c04b882513991bbe3359379026627340b28723012d1a5e1a588250a061404a2284b91ff518de4e6819b0c6b019c4e0460193960f543008de90316254a300c991139618044e183d528ca254a1eac53f012e12041ea8635138618dc4e282f70dde1a5c02584530e611bbe1ea845f13891a5e7a989d48c6f18d41ea8b871eed18d61ea8f770c6a32521eac6350c6e0f544c28eef14a90f564e184f30a7e025c17b86970ba6105c37f83d50e7a1e4a34bc6370c6a) (ReplayFast.packedGroup 6 0x16ee25989e48b13119c2ca827b050226e4333846d135e519406f8025012e26c431682dd0b111656236946501be13941408a3d04f626fc0128097141601bc2eb84671432542c31687f707b9162622d89b283ab2d840ea8b628b0f079463a4585930216140f181e51745161640d8cf68b070414216457d84c2483a2bac1d30e0628e42eb8a068ac70cec19a89f88ac316042b980250d8e19722afc3cb0bf5154e0ca919084eb09d42a982b11901154e65c82bd18e9153e2a788cf10c1153e6148c2b0532308a13ac275187115362d29380894f0bcc1758a76892f2ccc58c8299164d0d0e0aa82470689093665d834319050556012927d070a05549b784971f36093425344c7a59a3322253c77701bd125e012927d02aa4dbc214c12919110dae685821d17f90556012927d071e1514214815524ba129c32b8f9b0c1e12a20aac429071e15140128097049a131c2a68497070a32ec0aa836a8a9b4c6444786570c1e103a263c24d08520c64254c385004a0dbc04b44a78a8a535c89384a88853430c1c784290a8a009493e84a7224e12a401d8125022e34f2253c38f085215141c28025262249f48f38b09001600ec05b901d1d61100626184d30e31096e881830f0235076e200892903b6096a246c347004a123404b421b894e086ca8444a799fe08845ee4393872633fc5ee822d1a0d0e4e1c984c71ac50e4e1148392891b4f34241cc830436328a23fc0250522025a1c9c22717f10a461488c7687230aa465c438fa94230d419f80250096153404b806713c618b43158a9486ef009431b809686c70e0469e42d580963a12144cd231aaa08945f44233843a33da03bc077117107b63248096816f01dc45c8553016e07b41a588f083db07b414483630666068c0d482d5095e0ddc3918e47046639721bbc0b711e10b5629b8333034606a42b188370fca34e41b640b7816e11fc45440b7869206a40d181ed05120d8c19982d5016e23c216ac4e11caa0db4119c6b105ce30fa05bc16305120d8c199823305aa07b40d181a90abe436c4648caf01920b9c05b836c86df328c641821d17a90d8e11981ed225a23ac1b188f106be22ca1b1c337225a0d1ca1743319b123a84a9642d583da0b5414442e58696396c42842d5866e069c0d488db05aa22a499f947d11e10b5629b834925ee1afc246836f02a2144447884df016e507c39988cd0192230c240933711910a2611988ea84a7320c65682a719b908ce11981ed0aba01dc0d1801b001206a409281950bd908ce0d381a902ba1cb4198835d116507b60f688d2842f1bcc0d281a906c604ec17241ed834606a4004801b024a012c9de41c78d4206aa0bcc92d122d047e08481ec80ef01dc005858500360ddc00480170aee16241c081c7116501de89681a7034606a41bd811f00ee0aac14b8cee823f068c0d48cff1a820a641bd8d4a81fb291404b40d78ade3d9a05bc7db0fc636d46cb944702d901de012809719ee352c10d8d22803b019c4f1401980161d6c2a5854309f616ea009c405014a18c432d80bb17d9002e00582330a9d002e00580fd00ee151c2ca88bb11be531ca5388bf1f22235a005c0d708ba00740098077023e002c00c8ecf016e035c07e84590aea05e404b81bd120a0cfc0cb8c9e82f3004c1a08076803b004c03b80fd01ae155c1c983190b9d004e00c85830026085c07e80770a8e4f6a009c00b003201dc76780b7003a004c0bc8649035609cc8a341798d42025c00580191d9e02dc0bc80d708b216542ba81ab037207dc0cd88bb05ee32da0bcc00b0aea0094350827d037206aa03bc28904a60b5403b80d707260e446a784490d2605e2144c2d504a60a24483425384a601da16acf5f00ef15d416a85830caa165403b858711be23bc46386bb0c521b4c6bb417985aa0a241c7800b003202dc0cd88c702f22f5216ac0d7089a0a2403b859501ae15f42ba844f089611442fb819b211e3352144c02501fa01dc1c7800b003a0a248b8854512110a2601280fd01ae160c2ba82890a8a18d2144c0250016160c2ba865d037a00943008025012e0e141154233a94e03f208fc0fd0a8e035c2ab838f00160e4c24187531a92045425440fd823e161c03b857505121b442be823311ce03f42fb908f1ae503f607e845301ad047e06b845901fb0a2403b80d70a9e235c08f80fd1246248448e891b0d72313c48c84550512153c07e892300ee248448e86b9023e246c2c385750da2160c32a8e9d123d03f614488ef01fa0b5408f88d7094e13a406b912f1056243c73685f925a624da253c0fd11ae0b54274856101ae129c22a8563105639b42fc86590466235c3778c4f0ef22442377c7791219196646b82890016007400c8013127a46ec627892e8bf30d2c7df44a781fa035c339866105aa235c85988f281fb235c16a84e9023e03f433084a7118e237c3868fb881fb0a244778f3500ee153c1448575023e160c32a82d50b0e1b4406b857d0bf2033c22b80fd0bee4bcc2848c5d0d7223fa2fcc0770512235c2b082d50aea047c2c186550b0e1b44005801d0032004c9048f351a9e13a42b1882b1cda0e3c35c8d6d1aee17e4498885127ae24da2fccf35018218a4204906711450b5608f88d700ee0a2406b838f0b0615d449c89491266137c2fc8655128a4504314882b106235a47368859072e21447dc892b1296))) (q (q (ReplayFast.packedGroup 6 0x19fca69474b8cfe00749bb8b588d9f282c33289fe8c331c340bf41578e82055a17ecbe7177e0aa45fe414589ee538200ec145003a004a0a2c9f5147a0d2c51e8145010a0bac4f182fd1342171e270837085fb051444d8962828b0bac0a28a3d069651c451c83710fb61f8c7368d970e96424c51d414593c60bac30c8a39147a28c40a282fd0a7e13cc02585550b8e1bac0708d4b05fe26e443c94b48c3328f4518814505fa1a0451d42fd93c61cd439688db04ee28e436f853f09e612040258555029226841ae815d02763bfc4608ed1065a030435886cf07ea18649d5858b10c6486c7bd88070f990516518814505fa28ec514804b0252048c1cc833518c1086610c87ee816b086405a45898432162228ac2190a2922a610c8de0839f0864a444097839e025a451c219190d144e28980968a0f141c04b43b984320ee243ac875012d009601280968fa708643e948a18432523a44fc2192621099610c8264897f086425f44078432101a2edc2190bb5165e10c859682f708640bd43ed87da025a44ec21924f9109e10c8426912b08648b1488f8432401a446c21922ad222e10c94be8f071e0c04b4885911a025a1f8c3f1012d053e10c814e90ff08647ca487da1e2025a43bc21921d921be10c90e890d308648e2486584324a9a430c219186d216e10c8a88909708649e948498432329a423ce05012d03be10c80ee908308647ed483f8432365241ec2191d5d20ce10c9388905b086464e48298432335a412c2192089208610c8df2903b08646bf419f8432067a40dc21922d1205e10c9090902b086496848098432420a3b1c2190ec50df61be8096900b4ab404b480384324a32368c6d1012d1ff610c920e8fef08648e647f1843221223c7c21920c5197610c91508cb7086440e4657843236e2329c2191bf9194610c88288c9f08646e546418c82025a31fc63f012d192e10c8d808487090c04b41bd843206f2123c247012d08fe11f80968497092c04b43418682025a120c241012d091612280968493092404b40b38166025a11bc237012d08be1178096846b08d404b42138426025a118c231012d06de10c81b6837308640dc41b5843206d2141c21905050a1610c8284850f0864143427984f2025a139c273012d180e32580968bcb086432d45398432197205ec219017914ae328809689cb193c04b41b18362025a0d9c1b3012d124610c8656868b08641a2427184e2025a056c0ad012d084610880968747194c04b4399a8a6025a0a2c085002628c44fa8a3d1452284c29c88330246189c27d8a0508a6051450f880b110e031c9f942fd947a1c8c90a8a28828b05144dc907f13c5051603484e51d3e205c0a2849105ce278c3588e3284ef14fc279804b094a1b2c8c786c704ee0b543ad80430e56107483a85e50745002e005809684ef012c5f186cf23f902ee02586cb231e2f8c7c34085810a28c44b180bb11b2237451e82771476171c9ff839884ef012c2a18f5708da119c4d08a0514260a345468a288177004c4fa408592c6004c5188085031628e43c789f4810b28c40098a390a120212058c0b1012d02169ff89a0802728c416e8a3d04ee02ec0c680131476258c0128085012d004e51d8963004a025c0258a390676515400988631426201c22f8602810b410404240bb85ba28f413b82fc810b284c32d80bb01090bf64d08a3b0e46258c012809700960cec0098a1313c604cc7268a2909e614ac51c82fd0dd61c74226845f0b9a287c8188a048a5713c4a2a86df05e63914436953b210d09de16e8a3d0096404c3f889e31342258c012835105f614ac1a7922521da09da3f8c025012e14c44dc81ad05de4f823f7d007228a454c2a2808c816b101c05a8693011e0cb23e6ca1f1fbe28121eac83727161f941ea47a9a18e12e4a22474b9b1236148c48a2914264e0c502458982023c7a2bec5430ec115d65d48b9704422da2298c025067e327228acdbb22a2458c2be416f85ba28dc28a834f05ba28cc51a8a310e463af4442888b1ca238d409988d3004a025c19d8e4d24764d6406f86b10a62141424084f710e6513c747911b02de0ea4089811501921d2c50e451585ba267c16e94f713c112d62ba84b50b11002e00585148a0f002c28345e5801617923cec00b227d188600586208f2b002c3fe456d801615b23c4c00b1d21035600580d48f07002ca76477180163c4a3b7c00b1cf11d9e00587708e97002c3c443f180160fc2322c00b0c891d060058e9a8e5f002c3a5472980163d2238dc00b17951c360058fc08e0b002c40a46ef80163ae2368c00b25111ace00588688d27002c6ef40cb8016032a308c00b0c21196600590768cab002c7a74649801638da31bc00b1da918d60058da28c27002c309460580163692300c00b1b19162e005858a803f002c00f45898b12180416e8025012e1aeca2a88651ca248ec2348a308c030b7451a45fb850217e61c081548bef53049a2821f0c0912d62c48025012e12d42cac06713cd162616e8a3700ce27a22baca1905ba15d42c482dd142116260128097096b1b7c391833b096915d6551806715290b7622d84670b1211b42ca828104f6519406f818f0096009404b867f0bee38f42ff8575020a2fdc6af8d71045a199c16e45f7850219fc233846d0b2a519406f8025154e196c35982dd940a284c50f866b05b9) (ReplayFast.packedGroup 6 0x183c0bd93d10b4a169c15185470c5e037a151c3570cbe05ee1ab860f0d56026c04c82a3067e09f400286430cba131c268817b064a42ba268c4c706ae183c355800501be41b48a98776898f0d5c30786ab01360264151833f04fa00543a6817b0ea21d341bd90e30d52097c989417b834e00942b08ed10e52134c26886950d3e0dec2e590e3058205ea151c33f06ae09f41c4831d05450d5e0128599091a131c1ab465d837a00922ccc4c7091a12a2263c4c7004a09f432e44c7804a0e3c2f2848d21e614c413d859917a91236861823d121e0094a418103091a009426382812905131e0128869290621bc1bd838704f608f40e684c6891b12341c4490f848e2304a4149098042499a44dc8090476226a474c4ff122a1c321cfc39f00e9239e26784cb090e239a43fc025022217942a1865fa5263a5a303cb371596089c5894137804a349409b80248bfb36643ba87f1099a197a0e7c04b0a8647aa0d0c809063d04460d0804b11d20a042328025290604440e794910d3e0a420e7c111034223a40e7869f2921073e0d0804b11d204441408465004a520c235827d0dee52442fe85a310fe4172088c1a100960a042328025290609f42358de90dee181c2988111039e4172303c1a100960a042328025290637a437b8607039e0e4a482c7c7121e08b41108d2091d311c4350804b08ca0684012948320ba06846f4814b004a09940d08465004a520c0258290839f073c928460788ca009402584712906071c7a384590a8611942018f4d120a1d3404c91428343068434f818f08ca0094a41804b0726068413e883d0049068613e8025034209940c78465004a520c02588e8822316b4088926910fd0686622838706fe09f40c78465004a012c30387c708d64e940d0460784fa063c23280252906181c484865d121f2f94486c22317f1242611682210cba34ca303c18f08ca0094a41804b026f04dc10dc21b17c904de09b8024834301f4a4181a10642181a483c2dd050d241630786aa829b06d40db80070299240e212948291ff109c2b98d7c8477053c002823a8907120c66348f98e5a50a487143cd869e0f3247ac6730ad923ce3598f43003d14160f28b16879b48dc41591490a0a140c1e648f1998e33641148c8291df023c1ff48ed81c2520a3c1c46529051d9e1a690ac896344bc84984b11fad1c161b08e4e88233da489d40578a7e015a078c21d01e102a600a80a883bb238420841c183ba07021bbc3770355042619981088caf20841234217842e195a2bec04b0af917ee19f85fa812f0d0404b46ab87fe0092348c2c50d5506a60d486a90b1519be3938e230cde1c1482b86e70d21097e1c0825e8e1344b43c1469d89a61d9a340d377003912861a594448867116421984fb08d602ec23286810d3a27fc33580c7086a1e6c07484a113b11a76070806b0d3a286c4ee83970dd6527487a807d17591a0605d845908d61194506869d13f9184e50494a3140110ce22c846b0176119447688ef08661a0450a443388661c2450344338e721d9403587091456184c21948ef91da4a1451f87478096150c396874691db11ac05d846513fe286c3138a0c894352740ad40bb88e211ac4ac846512b623bc02588ed12ce02ec94b895f072e04a425048ed88e223b237cc0c90cd61be2477c47112ca11ac4ac86df08ca256c22c8ca912b923b6232895b0e4611ac22c895928962572475c6550ebd23a635083928edb146c64545bb831616ea309c0c70eda28843408a24880f101c309476d818e288a37ac34f0cd61bd43b648e780c6007a472c04b107633a409481172249238e5d48bb70e7a2eca470c3490696269a46fc2f313c923764f18ef70039236e17689d691ab0864a4144a785de129a194c31906512306140838e879f009498d833313ee0f3c4fd43f98d62012c19983f906da23544cf86cb09d6269478b912e87f300944ca827313ea012c4f983f911821ac412380b719aa336473386870ce2336c36286cb0d9a09c4772826f0cb25414606426f80960ccc4f989fb04de27e246cc04b06660db44cf89a704de269246bc36d132523465798af905322bd21fcc5f50be609c402585e7265a2304122870f048e235c468854f093a127c1fc48d7809623040f98231004a0c3c65192cd091d207e40f8cba91ab012c1b6899f1cce2672468c1290a9d233e025819a919b04a445748c78c6e4e52461c34b13d123060258025032922fe3a981789177340c63382bd1ae522e66738c49057a34da0c0cf0f062a0c3c0c048b7931e0db44d644c7898e328a459c25919c110fe2ab843e854f2c9c58c82a716b910862108f789157336c6518259192505e60bc8cef1156350a457d259190522ae15e8c508f030db44f9474595e62b6c1528af48d6b091401081f5062615c440b85ec8aa3347c1538d3686db0db4455804b13c2058c02583331dee29a42a88781144d0db61a488b3115e22ac1b6804b14663bdc99d436d816e012c69f8ef7146a0ccc175836d0fba3944a7385110a0a012c3a288d111aa1ad451b48b3915619f2457c8ab009627844558ef700960ccc51b81391ea122ae1a4833309d604cc17590a284d719ac063826a913732142164879a94a2dac38b45df8b1e16d40ef85de902b16a424847ef902a50e23f1c2eb13ad0ca6194884a8f9b11a400e87cd08a24dda3e6c46908a2)) (q (ReplayFast.packedGroup 6 0x37a406b86d881ef03ac5b68f2b033e08140da851b20ae38c423680f68373203421c41b5833e04346d6419f9e562db40758205033e146c1c58dac833f37b4711418796422c3c1528ae281d739040c380eb253a11c40258bd3032204a405f895e830f061c27d8ef7016e19bc4f341879c823bdc19b89d681f31a6c9f240eba53a3904070819126f5039e073894f066e138a073c95506ce204a04ec09d12aa019c025819b1cc2253c1b68956813b012c4b0408185de1d22023c4810102037c02380eb013a07e40808bd907c1027607581870206233c040848101d6061c081895f04823e3401e809f01f2068c26684cf098245140cf809d04462c746e0808f24ae239c060910d01ce0b8ca7f879f08ca1c7441890ab0aca2cc43d98aa4813b03ac8a2809d01f209520cfc0f9041d061e0758481090e04148a780f901d6090401e809d1b562422075c0470902370c04e80810a46145c2168a0f008e12046e180ea813b1a8423a82430b5218cc0de809d030d0206040819f036a3b6c24080471b860a4a04ec10d29fd0206583819f0486068c292809d0d2a020401e8103016a0dfca7f4081833e090c11d8080813b067c121809d000a00f40a78081836a067c12185a901f212040238dc3090a13342608b1d01021b5c5b5871c810302041108ac909162aea04ec19f08ea090c2d481a30a4e149426584cd037207ec0f585cb24020cb4886809d0206240a0dac1b5033d02762938523013906d64018242833f12042438dc9033d027604e88e6833f12040238dc301f2067c28b82a30a4a06d43af937c844b265c5058e631405067e17081b501f212040238dc3090a121c26684cf047e067c189830f052a2c74171822503d62b2455d881b0917122c56742e1836a03e424080471b86121424384cd099e47b4901937d052a481c25e81eb294906ee4308240836b2d540da85270a4a0b840f58dc1163a0cbc11f883f294a08940dd42e18902121c6e481b50a4e14941709413097e16b4993832e85c3148c28b8481008e370c0da842d0a4e1494170822f047e0cba170c0f9099a133c1708b6b091a048c24080471b862b945738aa908120f4c549448d82462aea0dac1a30a4e149401e8241228a06d4246819f065e3704047881d11cd123607c9145036a09565968ae902862ad20dad4970481067e02586b5070a461207cc0f903ee225412040f983ee18cc0cf823f294a504c41f883d01f206d424284870996133426784c103760c4c187829505822c745628255158103e624080471b8612142438b4901f22ad49018b4d052a0b041e98b1b03be29e20dac19f03ee08fc0da8005279e15c411283ff1639067e0fb86330902121c0cf8dc90919067e29285170b5a067a246c5230a2e12040238dc303ee18cc21685270a4a121424384bf091a0a5411791e8897f145c2938481008e370c2928523085a123425f44c7811e007a023c047098e321411f44c78902011c2d784850a72131c36c804709024144292887c8a7314e402381f71ba114e65988001055e2d6a269c19108da0652263cc85008d12fe117832e891b149428b8761097e0204901848d045a2b3a25fc481141e28b4338863106722cda246c081240608b455d848b15910bc604e801e855307f438e42a381020a8c57582ad165d0a8e15782bb15c1098e2938525090a121c196832f06ba0a520ddcabb159e0aa456140f995d22d4c1548b22808f098c26584c101f20fcc3518b6b03f600941178243163a011c086828a808f0f2c55e8aff15fa021c02340f984c60f2c01b8475292e07e4012822f0376042c58e858d05462af457f8afd010e03e2151c19b08d60a2a131c4cb09823e34120949707e5067e3af939a830f01040fb8186831f07ec38e418795562bdc0a18ad882f70094151817b06fe063c012848d030e0e14000822121e634a42d48531033e07ac69a82631a19086e2ca8a3483ab28440528960831f1a840bd837f004a063c4128187091a2f945fd825d17e5063e01285a9030e05ec24683850435061e0bd848d004a183c0c78189098e134c0c385e50a7216a42ce838704fa41ec3e789bb029e12fc4b2806917ae07545b2418782f60cfc26992411d4a0bc40c78353031206342ad8025070e466c0c384cf0ac218bc3114561a33621a42b04623804a09f4298814f22a620ea269c18f06a6156c30780250b4a14e43a8919b273a176a263c17b070e183c01284c70a7216942ce85a902f6063c0c4848d0a9652541c284d2898f05ec0c781890c1e1234012833f098e5254311917d27a216742d2838709a5188e0bd818f031200942639495091a0e1c311462f8a8e176a311c33f06a606240c6855b004a2024419872d04fa1a7c7e98531099e134c3a88622898f0cfc1a98189031a156c01284c7070e466c83d88090ea2448477f88f8898f183c32e8024831f183c0bd8025098e063c43f862f292a197c32ec65d27a1197e263887f02f6063c012862f292a183c622817b004a14e432ec3870a9518be263862f0a8600942aa848d0c872b442ed462f898e012c307817b004a14e42d485a50c5e0e1c41d462f898e183c01285390b4a169c8fe9153029d166658b8b190a5d131e0bd84c70325158670c923e89a71f1c3e7822719ee342c268c6fb1a05131e086817a86af20ec08b8ce882f700940bd82a38d4217920bdc02506ae) (q (ReplayFast.packedGroup 6 0x12c5b587f1029e0ffc21f80a700be0b8a053c541014d04fe16a802f004a047c0db881704fa06b40258c850a86099c31e845f029606f40038003031a02dc2aa844d03b212ac36b8f810af61a941e484db064e0d4409f41d986b619220d6c543029600bc01280b7009605ec3ad813706d613ec1ad419f828200bc01281b70296205c64280df05ba012c4548b6b14fa19fc36c844d00be24140f0411f870e239408f81d1023e067c012814105ba520c2a08f4c833f00940a082dd290615041bf802f0096155449286d927024e6c353884b064d04de025854311d5047e025811f02f606ac0e7802f004a155449286d927361a9c2b3884a823f00bc0258541023e1b54255910723d61d342a08025009615544258136823f11942a08387025200bc012804b09f6067c0d685e7023e00bc05b86a9270218040e741ad88ca00940a08906833f02dc19e871d0b2e1ba4177416f924a0ffa027c60f092100be012816f111604a40a0855d03b2004c0d6804b02de16b42d485a3004a3214445856f05ba00bc16f80df290609d40a5804f033d0b8e012948301be1d6c35e81e085bf00bc0a0855d03b2004c0b785a90b46009444585710ade113433c80df024629fa017c1410aba076400981ad009605bc2d685a90eb6168c0128c85111615c42b782dd01be0b7ca41844d08be19e4450802e85bf00940b7888b01be05042ae81d9002606b402585ad0b521d6c2d18c850ae215bc16e9497070e09d4226845f0cf200be62e89870dc21b0435e802e84eb1d6c0f086bd120a386462e41d9835a012c0b785ad0b521d6c0128c851116050416e84650222037ca419495025207620f0d49503b316cc19d8a3e835b012c0b785ad0b4600942b98571016e3e7c27d872f0e2e05341c3837b1dd615aa0b7c16f02f6169405b856f0ae614e41d3814105ba0094472814b050d05be2b88025009605bc47785bc82df0094093c04b0725017e0fd927e8043008402f838102de39840ec83450e5a0e041a288b7035a320c6e98dd1107e52943198bd50eee333c8c78f11024e33620ecc0e1048e0914118823f190633646518bd50056021c051c0a3238505be02f83810042012c07d8faa80bf0084025805f01f60e147d5405f8dd605bc0ec835124e60b7c16d871d00be46f20b7c30f00421bdca3581d9067e0a04460806702dd076617181e0804308542b08e6100420e041a28247048a08c411f827519b2328c5ea81d9238604a43e884890fda20d4667828f893e126c88e825283b30e0410a85370bda320c45b926f058233540ec8c9284eb13dc38888cc8043085401084f702520a3c13a82e390f208fa147c129042a52948c84021842a1bac0108718842b012c1c2819a80435294010835903c33984025848d190632ec8c888b7051e07846468b88804339842b086eb0e3a0d0c2cf94a51ce2178c03e8021004a02741718b88804302dc31a834506a221ec2c586d900420c4ca66821505b6194435943438d3e0d0a2b0c33f298914e6322817a8a6f012c0cb88ae814f0fec05343918eae373215ac34507f10a763c7861085370e4414e8c39053632aa14ec29d056a30a2299c345046d14960258781133d01c62c880708a2f19f419989d713ce14dc46193f489a707dc41f44bf897e4b2a1c8cca5072230aa25fc36d0246267225ec64702f5026e0818168811b0584046852f013617da255c4812685125e24b8b5716320c4c58f448d832a207a245c117061e48143ba44878246283a242c55b0096065c5828af305662be2179c2eb05e627da1e7c04b13e60f3c4fc447791ae275a0ffcff107fd04ae02081ff073604aa23ac0bb12d103963cd80e4887f491c62e801c887314bc2cc82bd15d901c61e985b500e217821f0c7e90b6a077c8fa432986220c4c19443c790fa0e8c13040198a8613ec025835b00321b0c005438b9bde3fd20abc0b70d8a1b340ab83c70b150dae88386d727a212aa030c06100be407c943436786d634da1a7c6090c6d0c861a786f885df1954300875e85c703844b7836d122501be235806e82b720b42b1406f82b62564037832085c3255c05289ec85531bac27d871c85472cfc58b822916a906160c287ce852735541168be884ab077c63740e792ce039c4b4420f8a661eda0d4cd0319c2077c5c740218042327c580888c833f008447e418f9a1234d410e8bfa830f1f2c3ec87c90fd60f4c708862d0bbd01c61e98843108a1fac3c68e11014a01c20a0ce3f0de61bb4012804b0e660d5492381410c2a0ffc2fe8015114d050602583550e6638fc37986ed1d310466012804b0b7903de1108ca281d735dc37d8d6e81b739040a0873320ae036c07b80b70dce14fc95e86c50cb1036e0cf80eb0516036c17f814109f61ccc82b80f71c461b9c0c393650d52046421f4187833e03ac145814109f61ccc82b81290dce063c0258187087e083c86640db8dce13ec05b819f01d60a2c399905702824a8c32c80db01ee19d433b81a9031e012c094811f823e312a0c7c1f7031d05060cf80eb009653fc0a08e3d07da11dc94e84d2830f061c12a8adf056e2c2a12ac2a1053e2b720a0c0eb01ee067c399905701ae1ed40a08de90db1031610380c484473f44154420fa8d605dc0c841b58096546a0cfc4fb08ce03ac0cf860b021a38f20cfc04b2a3603dc075845b021a36b428d90570f6a) (ReplayFast.packedGroup 6 0x47c046802500a70e140b440358702014c0808035061e022464c403580a6233c97a80350bd9014e01a803704060e0402981fd05fa0c3c044830c80a700dc01a80750702080c1878bf3011a2f9418182c128b100d601a820307020c3201ac38100a6457c01a812d01da37bc80e81290042044c27b86e70e2a136c1f2807a81db00dc029820306061bac1c6921117ba3f4423e800f0255014e0fe8053060204a4010808906c20502029c3810e221c2c8af8035025a014c083839e80a7457c38880370e1607f401a805317aa03b46f78135024d04b62ac802080a72c241cf40378216052c012812d040600dc4678c991612014a01bc037011a052ca09812d04060094085804b032e328c2f6830f01123324182816f85824b3201bc12d0406042c790812d006e012c0a580250216066c0c094130bd904b60a580250216504c09688cf103d04b60a580250216012c0cd80370296091c012816f0216504c02581ad232200d408b8de5025a478c2448cd5199e336464181e3070506b601b8e611bf242dc12d4037829600940b7810b035a080c01b830c835b052c012810b2826233c126414ba826027c04684a90295067604683668297504c046809f0bee195c04f9413011a042c14181f10bee067434a818f02de052c10e88b2833b504c046809f0bee05bc085819d0cae052c10e88cf1905067604f9413011a042c2fb81ad040606720d6c283067e17e20b7c10b2826027c046816f0bee081c34f8bdb0506067619f815482df0094103810b0d460a2a0a5c08d19ce154469b88b9022e0acc6918cb319321a441cd4037849e00da05fd4d1060d02360468230817b2d742cc82bd15dd023604680bd104202fa05ec08d070208ec05e8313067e30fc0ce8154817b02347f8814e811b0c4c04680bf02960d8a046c16f06360c641888809011a1d8c2d680050fe20ffc6cc858100421b4c36b875522860ee2046c80902de0c6c18c8311062602dc0d687550112450c046808f03ea15c42bc8581220e12ac3b8910f017a36ac2c18103093e1d12046c31102de06b4044875510120c6c18c831307423b4488383ff22a64a7c08c808c835b0d140b7c19d071e0cfc1c283810626207c0dd889b0ec61514002816e833b0c4c1c0838504fa206c0ce83ff1fe2153a0cec33f0ae24e6c492827d10360e141c0831b062623442a7849d065101ee104807a829702fc1c080bf06260e1414d80bf033a009205fc311011202fc18981ad0536052c0ce8236835b052c0fb830c817f052c11b80bf033b192c0ff40bf821a052c1898237033a370418880bf05b606b4642834500960ccc74382e1290a075454891ca835b052c11b8345033a027c0a58237033f152444d419d82960c6c189819f033a3c4486182fc833f14cc0a5419d82960c4c88a82fc82970c4c025814b1e1a0636025819504a5052e18983071a7904de30a8620811351ac010407597ce2f741528bbe80a700d4012807500fa022402983c30dce008208ccb25162e0a945764021809604647858109016e00843898e610a2d046608480b700421c4c77f85168043008408c813705ce0bfc4ef804b13c20ccc8e54137804204a409b814a8233008409b81290232052e1758c5a804304dc094867113ae008402589f313ae30ec0cd907f13d61f347e489ec826f0ccc091804b144e4b2c995834b1ce504260258195021204a425f8c3a821304dc025819502120d1411f8c83024e30ec15e88d904dd04de0a08137094a0d1411f4141809606540a084a5056a22ba0a0c04b032a320c0e984f709120a3c667918f068a091c1fc907919b2094c2048df117a904de020805f0ec60fe2093c04b024e04dc08c848c826f008485b412780960654126811980420c0a084c4f70d96151c8c7911d1ba2094a00cc04b05fe029c3fa8018817f07dc13240a785fe0aa2050c08f0fa500de0508716805f169402740138096050416e8013006e41040178025290605ec23f402f802600dc71e84fb1bd200bc01281b702962dac19e4037806e009405f833b0026029c0848ec9247a26f2084c0131bd2050416e80250daa04dc25e8286814f004c6f4814b006e02fc0098de9005e04a4472898b021100de01280bf002637a40178427037a06dc40b80370296037c0538123033a08845dd40bf802637a401780250096046421380bf01bd046608c80131bd200bc012804b0aaa049c36a84ab026e150c2ed90f2824f012c009812702f610746f482d2824f012c0098025052204660178025102e047c0938118826f004c6f4802f016e1b5436b857b026d04fe2de8024824f07d40098de9004a047c0e786d5005e205c0258581024e33a41c494191075049e0098de9004a050416e814b050e050416e87830049047e212817a8027004c29f84f3024e05ec20e84a31fe2047c012888b0096053c8794127802600944458127023f004c0a082dd004a21241c59482802700bc0a082dd004a012c2ae80df0252047c64281b7014e09f40098b6b027e017c0c6819f112e1a04226817b05c631720c6cec9027f00bc012811f036e04a4053804b03d60dfc5b5881704fa052c642818d0a8606b4133874d027e36fca26418d8daa13ec19e40a7805e00940db827d005e00940db8817014e06342a1889b035906360178025037a001449286aa814f05040178025036e06f40028c8505ba))))) (q (q (q (ReplayFast.packedGroup 6 0x71a050c01d01410c9e00e92ba82b700740ad42a3803a0a8a131c01d04c50c6e00e83c6824300740904319803a238a18ac01d11f10c4e00e876c86230074783430f803a21da182c01d10810c0600e87ee85fb00742ba40b5803a02d217cc01d10090bbe00e85128017007400542e3803a21d216fc01d0f8d0b7600e83b285b700741f642d3803a330a15ac01d0e110ac600e86c68553007492642a7803a211a152c01d21150a7600e871a853700744bd4299803a4ef2149c01d0e610a4600e8e6a851f00745664289803a44b213ac01d1bf509be00e8c5284b700746794251803a42fa127c01d23a5093600e9118842f007410b424b803a3992123c01d1885091600e8604847f00743ae4237803a1d82119c01d0ebd08c600e8ba6845300746b241ab803a06aa10fc01d1685087600e8c608437007465e4219803a2cfa10ac01d15f5082600e832c83fb007419541e7803a2e920f1c01d1721078600e832e83ab007419341c1803a2e520dec01d071106ee00e8bf0836f00746af41ad803a352a0cfc01d1acd067600e8c16831f00746ad418d804a0cec10d4189803a331a09fc01d027d03be01280ef031204ec203404b803a012c94a41818df634da0b7c38702ab0074241414b803a0e640a5842521e5052e00e85bd073105060818135803a43ca096c01d287104ae17a82f913ed049e00e8e68822702ec4df4111803a43cc192802f1d4501d600e90f3029e026440485490e5a16641138ad30c85008601282930042206411680751765013601281d303f607ac0fb8111052600860128021045a2fd45fb8b6917be01340c381c080432ecc01081430cb631a2088c02502f616a42028111033e013a088c01d0aea34ac686810907c23842084cd2f04422fda083c1090026041c06d89648213044405e810788ea255a080c01d1751000600e800081e7007467f406f803a01bc5248ba881cf039c4b040ed80563eba075c01d0b8a03cca9381aa81970f2c3fc40bf803a358a05ecef712a902be540806714e1028e00e8cc0813b00748ec408d803a1d6a044c01d0c0e08a41168abe810f00744784063867628d201dc03b0e2d014e00e85bc8077007402985f30fee20ec01d8357016e17c42f185eb080238bc04384f71c3e135437587410c6a223434c881d0202072c30d8063098d021e00e85f300a61fdc41d8357229d014e0298071803a0e4a029c5f31079012e01b8d33045a2f9201bc221121900d6065829c804732d42c38b7c80432ecc6b48d6f17f234740758070803b012c00e802500464a7401040238096008c01b87e71dfe012a011c01d004a023454883071a460074123803701c200d46aa8ba3004609145f44023810e008c051404b803a009402581091dee11da025c01d0682007401281070096265429289a51202269c77b88d680970074012836d06820f3a00ec08d00a60d1400e809d015e02fc02580bd01da1d4c401840f033a34f41598315061e2c5c1c8808910521344083c9a306da27da076c0af013a014c1a2872d011a17dc32d87590a8e04a2025c0af013a02340768053009602bc05f8195013a0234401836e817f02bc04e8053068a00dc05b810702521c4c17980bf0179041e02980af013a242c730802115220c1c05e40ed89a617da05ec08d05122fa46918803046502be08380bd020e027400e808d0d4202bc30693d10b520dba057c10700a603b41a283150ea61d5c39680af008e363a083c10d006d03b601b810d00a60d1439680bd0eae1d4c45f87fd03ee0a6a05ec08d02d1027605e809d006d02f600e8053009602f4128855b032a2c2205ec0370206014c1a290c30ea622ba057c0bd020e14ba00ec053068a1cb42a4801d01da430c20c8753015e22fc18a80bd1bea041e21c8b5a815f00740768053068a1d4c8618037015e1cb48a28df1022a0a9c6fa40ed806e007404ec08d013501ee3868fba803b00dc0298345013a1144046807b0bee191c0298345011a17dc3a9872d006e00747f3848b03190076046801d0cfe4ddc0c7409d80f6014c1a2808d0bee1d4c0ce840f0a921cb445f8315082a10e203dc053068a00dc046807b0ea60246086816880f700dc029809d068a152428a81f70e5a1d64326863d10060244187807a813b3f9c3e640918096065414d407b806e02dc31087cc80a7023402985fb006f085401b407583ce35ba01bc037006a02345ea8ca3171202740718c0d00ea0dbc641824719b2470c3e887c1281a484c9998e0319a901d611f803700ea02341a28169190a2dac1418753100607dc38b8e870eee52445154075811a009419f816906de0e04319827d02a900de01b8025109237bc03a8385006d01d6012808d02d2430c1c09190806f0234025819b006e01d412590c302d101d60468ca3009622bc8c885ed03020c3c247808902de0c1a01bcff1111e091201ac037048a504c01b8075006a041c03d8101068a1624a41849702c21cb404888650a9208642cc82b115d901ee01b8101282600dc03a803501da0d1403d8753090903b6a098075006a03b2083d413006e01d401a808d1666348c67b821f1aaa040403d80ed8cae322203dc3450e9e235201bd413006e00d45f48bdd05620a645df838d17cd01d601a8037011a02dc012807515a62fa4a098bdd06ee0acc14c817b17fa4fc43a98315225215343ca815480eb) (ReplayFast.packedGroup 6 0x944b24087822201bc0b18087079a0cd41cc84dd142904460378163010e0cdc042d2fd147d01be0378085231220ac089811f29c6044208fc34d0d62391a089d23712cd02166c3882b010a044691b8954810b01bc1a694e30d62391c1ed406f8ece20ac91b92c1112234fc4b1404d80de26dc042811f137e0d2c089898f009a254491b84dd079a030c41589b1137612c46c49189022226f2026c01300de26dc042811f137e044c4c784e1115a04844dc804d136a0dd44dd8d3f271a26f2026c0850226263c037811f137e26dc271925f00990486089898f00de047c4df935b136d044e4d5801300de3c32088c9af270626d2042c013135901be009806f010a26c42328111137e0a1416d41118026044c4dd8085136211940884113810a26c423289b901b611344df846708be26cc4a889af0cca10da088c9b927d226b2042c01300de26b404289bf01b626ec088826f02262544236870305ee0c346a84113810a26fc06d89bb022226e403781b50c3a1e642d288ad02420fc431f86610c6e1a2c766885f068e1f9400980db137651fc4d64085810a1164009811301c20a2a089c08508b62542042c0130eca26b42ae89b3026e044c4a8808508da19944d7905f102220344d587bd111251ec4c7834d218904de4d9812100de150c39682330c3a0df460589b88243004c0708282822311944d8806f08d626bc4568799036a0a742b688f50d6223dc4da406f823e044400989ad023e26fc037834d137a1194089846b136226bc38f8459136501be4c789ab002626f44d6811f1dfe51ec0888459066e01ba08fcef71355044600989b9135a26f44df833728f9040e00989ea81e72b6c15b8af281df03bc10e409d813a026a077c2bd033d02d60098957066e259a057c01313d60cdc50440878026021a050cb9916ea0a84080409d85720adc636409b9a1603cc15d8c46811f004c0cd8188810f065c0c4407580260c9a033c013050901361a685c6807b004c4f640378206021a01ac10d06dd00be0098562804b4bf401280130a124afc4b4402580264132010d3d706c204dc0964013802600d40108035004a00bc04783ff0ae2205a017c02f004a047c04d4035805e00d41aa901b1b321bc4082802f006e06ac0bd8451230100de0178281004a2b1c086845102f608aa01ac025006a00dc0bd814b0a9208f4027403b9576089c56e4037805e041401d4035805e009401b8035010e040c0384035805e0094140889d006a183c11e814f007a044400a809904bd00de01780250282055201ac02f02f6101425a80130502009444f827b1c1a02bc519806703960c240c68120805f00dc1c3809d014201d40268037006a00941158287029e227401782fb002a0a54129409d8d420274050c04d006a009411e8086813b00d4115802480eb00940268063006a02740bd8549009f013c03a821e813b00940268063006a08aa031c72d047a0c44a41404d806a00dc0b78024806f00d4012803700a601340098037006a00940c98086809b018c0098037006a00941a9815d00e22124000804d0141018e01b8035004a1cb40774037802600da027c09d029500de027817b006a009401b81bd00c6052c2a480750432087c0d040638d4200dc0de804f006a009409a860f063a0c1201bc04f006a009409a803700c602d48948035004a183c0ff8c88816b018c1bf802503aa183c350830480c700dc0bd80350c9a18f42a48e9700c612ac3968549029600941bf81fd0a42212a031c17b0a92018c74b409d8bb601d410c406382f618f401a814b004a194c18e86a900ba064a027c04f047a018c1bf81d480c7013c009803702f600d411e814b083210ac0129129013a019c03181ad01e60acc0cf409d90921ab40c9404f804a00d411e8154806f053404e8025006e09f42a5804f006a04d408f809d806a00940a1813f013a156c0ae880900e20a8c0fa84230c2d02760a1813f004a202401a8071013a0a8c211831f0169050e0129483028504fe01a813e829b00dc01a80250e5a0534077c31101dd0536012817b0c7a052c2a481a71d2e076426084c30bb500de01b8358807b152c2484037806a009401b803d02f6152c31d869f097a02dc3a0871d09ee4e040948cae8287009401a8070807b00d4012803d270e03bea418070807b0634000403b80e2009201ac0130042009444a803506a2009401d823910b6058401e81e10c9e0dfc0fb88ff053500f601a803b004a00f411c837f04fa1cdc40a8168807b00f4187802481bf02fc0db8687045100ee0098020806b004c0108239006a00ea05ac193037900d61268025109200f40d180b50a52075401a80ef0d5900ee0fb81bd0026064a01bc7170d3e00ea010c0010042037c01b8025029a01360338062806f0094a4b8001190a09f417e804d100600da06fc025292e0004642823a8043037c0129497000232140108143004a228c132831280430094401802085fb0094a4b8001190a050a06fc025292e000464280df047714c41878041028707dc13e8025009a083411082fd17d2050c5df40df81be0094a4b8001190a018c033823b26fa053413e804d0442279c3608bfc8477009401088030c6609f40fb823b102a0754492837f05350086012949700022dac6428329009637040104329804a0dec0fb826503a9007600e909e84cf007413341c7803a)) (q (ReplayFast.packedGroup 6 0x154a115c01305e5056e009815a844b004c17042218026255a10fc0132a3d086600984a6842f004c3f141dd80260772106c01306f107fe009876883eb004c1b241df80264b2a0ecc013049d07560098282837b004c1454195802606520c8c0130321066600981988373004c18341ad802627ba0d1c01313e5068600989f8833f004c4fd419b80260c320cbc0131329064e009830a830b1b7c35c853b0e4647fc80741819706079412a417b99062e2499981e5237a3352073c01301ce255a07bc0f717a904263e782df044206140c08108811f0cd4047416d802609e4139902f0336059c047416b80260c5c0cd81291775045e2a386cb047d010665d818900820aac641404183120ab40c480b7187640747f88041003e045c14b8cac82cf059c65d82ab055e0ab46418cdd287e30ea0b3c013009a0c0c0b38c83053e0adc6568c3b022e0b04646933282cf004c181830d009a059c61d82bb05423374656870f073a0b0466a8b8903be324a0b3c01306060c343758129287e3d641cd407d89c252da02bc17b1442059c22c816702f6288403e844d00ad01f60cb816a80af05ec510816708a605ac0bd8a2102ce28e40b689650326268c2ab807f006201ac52089e50cce04ec0cf805717562adc5da85690ace05cc85c935c80af05ac0bd8a2102ce28e40b68965142a064c4d18031148201f4333807f2046015c08e86dd2732221c4448fe90f3e21647f1944880fb004c0b3816b02da259451c8a1500fe067c2b4807d28ba05ec5108193134600c44f2813b1482199c515922f072e2d2c6b590b929fe07e4153419f942a059c6f4929b145648bc86841938692030c331845300d601fa0b6c16702f6116c510416782da268c0b38192832f0d2c3bf419393ca004c0b6819b096505b6519816b069213ac09982eb239d059e0bd8a21019e3bfc4f240c986920324334932f02da059c97884bb0a1e4d7a0bdc17b085e12dc3368a4102df0c84288816e831b03043bd417b82f6268c217866d0cc24f5a0bdc9a302f606340cf8a38831b06840c68a3302d6065c2318a151132064c520419782d61a140d08a33085e259423c85490d2e4e840cb8a40834328cc217816b147e067c51c81a114820d2c7379360833f0634519846f08c225940cf8a1483431a140a1419f818e170a0cbc8710c3a0aa20c9c36102ba1c9c2ad842f080a0fdc13a8ed1145636244158807109a27920c6ca3302d601fc01884e714820d2c20891830ac905ee0c6817b12ca031c7d990e500fe117c50a418d82d6268c40887d7032611c4235803112ca01fc52083bb069612840c6826a83272034444880710a605ac4d18a3902f625940c9845f00fe00c41dd8a41094221c442887210c3a0c4451f419392ca28e450a816b018e48ac51f880710a620443eb88710c3a06d4520834b0f521adc0c6c9e50e4208340ae835d041105ee2dd89a282df0324190931f1fca14343dc84b9037105ae00989f682d3117c03f416188d601fa0aac3f70776175c7e2414d821a04145ea414b8e5a08ca0a3c01311b5050ea28812c82833bdc09fc01313ad04862e984ed00d60bdc20b86ff0e7a477a018d02127ae0d8426c8fd3006204b2081c361051236649bf8021019e035a075ce9301d503e633490991046214c28088071aa502be1a48e82810f1ac42be407fa64a02bc07c810300fe38f45038149024101fe07c812102060bac0438a07140602bc1a6833100fe3cb450040af8282280c057813e8283050407c8de88283184c0814121932e39844ec411f828e4d42088c37120ca317a07cc11f01f204440c58121015d0446009899701f2064408180e1017628143b282eb27da116c36740fd8032013207cc11f02061d94501808701f2281c50286670222265c11292c1140220ac6c289fd066a02bc36580fc8223004c08180f90336276477f80cf0221047e0818141023e28140a18a0306962204a3a84af0a064e2a0a1c1030282047c502814312b2062c35f89968287040c0a080e10242050a08fc103023e40bc05d846501c227f4a4180a5037505064ec8103027e280c0a08a050176052c1a5818e8297040c1ae81438cf6265a0a0c10328fa282209fc10314121c8c2ae80f928ea2812090c5430e5a048450281378d4208ca090c72d0a86048450384fb29be04a4500812315da1df44ec4121a7d2040a043d3e9010e281207cc11f1412021c5038a0301f202bc9fb8a0a823f021c50188bd140e0a4469f93b1140203e4505834b09be0f546c44113869651c2043c6f7010e058c9948112810f047c4ec89971eca4b4c0438a08823f280c505834b21a9044e0898a071406282c4cb83cd12b1044e5038113023e004c1ba8996823f033c77f89d88227280c50389ff0226058c0438a0b14120a4444c89fc8227282c4ff86df132e032437a41118ab627fc089882b106e201c08887e5141605744268217025a1de439983f507ee2b1c7bf89fd198a0b9c1b980af27f203f4768816a8227361c5014111a82a4f8a087c01329fd021e0438a03265224045054087810e1efc5004087932e021c08e840d05ee1f7c19b8372810f14fc17b848113fe021c1498f531415021e8ee8dff0b561ac445e8465140a021c44390090042282a043c4f30a7e15ac0c5895905ee13c44138e9f211a402c2e489d9088e043a037c0130335009603780870eca) (q (ReplayFast.packedGroup 6 0x2d207fc0ff0169041608280b481f703ec05a410b821602d20c5c18b0169088613880b4819b033405a40cf819e02d2056c0ad016900de01b80b4842b08848c8418180ca0602097c12f037503ce07982148153069c474401b803602a201ac03f006900660198018847b00cc18d423b80661b42017c033005d08b610c8310812f00cc04b422780660bba112c0330c7d086601983a283db00cc0f641ff8066139203cc3cb00f107ae1e5847a83cb0f2c1d741df87960ed20ebc3cb076107561e585fe80ff0e9403f41d1889601fa0d4c45500fd06861f4807e830f0fac03f416f88c601fa0b6c45700fd05ae1f1807e82cb0f7c03f407380e601fa0b1c5e900fd056e2f7807e829f0f9c03f414d87de01fa09bc3c100fd04d627e807e824f46bc7d6400b8066002a087c3390001042601983f10551040e0d481d703ca1e4207bc72d231e129402182d281df38f422d8190819300cc1cc409d8bea01fa04dce61133d026603f846d016902462a1803305f22372043c6df0776174c276868320723f144138721010d006605b801880c301840e6408f88ce02d2044c4710169011e0238024810b1c84391802500660df203ec66b02dd01c600e88dc80cf01142d791750066090c0a540638ab21bc426d405f809a1b2c0cd805704324a2a027c2c50585011e00e8056807710748364035883e375a019c03300be1cb409b4033821e00d40198090806b00d4086810e806b00d400090c3006603da01ac03303a204d2019c03300be1cb411e82328067017c0318033113645f2019c05f0e5a018c0008809029e0264002860f11ba00cc01a804710963b440008ef5066a077c01d40478ab20a3c19a81fe8067017c0198615235e1cb44258047009e0224000404fa35e017c39686151096011c01a80d70066013c8f0403580be155c08780350e5a0414228800100ce1854425804701124a4c11f4067821e03fc01a872d1012155c02f84490996176c1194035821e0414087806700e207ec01a4071826a043c085845700fe04342288dc50095018e0a5805f8a86017c086806e80bf018c000822d19b2017c350810b021d017e0318001044e027c02f8135171e466c60780e3016a0434671405f96d616a403180010ea2027c2a486a123c2017c0ea810d01ed017e0fb805e80c70534135806280bf017c084805680c715240a6948300e205340ea85492906151c82881f903d607ec5b481d503a61524a418bf517ee2fe45ef81870b6a46ca012c9e700c6009402b809d134a026c04781a1069a400c36f80b500fa28d422c84651446431c50b407d813a26940d08085004b026c77b8a430342023c0648a35013a26940128331145900960d0808f01363bdc52180c9146a02744d2834d02662c5403e804d004a059422e8a2280fb068404e89a501363bdc521808f019201f451a40c99cbe10ca04ec08f1cc1026e0478a3b0136288c04e932114850276047809d134a395c4f3409d8136288c51d81a1013a036c0648a34813b015c04d8a230342027405a834903423ec43ed947e813b068451d809b1446027451a80ef01922692077c08f12f902760d0808f01b6015c80194f11349026e96f809d016a28ec52180ef146a026c2288a1681373614415809b13cd03be04e80bb88b602d204dc08f2582026a04ec1a105d6279c04781a11c4e026e73089a4811f279c047809b1dfe03040c5835d03423bdc521809d00ae0bdc91686df147647443c2409d83420d2c17583711a9a1f6c17f88071cda06f49f9878481370654037802f1dfe033c51180c1146a08ec52182790205023e4d281a105d606840b181950322038404788dd21fa018a047c0bb00c73bdc521405381360274077401d82da1a8400e86cb006e014c3968127011d014e430806300a5023e047822502d5012e8528b88805f00bc00040378d4209e4025803704f209fc0ad404b84f201c413c827f04ca012a0adc15b000109ae350810e84bf0fcc03f425588c201fa100d0b11c860802110c5ed057e31e415b8c2e831f11bc03f410788a601fa07eced31b0d039e1df807e816b02d411040bd81b6015a05ac0fd017a25a436f805712aa0d2c05a80e7020e237417582e512ce38f40c8835d031d03f605a80e7020e2374175895529de3bdc4b440b5816a09544aa80bd12d20cd407e40878dfa187404340fd9122039c07e894f01ce041c87e88dc81fb0bb417480fd00ad09564aa80bd12d2039c12a835d12be04a4091949281cf02f4073825f017a0884448826b11ba34fc4af829112b625a44b0889912ba115403f8c4f0d620072135c25f0e5a02f4110896912c209ac4a7907d1cc6045c4af426b80de39844aa425f80ae02f411082ed12d21b7c4b084e90e5a0d2c9858e2d211a257c3588547047d0956083827504be111412a425f84ea097a12ac25504d509d6018827504aa01fa13ac9690696041c46e907d11223b5c02b827712ce2144444880d089a25747d9941512a909ae03f810711ba25a4448825f04ee526402b425f820e23744ad815d09e614fc2ad896729c2097a12ac15d020e237429f855b1122117c4ad825504ee05144b3825f8c520cdc05f4255820e23744b493e900ad093e27c807e849b06d430e87990d6229941b886dd0fc23e3c42c86610d1508ee9f1882b1b0d04ae0da87990b4a3b341a78fa88027004c09542398026) (ReplayFast.packedGroup 6 0xdc02a8089008a0e5401c803f0356071c30e841d11ba08c413885d3044207541234007806e01140038039007e071c00e4039852206ac082841f2355007646e8055000e02240228003007e00e40d585a7083a09c40f28221094a013493b85d7039a157c5c1400780aa01140d38061003a01ec2d5802903ca001c362876f05320c741928df90496077410a821a80f7011402a8052803b0224030801d004a0154022841d0836104c03d817904a20a5203dc01d0b564e6c14c80f30645018602a804500f601841d583a900a603249c0829880c301ec01c800311ba02240228271044201342eb8061248607942b781cd170501860448271008a015403d823508e602b40d384a5075a032c03081dd0002318c15b8d0080c313dc24082210aae366432c86770d8a157c03040ad815a03fc0ae8055008a060c065c31d053102b60ae855b00f6084c0d380550112011413881eb0836104c1d581910dde1a741e280ad08823eec0c184cf063d02b62f385cb03de464203dc1a7006e01540448045015a007c065807b019a034c0f540cb834e00dc022808900aa02b400f8213053208e407988af1e1e055c13a40ad815a17b418e946b059502b6054831d023500de02a8045001a001401b88dd015a0884085804d0bae028c2d093fb03aa3e840ef81db0e1e4d5a051cc7d18660adc05140ad806e0014148800d01120114138841f035602540708c0d1712038c5ea4037800a0034022803704ca09cc026807902f5015602280430522032c02a80ad083e075a056c0cb00aa010c1488089008a00dc13880ad03af08440d54037801a00dc014856f1f420114139804d00f2073408140cb8086106c24d81d680ab010c14880cb01120114812802500aa3e8415c827104e601340368319055e30c403c42b980860154014856f03ae12547d080cb052240940448045006e1204239855700c32374110810b009a0af42eb8061170501560658043052240940128089008a107c209805504ca088408588dd009a175c065800124ea16842af85bf266501560d581a7204a009415c8273089e01340368319055e091403c8055129a01ec07a42b9857207aa165c1dd19910ae62ab81ab04a60a5658383228523169c148425b95a22adc0718ad681432fdc60d80e3175d022604488dd00ce0e54050861d0b4e086401481e5008612946ff80570d6208c20e7c5ab019200a20aac667033d02860e78066811340bc033c06711ba022422c8465004a011413986a1009a01b40aa803f038e100c0504155805216ac0de8318814300942aa803900860c642d581e5090214fc19180a080cf019c1ca8155011e11341674245812a079e02880d883c73f840d6415580ce00941ca81550176088402685d7048a18a429e868f10aa200420583f7066e06b20aac6850322055401f80670d0a00942aa8045072a078c35885ab03ca120429f81e7035618746e7823100ae036c19b815d007a067c0cb853d14a508c62e991870f25079e3428025008a4a840218039066e00f4314806b171a0adc5b941e382aa010c00380451bfe07949218573191205e445d82950ba60bfc02b415580ce009419b8025007a18a40f180bb044206b4026866902a9078e012803d0c52011401485a70b56019c12d82af00d62ec415c8b8c83830cdc01240678596019c3428025072a0b4c226803d0c5202fc2d3919324ee08d4014803905b607042e9805701b6067c3d88667258d070601c806b038208c40f3825903e6078a16dc685009a157c2eb806d03cd0b4e1658067072a06b41dd8025043e1b6c405880d1e962224035892707ae015c25780db1f0a067a165c067004a0e5404780bb007a06b41dd866910cd019e012839500ce023c05d8221009a175c12286290f624b12122ca0d0cd22312033c39500cd00ae01580dda19202aa033c2eb00d60b2a022c3950b5e01146e88067048a03740148465011e113446e82cf03f201ac08042cf804a0cdc0d684ef00d60eec3f940dd848a019c0128dd1072a05a40b081070132414446e82cf01b6015c06e8337059b00f46d981ac81bb0b3401e81ad243218a406e42cf91ba009415a82cd83ee0a0215ac19f007a1eec0d64245848a08846e842459ba201bc0fb8040838b070c0e286930a0e091416882b4858f06a446e42c585ea00f2161c03711b90af646e82bd00010afe1ec84ad07b90af6026802500ae175493a42bb816e002a159c16111b90abe10181bc855b04a403785ec82c704dc0b1825e84970c7412542a980de012a04bc0151bf2025a151c45911b90a863428190846f14642948236853f15bc99c429d84e2097a14bc3d3179d0a4620e8028851f16e42af428b840e06420b3c22102cd0a1e19c81a2850b044c50c40a5831200cc476802517aa0ce4052803c850706242ce859f19b21cf466e41d9859e0b0416382cd0a3e076405c852703f90a0617583370f4109fe379855911e509f6333834b0ed652dc39293e927321a3434586e30b1e187c73e4047a8624d84023427b8476136a13cc7ad0ff633f213bc46511b909d62d581de81c30384a40407981c201e2138c0e107a107ae07081ea84d7038423c40d981c203620dec0e1235106660708198832303840de406f81c201ba0b7c0e1032102d60b780b482db05b405a418f831e02d2058c0b10169099623480b4847f114405a410d821a)))) (q (q (ReplayFast.packedGroup 6 0xd60d680f9034500c68c4883110b200743454023866e04fa010c23f04ca008c30e88dd0b9a023c05a821900420094347885310ba201c7368d972316068c50e931710a21b6c4cf818d146d008e01180030162173411f8265016a023c130822103aa01341168001004a00c406b828e8063237482b86811aea1a3439f8853104639b40d18851146d008e2e6826511ba08fc05a808f00660094315868f10a621744038d972316287414383bb0cd210c42808688804316e48b640138422004a00fc05100f1004e34982f0800f067407181ba8007001c009816111ba026408381690342061c0a780450006007c01180310c7219fc06b80db0f5e015c01282cd25d233643148021133100c6003814f0026058446e8045030e0684001801f004602640838169072a3d1c2b58de9004a146c01880db0ee6015c36e82cd25d20bb46bc88cb133900c6003814f008a061c0d080130006007c0118f4702c202640c881d3020e05a4018402382c202640c881d3020e05a42b3816f00460a4c0a580318d02237406f80251aea2ed46848d710c5218940f488fb0e7600f450684a127d21f141de8c0080470a4c33f401f8006001c0098099020e05840b48165029e007c8b680230cfe018c2e087af1d9a05dc0b7401f846a09242d38003000e004c0b080990322074c08381690aaa06840b28187029e011400f856702de187446e8031119200d434081090f1205cc6e7403591922ed45fd80e3183e05c40ba89dd04f6373a018cc0b0cd234245fd8d351ae2164c078401f8c3a001c00981610132041c0c38cdb00621a0446591b08007004c0038161090202640838169030e1d2c04580d71bae00d4001401d8cd206b2001c003000a036412d4013803a0134009827311ba01140378039003e00fc0d18d87105620dc41887d50f46216413681ad0aae04fc01d8042807f007c0228039002601bc01f80439962086c1558c78807f004c037801d009a09cc01f835f0076155c8d78681160500fe00f8007003a01340228039002609cc46e89e11b0e22d4458882b106e20c46da87d51cda1f943d18859015e09b44c989dd06c207444f4827d13b500ee00381870342007402680450072082c0098165029e0b5c16882d909b61204156401f800e061c0d0801d009a011401c820b0026007c139803b00de0d1c021804f038623844078165029e1de439980eb05c609fc01f889306d20b72027c3491325010e1a38e4f161a06ac0548043232100ee0df806f0346361c41588370faa1e8c02f819703ba4374061809f027e06ac13487788073004c037800702ca053c173803b00a6015401c8d87105636d402f819703ba030c2ac813f25ca1de439981511dca07f456a804e80bf398409f403980260b9c0038187003a00ec029805500de00e40268165029e0d2c1a4805f11c2264c39982ff0ef20b8c02b8ee5202204f44ce807f04fd017e27f8e6109b2406c4f4405580de068c713899f1cc22782029c06f199100ee1738013003a013413988dd0076068c713899f06c228dc916805705fe278201dc34705ce004c037800702ca053c07e8b0716120b2409f403980ee234c144834701f900a618c812f01c6054a00fc0070c3a004c0c3801f0076000c0028029004e00e2014c41d003e124c01d83b7000e00a40d481870aae169c30e801302ca053c022805300de00c411a844102fa328c66d825d1991014e000805509b6014c30485c1229a0a9a02acaed056e2c5a029c003099a01bc66d82351946096412e8c9319920b64889401f802601bc00f80070026061c30e803080730664018c8851712038c606401f800e00a40d48013008a053c20e807f087a007c82a82350902155c2d38165006e00c406880b701aa00e424c849b00a500e62408dcf0a5e0ac411d874d1d1a01bc6be82528063147429680310f3a49ec1444037833222aa018c093001e00e200fc1910aae169c02281a503de016c01b80310126007c01cc159004d00de24c849b191100c62408df68053004c20e86a104d5008e2d391f6803b001c0d08187008a040c0228007029e061c0b281a103a6161427a801d169e141455b40138026001c0c381a1021a0114110804d170606045bc40138442013408680070342061c0a78045005200c42408037155a4a1c7128013004500de0038031090208840b6818f02ca053c00e855b0ab246bc34081dd03ea2d12018c0290062011421440318442001c05a8165029e07640e4829f039500a61108007016a06840b28187029e01142d580311bae000c01481d9039100c60038221034205940c3814f008a1204026802909ea0072014c5850099007605c9286800f001c0868007011201ba003c00700ae007435182730bb2013200ec00700ae015402288dd0ba6007401880291f4216ac45d4031803a0a44003805711ba174c02a8089008a0e5420d8037007200c403582be8063237402b8f4b10ae052c3468025041a00c409c8a368073015c46e85d300a613b41ca86b1039e4184012882f225d00de02b88dd0ba608840ea80a2803b001c02b88dd00aa02240228395003a0ea402986b10462032402b88dd0ba6418441784ed004a0004897873f1f32289a00ec007011209c400e822103aa00dc04682bc806f075402b88dd0ba613b41ca86b10b5608c483081e5105e017c012912f1515007611a800700ae) (ReplayFast.packedGroup 6 0x3bdc4c980051dee008c09f804f058606640528003199e27844ed90170186277454f930701d20b1c006800908125232011c0911dee009416182a301ea46c4011819c808b519c02240499dfe277201cceff027d00de019810f004900860029302803b00144ed401b835a19ac0cf4005800a0124010801b037a0a8400682770551006e0028021054200e2002c00500ae006c13b8169089a008400e8661255e214c42e88070f5a1fec3c581e2803b0084064801b089a05a413b8005006e015c012804b003a04843d593d71335012e2e992af1ae2214c10288071aae0bb40f1403780ae174c01d91a71ae201ac01b8bb4800b006c13b8169089a0014064809f0042036c8d3803b004a012c19b8228809700940d6821f033e01ac82380e48037032400d800500ae012c08e8025084a0084037818919b21cfc39e8337201a068a00dc005005e012402880b7289e1b14439804b0192009421180b3004201bc092811503120cdc34e813f05fe071400d40518252012e010806f000a00bc1208883031101260178002808f021446e4045808e2372021c68504e100fe342826a80771a14340403984aa237201bc685051500d6342829c806310cc46e402d8d0a0512015c1ed11b900a63a388dc804f1a140f4401f8d0a04e200bd49f11b90056342944080271a1413740118d0a45f2006c6a311b9002635088dc800f19cc46e40058042002412a802f000a14ac139804d00da1a8c22780070ade213c00685ad03660324012801f063100360d5824502050026003802f000a14ac2b78021001a074c0d881ab2a4e00240b481d123624f5c0224009800a00242cf8007005e14ac00681b1035615bca9380030042004412291b128664f5c3404011800a00242cf8007005e14ac00681b1035615bca938021089a2374037893480130014003802f0a5600340d881ab0ade549c001823d004a00842d8828b02b60a0c8868d99007211340374007805e000c002852b297a142c0108013001215040b4844d047a00942b781270022167c1458029000d004601288dd01be004419b821e8013008403780088027002400a8020801300bc001802100c200bc0018009004210140c881d3199e00fc5ea400980120084009801588ca01ba009c02f000a06c4006c19100410026002802f03620084004844f032100260028577005e06cc001852b0a1608bc9a48619001a0082002c021008600c400281d10025001600a844f11ba00140188055004a010c004802f004200ac220802700a2016c00b802d19b218946418cdb171216dc649402d804208d401b402b802a113c46e8043005e000c0108191002e00ac11a8049005a2ee45e28257178607c40f9829716bd00b60e98021080a00b46388bff006a07c45c2402d805a166c0d780f10f86300c3cb803a8093074c010840518122f3463d8c9b01c603c45c085d1040e332a015c015089e005c010819103a6010c0178003080a2f540248c09199a31ec041802b2819012600a844f004206440e98043005e101401fc02d1906303401f81ae802f00bc0018243045e0984285804a802b00c40218021002746c4006c0f518190016018802f004200340028015002e0ff402491b10025012600b8005001a010c0178003004210142278693042206440e9804b04c2090c6678bd519060124651404b889e00842ab819103a6015402187ff03c2012c0d581f726fa3f1c14d404b808600bc00184050486108455e8afd163a012457840318062014c227802103220744021802f0006333c5ea804b171207ec0f980e31906324c606859b088216dc66d403180a6113c010819103a623740e88043005e000c20281f9040e333c5ea803119aa320c016823501da33643e186870f2e336c055844101063032029c063008600840c880591cc2014c0d5812d03ee1a0433f82171aad014e010802f0012010c031819100e6074c117809500a6011202cc063004206440e9802f00b208d4096407380e60084004804300c606440f5802f00063eec26484d70276097c102809d11be224a039c0210012010c031819103a607ac0178003029a05ac03981f900ee01e428594bd035605fc0d384d90422035203cc04300c600840c881d303f201dc382805880ef008412281ab025a0162031c043005e000c010806184aa09cc35181bd00950166004802f0c06090c0224055805e000c11e40539d861c1402c80d8808b00bc0018021080a1a040f5867f1ad625046844043801201bc0104009804211940b4844d11ba002401c80db00ae174c02180a122d615e42bf85b9118d010e2328169004211340048039028646c201cc6810cfe01ac5da400982d200840de8039005e190430e806508ca2374226816900420024021805709da174c8ef868f035a217417b8278807300bc001823d02d200840de82070a8200bc001842d07f641a4232844d004a00240de88dd03ce004410f804300ae174c01c404389f61d04062401191ba306c00885d3017a19fa008cc1d18361a1c60f400980220024070403f8106037201dc0830155001e0038100806b2ddc5ff80e3178100c666a8c8319462f542e880f08043008401982190a9202c400182668043009413288dd047e02d4047802104420004087862b00620a1a010c02104ca237405a804d0bae06dc04780b5047e099446e804d038200d201cc337036d)) (q (ReplayFast.packedGroup 6 0x1fc004401180f60012007cf550009003617b80048017001c04c400180020cdc0024007801600160068009001e001403781a3032a13ac8a0882b100e00e400480c1019e023c0d6400580121d94003801b0022015c00a802500a200140c28670802b00240078765000e006c0d6801100ae159c36f83f7010e02647fd80090e4208cc30e80728023002400381ad001e01f40cb818b00ce009400b8019027d001e0088765000e02ec083822900d62ed400b81f9040634241558d5680231d9405d8015001e00e40b7400f80121d9402f8197000e003c012805100b6222442c8046801f1d94007805f03ba065c39c8e3d00461b7c0448095110e0264413822b00c5003e02f81970126068a004c0310022003c004801d1dfe03ec7304023804a38f402b400980120282010c1b50f32229430e86b10cc201c2004c0210016026c0998027014e002402b80230039009e00880350049008e0088025003203bc026804901020262010c01d0142024c011401f80a60d2c0884011803a004405080311dee007a008c031001600440c5811f0135004600880a11cc20072008c03125d2015c00880db003f029c005810f0442013405480788023026c0108093014d00360a0819e8017002c012801f001a0bac19b83730fba367c7288f5b013e009419b80db0aaa009c51780bf0e8614fc01686b102be4492005c01f006e0034001918f0e72003c008800b008a013400c862713bd002e006801f09f600442e680b700160b5404687150e5607fc3a0400b803e00dc0068003231e04a405b80110b9a13ec2a1802904be019471e816f0e72003c06d86b10d921b0c100800b0dd21c7411189df05320b0477f80150b9500a626281370d921b0c15d401f803e1ce4007800d00ae0bdc27880331e7a00a40048a2e8053003402b82f709e2007c0198011007a00a4083803b00b2355a014c72d044e015c0dc8735016e00342a1801100aa013401e824f006e080c00181630015007e02b82f7001a00dc01283370f7e0dcc3ee87df1ca21034036811d0096000c8ee4011801a0044012802900ae0bdc19b8281003e066a014c00d0022036c015802900c2009a015c011004a04c442f4011801a15542a1872d005613ec71e80b702de052c16a811702ba169411286c302521d0401f8097008200440bb80430a5d00469b2826300220462021c5230876028a020c15d0e5a08240fe805d01220c5201fc019002d00ae00680350e72003c396854300ae0bdc01586dd09721b7c74a8e2700ee269c512815d1dfe04ec2218daf0e0d00ae02b82f7001a020c7aa886b10b200ac083803a806b150c06d8ef700ae022c0a384f1009e0292019c0a5068e0a24095401f8f4208143d3400d80de00d400b800d008600fc0738037000600cc02b801f11c20bb481f401f801a3bdc027801e806b003401b8043000600fc07380170066015c9d688370fca00d41b88cbb068e081410184ff0992097a01ace61028d00ce09a809d006a080c020401f828e40fa006c9e1001a0d741af899f033228dc061803f003e30342208cda801b2784006899f03323c02011cef7014d003e0078023004a010c0198003003a1bac8c7804b026a01a402682ff013a1c72034c2f500d2083c04d4023801e008c00e400782aa001a002c005056a001a054c0050589021e0438006808700140218006807f001c002803e814f001450c403b8076001a01ac005006a001a052c24d000d0206040800681470014888402d800e001401640a1800a266204fc2e5000d026e0028a10812b1b940034093a6b6001a013c005004e001a00fc01f000d024600285dc811f29d4003408b800a3aea044cfa5000d0216341800681071e94003407f8f0e001a03dd499000d005600a800680f343f40034077a5da001a039cc0b000d01c679880068027004c003406da5aa001a033cdb3000d004600380050021018e760800680c33aac003405b9c92001a02cd1a7000d01562ea800680a7199c00340518c52001a025c005141d01260028a0c808f1a2c00340458bae001a01ec5d3000d00c6002803c80571a3400340298d1e001a011c005004600a44cc800501b60d740128a1901ee121c7844029804a0064026402381860d24331806b002e027405340178542001a007c057000a00944ed800f1eca002450c400f801e001c0028ef727d2299a007c00502923bdc50c4009a7d2001e004813f000a002401e800f035a0fdc003819f0586087c33584350f3614d40d1804705663fec41c86df009a005c02b400f800a001c004819f001e0b0c151806f034600f473084dd032d003e09f8009800a0024003800f146e0d2c50882c300460b1c50e866b218e12e402240238012001c0078a37058601bc03589e121de026a007c00505860a8c003800f144a031c50c82b31e66416a007c2c3005200940188de9056605bc007803700cd003e15182c323ba3fc480e833701b253a402440098aba003c02b807100120092007c2ed001e21b46cb8d850055003e011800e8057001400382848047044c00286b1000e28646c288370fca4b744d3855b02ba1aec35e8025145e00ac11b85ce801f13a4003908d0e023a5400282c3000e28646c288370fca15741b888e1001b01bc73040098586157419b806f0311001e00482c326fe0a94096836127ae0c0480d8211000e036400792048013) (q (ReplayFast.packedGroup 3 0x14086800080070064002800d005e004402b80db0006269c8c78009145d004600a80110025005600380bb00090046002801b003100360028019000e02640c580010176003401e80210022004e00a8a248023001c002818b0002004404c4005803e004c27580170009004e00e801313d1007e4f0801d803a3bfc730800701f500760ca802f000e059c03a4013800e00bc00c801d00ae00343938221009a004c02a8d51032638540ca8cd4803b00643578129003a01d410e94b10246277a00ec019005e3df41b0819502cd00060008022800b007c002401b806a001200cc0010049005e1758004801300141468008802b) (ReplayFast.packedGroup 1 0x100160012000c015001a000c000803d0dbe003c4318827010a488c4cd4001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32845 : (runProg 6 (evenMask 217) (s32845,get4 s32845 0) p32845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32845 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z5159 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R Z7054 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2680⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R u88 Z1247 88),Z5409,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u88 Z391 88),Z4240,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1457,(R Z6280 u16 16),Z1457,Z1457⟩,⟨(R u45 Z2299 45),(R (R Z7467 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z773,Z4874,Z773,Z773⟩,⟨(R u88 Z1662 88),(R Z6772 u16 16),(R u88 Z1662 88),(R u88 Z1662 88)⟩,(R u113 Z2515 113),Z3322⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨Z1103,(R (R Z5175 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u104 Z1983 104),(R (R Z7172 u64 64) u128 128),(R u104 Z1983 104),(R u104 Z1983 104)⟩,Z2742⟩,⟨⟨Z251,Z4032,Z251,Z251⟩,⟨(R u26 Z1313 26),Z5828,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2202,(R Z7330 u16 16),Z2202,Z2202⟩,(R u104 (R u88 Z2882 88) 104)⟩,⟨⟨(R u26 Z469 26),Z4580,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u93 Z1507 93),Z6498,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2321 109),Z7593,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5069 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z6844,Z1768,Z1768⟩,(R u113 Z2551 113),Z3397⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),(R (R Z5191 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u104 Z2032 104),Z7193,(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2770⟩,⟨⟨Z300,(R (R Z4157 u14 14) u78 78),Z300,Z300⟩,⟨Z1388,Z6046,Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R Z7365 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u26 Z2965 26)⟩,⟨⟨(R u12 Z573 12),Z4704,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1554 93),(R (R Z6599 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2357 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5090 u14 14) u27 27) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1818 107),(R Z6917 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2612 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1165 23),(R Z5257 u27 27),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u104 Z2087 104),(R (R Z7264 u64 64) u128 128),(R u104 Z2087 104),(R u104 Z2087 104)⟩,Z2787⟩,⟨⟨Z353,(R (R Z4177 u14 14) u78 78),Z353,Z353⟩,⟨Z1410,Z6194,Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4763 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1614 93),Z6716,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7792,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3209⟩,⟨⟨Z1003,(R (R (R Z5133 u14 14) u27 27) u78 78),Z1003,Z1003⟩,⟨(R u104 Z1869 104),Z6962,(R u104 Z1869 104),(R u104 Z1869 104)⟩,Z2652,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R (R Z5163 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1962,(R Z7061 u16 16),Z1962,Z1962⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5494,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2155,(R Z7310 u16 16),Z2155,Z2155⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u104 Z397 104),Z4312,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2307 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3080⟩,⟨⟨Z811,Z4892,Z811,Z811⟩,⟨(R Z1674 u128 128),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2519 113),Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R (R Z5179 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1988,(R Z7177 u16 16),Z1988,Z1988⟩,Z2748⟩,⟨⟨(R Z269 u14 14),(R (R Z4122 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1317 26),Z5962,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2206,(R Z7348 u16 16),Z2206,Z2206⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4592,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1514 93),Z6534,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2325 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5073 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R (R Z6855 u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2555 113),Z3434⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨(R u88 Z1137 88),Z5202,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R (R Z7226 u64 64) u128 128),Z2048,Z2048⟩,Z2775⟩,⟨⟨(R u23 Z320 23),(R (R Z4162 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1392,Z6074,Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2983⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4724,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u23 Z1580 23),Z6638,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2363 109),Z7739,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3183⟩,⟨⟨(R Z983 u87 87),(R (R Z5095 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1833,(R Z6923 u16 16),Z1833,Z1833⟩,(R u113 Z2617 113),Z3500⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3861,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R u23 Z1171 23) u24 24),Z5306,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u104 Z2091 104),(R (R Z7289 u64 64) u128 128),(R u104 Z2091 104),(R u104 Z2091 104)⟩,(R u23 Z2797 23)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4181 u14 14) u78 78),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1424 26),Z6218,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2248 43),Z7434,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z747 u16 16),(R (R Z4767 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1626,(R (R Z6730 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u104 Z2479 104),(R (R Z7829 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z5137 u14 14) u27 27) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u104 Z1875 104),(R (R Z7000 u64 64) u128 128),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2664,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R (R Z5167 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1969 u40 40),(R (R Z7094 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z3978 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z5669 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R Z7318 u16 16),Z2178,Z2178⟩,Z2867⟩,⟨⟨(R u1 Z417 1),(R Z4492 u27 27),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1494 93),Z6332,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3094⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5058 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6797,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2525 49),Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1123 88),(R (R Z5183 u14 14) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R Z2017 u40 40),(R Z7181 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2754⟩,⟨⟨Z289,(R (R (R Z4141 u14 14) u27 27) u78 78),Z289,Z289⟩,⟨(R u26 Z1321 26),Z5994,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2214 43),(R Z7354 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨(R u93 Z1518 93),(R (R Z6566 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2329,Z7628,Z2329,Z2329⟩,(R u109 Z3145 109)⟩,⟨⟨Z922,(R (R Z5080 u14 14) u78 78),Z922,Z922⟩,⟨Z1779,Z6879,Z1779,Z1779⟩,Z2574,Z3447⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z5206,Z1141,Z1141⟩,⟨(R u104 Z2079 104),(R (R Z7247 u64 64) u128 128),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2779⟩,⟨⟨Z341,(R (R Z4169 u14 14) u78 78),Z341,Z341⟩,⟨Z1397,(R (R Z6098 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u107 Z2235 107),(R Z7388 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2993⟩,⟨⟨Z618,(R (R Z4752 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1599 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7762 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3201⟩,⟨⟨(R Z988 u87 87),(R (R Z5099 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1847,(R Z6928 u16 16),Z1847,Z1847⟩,Z2640,Z3521⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨(R u88 Z1239 88),(R Z5360 u27 27),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u104 Z2095 104),(R Z7294 u16 16),(R u104 Z2095 104),(R u104 Z2095 104)⟩,Z2818⟩,⟨⟨(R u88 Z382 88),(R (R Z4186 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1428 26),(R Z6234 u16 16),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7444,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z752,Z4793,Z752,Z752⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6759,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252⟩,⟨⟨(R u88 Z1021 88),(R (R Z5151 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u104 Z1882 104),(R (R Z7008 u64 64) u128 128),(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2671,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R (R Z5171 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1979,(R (R Z7151 u64 64) u128 128),Z1979,Z1979⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z237 65),(R Z4004 u27 27),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1309 26),(R Z5701 u27 27),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2198,(R Z7323 u16 16),Z2198,Z2198⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1500 93),(R (R Z6348 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2315 109),(R (R Z7545 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z828 u76 76),(R (R Z5065 u14 14) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1743,(R (R Z6838 u64 64) u128 128),Z1743,Z1743⟩,(R u49 Z2530 49),Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5187 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2022,(R Z7186 u16 16),Z2022,Z2022⟩,Z2762⟩,⟨⟨Z296,(R (R Z4150 u14 14) u78 78),Z296,Z296⟩,⟨(R u26 Z1325 26),(R (R Z6028 u64 64) u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2222 43),(R Z7360 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2958⟩,⟨⟨(R u107 Z556 107),Z4684,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1534,Z6592,Z1534,Z1534⟩,⟨(R u45 Z2334 45),Z7688,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩,⟨⟨Z932,(R (R Z5084 u14 14) u78 78),Z932,Z932⟩,⟨Z1784,(R Z6885 u16 16),Z1784,Z1784⟩,(R u113 Z2602 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1161 23),Z5215,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z2083 104),Z7255,(R u104 Z2083 104),(R u104 Z2083 104)⟩,Z2783⟩,⟨⟨(R Z349 u87 87),(R (R Z4173 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1404,(R Z6170 u16 16),Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u109 Z657 109),(R (R Z4759 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1605,(R (R Z6706 u64 64) u128 128),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7768 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z993,(R (R (R Z5129 u14 14) u27 27) u78 78),Z993,Z993⟩,⟨(R Z1860 u40 40),Z6937,(R Z1860 u40 40),(R Z1860 u40 40)⟩,Z2648,Z3613⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,⟨(R u88 Z1243 88),Z5384,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u104 Z2099 104),(R Z7299 u16 16),(R u104 Z2099 104),(R u104 Z2099 104)⟩,Z2834⟩,⟨⟨(R u104 Z386 104),Z4216,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u12 Z1433 12),(R Z6256 u16 16),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2273 107),Z7456,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3061⟩,⟨⟨Z758,Z4859,Z758,Z758⟩,⟨Z1654,(R Z6765 u16 16),Z1654,Z1654⟩,⟨(R u113 Z2511 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u88 Z1027 88),(R (R Z5155 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1918 109),(R (R Z7033 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2676,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1032 88),(R (R Z5160 u14 14) u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1939,(R Z7055 u16 16),Z1939,Z1939⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5411,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u88 Z393 88),Z4246,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z6284 u16 16),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2300 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3076⟩,⟨⟨Z774,Z4881,Z774,Z774⟩,⟨Z1663,(R Z6774 u16 16),Z1663,Z1663⟩,(R u113 Z2516 113),Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,(R (R Z5176 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u104 Z1984 104),(R Z7173 u16 16),(R u104 Z1984 104),(R u104 Z1984 104)⟩,Z2743⟩,⟨⟨Z260,Z4036,Z260,Z260⟩,⟨(R u26 Z1314 26),Z5830,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2203,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2203,Z2203⟩,(R u104 (R u88 Z2885 88) 104)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4584,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u93 Z1509 93),Z6518,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2322 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5070 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,(R (R Z6847 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2552 113),Z3399⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),(R (R Z5192 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2035,Z7197,Z2035,Z2035⟩,Z2771⟩,⟨⟨(R u23 Z308 23),(R (R Z4158 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1389,Z6058,Z1389,Z1389⟩,⟨(R u107 Z2227 107),(R Z7366 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2973⟩,⟨⟨(R u12 Z579 12),Z4708,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1560,(R (R Z6600 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u109 Z2358 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z970,(R (R Z5092 u14 14) u78 78),Z970,Z970⟩,⟨(R u107 Z1819 107),(R Z6918 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2613 113),Z3495⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R u23 Z1166 23),Z5281,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u104 Z2088 104),(R (R Z7271 u64 64) u128 128),(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z2789⟩,⟨⟨Z354,(R (R Z4178 u14 14) u78 78),Z354,Z354⟩,⟨Z1411,Z6198,Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z7414,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z724,(R (R Z4764 u14 14) u78 78),Z724,Z724⟩,⟨Z1617,Z6717,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7793 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1004,(R (R (R Z5134 u14 14) u27 27) u78 78),Z1004,Z1004⟩,⟨(R u104 Z1870 104),Z6967,(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2659,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,(R (R Z5164 u14 14) u78 78),Z1039,Z1039⟩,⟨(R Z1964 u40 40),(R Z7065 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1252 u87 87) 88),Z5499,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2175,(R Z7311 u16 16),Z2175,Z2175⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4476 u27 27),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1464 u76 76),Z6306,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2308 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3082⟩,⟨⟨Z812,Z4901,Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6784,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2521 113),Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5180 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1989,(R Z7178 u16 16),Z1989,Z1989⟩,Z2749⟩,⟨⟨(R Z272 u14 14),(R (R Z4124 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1318 26),(R Z5966 u16 16),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2211 43),(R Z7351 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4612,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u93 Z1515 93),Z6552,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2326 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z883,(R (R (R Z5076 u14 14) u27 27) u78 78),Z883,Z883⟩,⟨Z1776,(R (R Z6862 u64 64) u128 128),Z1776,Z1776⟩,(R u113 Z2556 113),Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5203,Z1138,Z1138⟩,⟨(R u104 Z2076 104),Z7238,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2776⟩,⟨⟨Z328,(R (R Z4164 u14 14) u78 78),Z328,Z328⟩,⟨Z1393,Z6086,Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R Z7378 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2984⟩,⟨⟨(R u12 Z589 12),Z4728,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u23 Z1581 23),(R (R Z6650 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2381 u78 78),(R (R Z7740 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z984 u87 87),(R (R Z5096 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,(R Z6924 u16 16),Z1837,Z1837⟩,Z2626,Z3506⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3862,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5307,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u104 Z2092 104),(R (R Z7291 u64 64) u128 128),(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R u23 Z2807 23)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4182 u14 14) u78 78),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z6226,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7435,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z748 u16 16),(R Z4772 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6732 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R Z2484 u128 128),(R (R Z7831 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u88 Z1016 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 Z1876 104),Z7002,(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2665,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z5168 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1970 104),Z7129,(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z3979 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1299 93),(R Z5672 u27 27),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2179,Z2179⟩,(R u104 Z2869 104)⟩,⟨⟨(R u65 Z434 65),(R Z4496 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z6334,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z7534,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3098⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z5061 u14 14) u27 27) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2526 49),Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1124 88),(R (R Z5184 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2018 u40 40),(R Z7183 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2755⟩,⟨⟨Z292,(R (R (R Z4142 u14 14) u27 27) u78 78),Z292,Z292⟩,⟨(R u26 Z1322 26),Z6012,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2216 43),(R Z7355 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2947⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4640,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1519,(R (R Z6568 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u45 Z2330 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z928,(R (R Z5081 u14 14) u78 78),Z928,Z928⟩,⟨Z1780,(R (R Z6880 u64 64) u128 128),Z1780,Z1780⟩,(R u49 Z2576 49),Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z5207,Z1146,Z1146⟩,⟨(R u104 Z2080 104),Z7248,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2780⟩,⟨⟨Z344,(R (R Z4170 u14 14) u78 78),Z344,Z344⟩,⟨Z1398,(R (R Z6100 u64 64) u128 128),Z1398,Z1398⟩,⟨(R u107 Z2236 107),(R Z7390 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u45 Z631 45),(R (R Z4753 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1601 93),Z6694,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7764,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3202⟩,⟨⟨Z989,(R (R Z5100 u14 14) u78 78),Z989,Z989⟩,⟨Z1853,(R Z6929 u16 16),Z1853,Z1853⟩,Z2645,Z3524⟩⟩,⟨⟨⟨Z183,Z3868,Z183,Z183⟩,⟨(R u88 Z1240 88),(R Z5362 u27 27),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u104 Z2096 104),(R Z7296 u16 16),(R u104 Z2096 104),(R u104 Z2096 104)⟩,Z2821⟩,⟨⟨(R u104 Z383 104),(R (R Z4188 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z6236 u16 16),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u107 Z2269 107),Z7449,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z753,Z4794,Z753,Z753⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6760,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u88 Z1022 88),(R (R Z5152 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1887,(R (R Z7015 u64 64) u128 128),Z1887,Z1887⟩,Z2672,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R Z5172 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u104 Z1980 104),(R (R Z7166 u64 64) u128 128),(R u104 Z1980 104),(R u104 Z1980 104)⟩,Z2731⟩,⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1310 26),Z5793,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2199,(R Z7325 u16 16),Z2199,Z2199⟩,(R u104 (R u88 Z2876 88) 104)⟩,⟨⟨Z455,Z4560,Z455,Z455⟩,⟨(R u93 Z1501 93),Z6386,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2316 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3102⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5066 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1754,Z6839,Z1754,Z1754⟩,(R u49 Z2532 49),Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5188 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u104 Z2023 104),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u104 Z2023 104),(R u104 Z2023 104)⟩,Z2763⟩,⟨⟨(R Z297 u78 78),(R (R Z4152 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1326 26),Z6034,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2223 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u26 Z2959 26)⟩,⟨⟨(R u107 Z557 107),Z4688,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1537 26),Z6594,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2335 45),Z7695,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3167⟩,⟨⟨(R Z933 u90 90),(R (R Z5085 u14 14) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),(R Z6901 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2603 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1162 23),Z5218,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u104 Z2084 104),(R (R Z7256 u64 64) u128 128),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2784⟩,⟨⟨(R Z350 u87 87),(R (R Z4174 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1407,(R Z6172 u16 16),Z1407,Z1407⟩,⟨(R u107 Z2241 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u109 Z659 109),(R (R Z4760 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1608,(R (R Z6710 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7775 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z997,(R (R (R Z5130 u14 14) u27 27) u78 78),Z997,Z997⟩,⟨(R Z1862 u40 40),Z6942,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2649,Z3614⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3876,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1244 88),Z5385,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u104 Z2100 104),(R Z7300 u16 16),(R u104 Z2100 104),(R u104 Z2100 104)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u88 Z387 88),Z4220,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1444,(R Z6260 u16 16),Z1444,Z1444⟩,⟨(R u107 Z2274 107),Z7457,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3067⟩,⟨⟨Z764,Z4870,Z764,Z764⟩,⟨(R u88 Z1656 88),(R Z6766 u16 16),(R u88 Z1656 88),(R u88 Z1656 88)⟩,(R u113 Z2512 113),Z3263⟩,⟨⟨(R u88 Z1028 88),(R (R Z5156 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z1924 109),(R (R Z7035 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2677,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1033 88),(R (R Z5161 u14 14) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1943,(R Z7058 u16 16),Z1943,Z1943⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z199 1),Z3882,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5416,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2840⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4248,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1461 u90 90),(R Z6288 u16 16),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2301 45),Z7484,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z775,Z4888,Z775,Z775⟩,⟨(R u88 Z1665 88),(R Z6775 u16 16),(R u88 Z1665 88),(R u88 Z1665 88)⟩,(R u113 Z2517 113),Z3328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5177 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u104 Z1985 104),(R Z7174 u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z2745⟩,⟨⟨Z263,Z4044,Z263,Z263⟩,⟨(R u26 Z1315 26),Z5854,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2204,(R Z7343 u16 16),Z2204,Z2204⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4588,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1510 93),(R (R Z6530 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2323 109),Z7601,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5071 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z6851,Z1772,Z1772⟩,(R u113 Z2553 113),Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1135 88),(R Z5196 u27 27),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2038,Z7200,Z2038,Z2038⟩,Z2772⟩,⟨⟨Z309,(R (R Z4159 u14 14) u78 78),Z309,Z309⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨(R u107 Z2228 107),(R Z7368 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2975⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4712,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),Z6620,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2360 109),Z7736,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z971,(R (R Z5093 u14 14) u78 78),Z971,Z971⟩,⟨(R u107 Z1827 107),(R Z6919 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2614 113),Z3496⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u23 Z1167 23),Z5282,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u104 Z2089 104),(R (R Z7277 u64 64) u128 128),(R u104 Z2089 104),(R u104 Z2089 104)⟩,Z2795⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4179 u14 14) u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1412,Z6206,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7419,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z736,(R (R Z4765 u14 14) u78 78),Z736,Z736⟩,⟨(R Z1623 u87 87),Z6721,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7795 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3211⟩,⟨⟨Z1005,(R (R (R Z5135 u14 14) u27 27) u78 78),Z1005,Z1005⟩,⟨Z1873,(R (R Z6970 u64 64) u128 128),Z1873,Z1873⟩,Z2662,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5165 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1966 u40 40),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1253 88),Z5503,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2176,(R Z7315 u16 16),Z2176,Z2176⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4480 u27 27),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1465 u76 76) u90 90),Z6312,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2309 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3087⟩,⟨⟨Z813,Z4902,Z813,Z813⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6789,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2522,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R (R Z5181 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1994,(R Z7179 u16 16),Z1994,Z1994⟩,Z2750⟩,⟨⟨Z276,(R (R Z4126 u14 14) u78 78),Z276,Z276⟩,⟨(R u26 Z1319 26),Z5972,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2212 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4616,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1516 93),Z6554,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2327 109),Z7623,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u26 Z894 26),(R (R Z5078 u14 14) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1777,(R (R Z6868 u64 64) u128 128),Z1777,Z1777⟩,(R u113 Z2557 113),Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z5204,Z1139,Z1139⟩,⟨(R u104 Z2077 104),Z7239,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2777⟩,⟨⟨Z331,(R (R Z4166 u14 14) u78 78),Z331,Z331⟩,⟨Z1394,Z6092,Z1394,Z1394⟩,⟨(R u107 Z2233 107),(R Z7379 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2986⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4732,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1582,Z6674,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7747 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3189⟩,⟨⟨(R Z985 u87 87),(R (R Z5097 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1840,(R Z6925 u16 16),Z1840,Z1840⟩,Z2628,Z3510⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨(R (R u23 Z1173 23) u24 24),Z5309,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u104 Z2093 104),(R (R Z7292 u64 64) u128 128),(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z2808⟩,⟨⟨Z380,(R (R Z4183 u14 14) u78 78),Z380,Z380⟩,⟨(R u26 Z1426 26),(R (R Z6230 u64 64) u128 128),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2250 43),Z7442,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z749 u16 16),Z4781,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6745,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1017,(R (R Z5149 u14 14) u78 78),Z1017,Z1017⟩,⟨(R u104 Z1880 104),Z7005,(R u104 Z1880 104),(R u104 Z1880 104)⟩,Z2669,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),(R (R Z5169 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1972 104),(R (R Z7136 u64 64) u128 128),(R u104 Z1972 104),(R u104 Z1972 104)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z3980 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1304 u90 90),(R Z5685 u27 27),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2196,(R Z7321 u16 16),Z2196,Z2196⟩,(R u88 Z2870 88)⟩,⟨⟨(R u65 Z437 65),(R Z4508 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1498 93),Z6340,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z7536,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5063 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1731,Z6809,Z1731,Z1731⟩,(R u49 Z2528 49),Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1125 88),(R (R Z5185 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z2020 u40 40),(R Z7184 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2756⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4143 u14 14) u27 27) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1323 26),Z6014,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2218 43),(R Z7357 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u107 Z551 107),Z4644,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1530 26),Z6574,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2331 45),(R (R Z7631 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z930 u90 90),(R (R Z5082 u14 14) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,(R (R Z6882 u64 64) u128 128),Z1781,Z1781⟩,(R u49 Z2579 49),Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1159 23),(R Z5210 u27 27),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z2081 104),Z7252,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2781⟩,⟨⟨(R Z347 u87 87),(R (R Z4171 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1400,(R Z6106 u16 16),Z1400,Z1400⟩,⟨(R u107 Z2238 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4756 u14 14) u27 27) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1602 93),(R (R Z6698 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7765 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3203⟩,⟨⟨Z991,(R (R Z5101 u14 14) u78 78),Z991,Z991⟩,⟨(R Z1858 u40 40),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2646,Z3536⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3873,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 Z1241 88),Z5373,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u104 Z2097 104),(R Z7297 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,Z2827⟩,⟨⟨Z384,(R Z4206 u27 27),Z384,Z384⟩,⟨(R u12 Z1430 12),(R Z6252 u16 16),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2270 107),Z7451,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z755,Z4798,Z755,Z755⟩,⟨Z1652,(R (R Z6763 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2509 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1024,(R (R Z5153 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1890,(R (R Z7021 u64 64) u128 128),Z1890,Z1890⟩,Z2674,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R (R Z5173 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u104 Z1981 104),(R (R Z7169 u64 64) u128 128),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2734⟩,⟨⟨Z244,Z4016,Z244,Z244⟩,⟨(R u26 Z1311 26),Z5814,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2200,(R Z7327 u16 16),Z2200,Z2200⟩,(R u104 Z2878 104)⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u93 Z1503 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2317 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5067 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6840,Z1755,Z1755⟩,(R u113 Z2549 113),Z3394⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z5189 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u104 Z2026 104),Z7191,(R u104 Z2026 104),(R u104 Z2026 104)⟩,Z2768⟩,⟨⟨(R Z298 u78 78),(R (R Z4154 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1327 26),(R Z6038 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2224 43),(R Z7362 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u107 Z558 107),Z4690,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1547 93),(R (R Z6597 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2337 45),(R (R Z7696 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3176⟩,⟨⟨(R Z934 u90 90),(R (R Z5086 u14 14) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1801 43),Z6908,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2604 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1163 23),Z5219,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u104 Z2085 104),Z7260,(R u104 Z2085 104),(R u104 Z2085 104)⟩,Z2785⟩,⟨⟨(R Z351 u87 87),(R (R Z4175 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1408,Z6174,Z1408,Z1408⟩,⟨Z2242,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2242,Z2242⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4761 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1610 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2435,(R (R Z7781 u64 64) u128 128),Z2435,Z2435⟩,(R Z3207 u128 128)⟩,⟨⟨Z998,(R (R (R Z5131 u14 14) u27 27) u78 78),Z998,Z998⟩,⟨(R Z1863 u40 40),(R (R Z6945 u64 64) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2650,Z3615⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3877,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u88 Z1245 88),Z5389,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u104 Z2101 104),(R Z7302 u16 16),(R u104 Z2101 104),(R u104 Z2101 104)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u104 Z388 104),Z4224,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1446,(R Z6266 u16 16),Z1446,Z1446⟩,⟨(R u107 Z2276 107),Z7459,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z767,Z4871,Z767,Z767⟩,⟨Z1657,(R Z6769 u16 16),Z1657,Z1657⟩,(R u113 Z2513 113),Z3317⟩,⟨⟨Z1029,(R (R Z5157 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u109 Z1925 109),(R (R Z7036 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2678,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1034 88),(R (R Z5162 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1953,(R Z7059 u16 16),Z1953,Z1953⟩,(R u49 Z2694 49)⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1250 u87 87) 88),Z5483,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7309 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2841⟩,⟨⟨(R u88 Z396 88),Z4252,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2306 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z776,Z4891,Z776,Z776⟩,⟨(R u88 Z1668 88),(R Z6777 u16 16),(R u88 Z1668 88),(R u88 Z1668 88)⟩,(R u113 Z2518 113),Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5178 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1986,(R Z7175 u16 16),Z1986,Z1986⟩,Z2746⟩,⟨⟨(R Z268 u14 14),Z4048,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1316 26),Z5864,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2205,(R Z7344 u16 16),Z2205,Z2205⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4589,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1513 93),(R (R Z6532 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2324 109),(R (R Z7604 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5072 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z6853,Z1774,Z1774⟩,(R u113 Z2554 113),Z3433⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨(R u88 Z1136 88),Z5199,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2041,(R (R Z7201 u64 64) u128 128),Z2041,Z2041⟩,Z2774⟩,⟨⟨(R u23 Z310 23),(R (R Z4160 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1391,Z6072,Z1391,Z1391⟩,⟨(R u107 Z2229 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2978⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4720,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1572,(R (R Z6626 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 Z2361 109),Z7737,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z982,(R (R Z5094 u14 14) u78 78),Z982,Z982⟩,⟨(R u107 Z1830 107),(R Z6922 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2616 113),Z3498⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3860,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1168 23),Z5291,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u104 Z2090 104),(R (R Z7286 u64 64) u128 128),(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u23 Z2796 23)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4180 u14 14) u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1413,Z6214,Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z746 u16 16),(R (R Z4766 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,Z6722,Z1625,Z1625⟩,⟨(R u104 Z2476 104),(R (R Z7796 u64 64) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1009,(R (R (R Z5136 u14 14) u27 27) u78 78),Z1009,Z1009⟩,⟨(R u104 Z1874 104),(R (R Z6991 u64 64) u128 128),(R u104 Z1874 104),(R u104 Z1874 104)⟩,Z2663,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1067 u29 29),(R (R Z5166 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1967 u40 40),(R (R Z7081 u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z3977 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z5667 u27 27),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R Z7316 u16 16),Z2177,Z2177⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z406,(R Z4484 u27 27),Z406,Z406⟩,⟨(R u93 Z1493 93),Z6314,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z7522,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3093⟩,⟨⟨Z823,(R (R Z5057 u14 14) u78 78),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6792 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2523 49),Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R (R Z5182 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1996,(R Z7180 u16 16),Z1996,Z1996⟩,Z2751⟩,⟨⟨Z286,(R (R Z4128 u14 14) u78 78),Z286,Z286⟩,⟨(R u26 Z1320 26),Z5992,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2213 43),(R Z7353 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2942⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4620,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1517 93),Z6562,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2328 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z906,(R (R Z5079 u14 14) u78 78),Z906,Z906⟩,⟨Z1778,(R (R Z6877 u64 64) u128 128),Z1778,Z1778⟩,(R u113 Z2558 113),Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,Z5205,Z1140,Z1140⟩,⟨(R u104 Z2078 104),Z7246,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2778⟩,⟨⟨Z335,(R (R Z4168 u14 14) u78 78),Z335,Z335⟩,⟨Z1395,Z6094,Z1395,Z1395⟩,⟨(R u107 Z2234 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2989⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4751 u14 14) u78 78),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u23 Z1592 23),(R (R Z6686 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7753 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3193⟩,⟨⟨Z986,(R (R Z5098 u14 14) u78 78),Z986,Z986⟩,⟨Z1841,(R Z6927 u16 16),Z1841,Z1841⟩,Z2635,Z3517⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3864,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 Z1238 88),Z5311,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u104 Z2094 104),(R Z7293 u16 16),(R u104 Z2094 104),(R u104 Z2094 104)⟩,Z2815⟩,⟨⟨Z381,(R (R Z4184 u14 14) u78 78),Z381,Z381⟩,⟨(R u26 (R u12 Z1427 12) 26),(R (R Z6232 u64 64) u128 128),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7443 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z750,Z4789,Z750,Z750⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6748 u16 16),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3237⟩,⟨⟨(R u88 Z1020 88),(R (R Z5150 u14 14) u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u104 Z1881 104),Z7007,(R u104 Z1881 104),(R u104 Z1881 104)⟩,Z2670,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1091 u87 87),(R (R Z5170 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1975,(R (R Z7144 u64 64) u128 128),Z1975,Z1975⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z233 65),Z3984,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1308 26),(R Z5699 u27 27),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2197,(R Z7322 u16 16),Z2197,Z2197⟩,(R u104 Z2872 104)⟩,⟨⟨(R u65 Z440 65),(R Z4512 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z827 u78 78),(R (R Z5064 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,(R (R Z6817 u64 64) u128 128),Z1742,Z1742⟩,(R u49 Z2529 49),Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R (R Z5186 u14 14) u78 78),Z1126,Z1126⟩,⟨(R Z2021 u40 40),(R Z7185 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2757⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4144 u14 14) u27 27) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1324 26),(R (R Z6026 u64 64) u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2221 43),(R Z7358 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u26 Z2956 26)⟩,⟨⟨(R u107 Z554 107),Z4648,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1532 26),Z6586,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2332 45),(R (R Z7632 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z931 u90 90),(R (R Z5083 u14 14) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1782,(R (R Z6883 u64 64) u128 128),Z1782,Z1782⟩,(R u49 Z2588 49),Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1160 23),Z5214,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z2082 104),Z7253,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2782⟩,⟨⟨Z348,(R (R Z4172 u14 14) u78 78),Z348,Z348⟩,⟨Z1403,(R (R Z6166 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z7393 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (R Z4758 u14 14) u78 78),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1604,(R (R Z6700 u64 64) u128 128),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7767 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3204⟩,⟨⟨Z992,(R (R (R Z5128 u14 14) u27 27) u78 78),Z992,Z992⟩,⟨(R Z1859 u40 40),Z6933,(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2647,Z3543⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3874,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1242 88),Z5379,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u104 Z2098 104),(R Z7298 u16 16),(R u104 Z2098 104),(R u104 Z2098 104)⟩,Z2830⟩,⟨⟨(R u88 Z385 88),(R Z4208 u27 27),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u12 Z1432 12),(R Z6254 u16 16),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2271 107),(R (R Z7452 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3052⟩,⟨⟨Z756,Z4810,Z756,Z756⟩,⟨(R u88 Z1653 88),(R Z6764 u16 16),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2510 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u88 Z1026 88),(R (R Z5154 u14 14) u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u45 Z1892 45),(R (R Z7030 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2675,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R (R Z5174 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u104 Z1982 104),(R (R Z7171 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2737⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,⟨(R u26 Z1312 26),Z5825,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2201,(R Z7328 u16 16),Z2201,Z2201⟩,(R u88 Z2879 88)⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z4576,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R u93 Z1506 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2320 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5068 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6843,Z1756,Z1756⟩,(R u113 Z2550 113),Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1132 88),(R (R Z5190 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u104 Z2028 104),Z7192,(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z2769⟩,⟨⟨(R Z299 u78 78),(R (R Z4156 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1387,Z6042,Z1387,Z1387⟩,⟨(R u43 Z2225 43),(R Z7363 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u26 Z2964 26)⟩,⟨⟨(R Z559 u76 76),Z4692,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1549 93),(R (R Z6598 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2356 109),Z7703,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3178⟩,⟨⟨Z936,(R (R Z5087 u14 14) u78 78),Z936,Z936⟩,⟨(R u107 Z1815 107),(R (R Z6916 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2605 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1164 23),(R Z5253 u27 27),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u104 Z2086 104),Z7263,(R u104 Z2086 104),(R u104 Z2086 104)⟩,Z2786⟩,⟨⟨(R Z352 u87 87),(R (R Z4176 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1409,Z6190,Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z7402,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4762 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1611 93),(R Z6715 u16 16),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7790 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨Z999,(R (R (R Z5132 u14 14) u27 27) u78 78),Z999,Z999⟩,⟨(R u104 Z1864 104),(R (R Z6958 u64 64) u128 128),(R u104 Z1864 104),(R u104 Z1864 104)⟩,Z2651,Z3616⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3878,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 Z1246 88),Z5407,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4232,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1448,(R Z6278 u16 16),Z1448,Z1448⟩,⟨(R u45 Z2297 45),(R (R Z7460 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z772,Z4873,Z772,Z772⟩,⟨(R u88 Z1659 88),(R Z6770 u16 16),(R u88 Z1659 88),(R u88 Z1659 88)⟩,(R u113 Z2514 113),Z3321⟩,⟨⟨Z1030,(R (R Z5158 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u109 Z1930 109),(R Z7053 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2679,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32845 ok32845)
