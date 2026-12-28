import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31047 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214357) (lf 8317005554812984) (lf 3589)) (node (lf 22726658697) (lf 14177450105886) (lf 22726658697) (lf 22726658697)) (node (lf 34275683999) (lf 14525087119402) (lf 34275683999) (lf 34275683999)) (node (lf 12391577405141072) (lf 6626363338413070) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 13764332424324) (lf 17480959458328) (lf 13764332424324) (lf 13764332424324)) (node (lf 31859237549) (lf 11980305882156) (lf 31859237549) (lf 31859237549)) (node (lf 14112033289) (lf 6694807132445704) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 5992772710976548) (lf 31333388969) (lf 31333388969))) (node (node (lf 40184467) (lf 6132958833949720) (lf 40184467) (lf 40184467)) (node (lf 25816292524) (lf 7190830493237302) (lf 25816292524) (lf 25816292524)) (node (lf 28105873039) (lf 7331286930716680) (lf 28105873039) (lf 28105873039)) (node (lf 27566641) (lf 6485629070234662) (lf 27566641) (lf 27566641))) (node (node (lf 25443865) (lf 8950869717981208) (lf 25443865) (lf 25443865)) (node (lf 16257413687) (lf 7895895551027278) (lf 16257413687) (lf 16257413687)) (node (lf 114375) (lf 15965762901004) (lf 114375) (lf 114375)) (node (lf 199939) (lf 6626917657633840) (lf 199939) (lf 199939)))) (node (node (node (lf 99987) (lf 201065) (lf 8317006091683900) (lf 99987)) (node (lf 31319216777) (lf 7259960408300584) (lf 31319216777) (lf 31319216777)) (node (lf 25954187953) (lf 34418286640) (lf 25954187953) (lf 25954187953)) (node (lf 124647) (lf 8175437794537486) (lf 124647) (lf 124647))) (node (node (lf 20191749) (lf 24470417462) (lf 20191749) (lf 20191749)) (node (lf 6319525391) (lf 14041890199596) (lf 6319525391) (lf 6319525391)) (node (lf 29178038921) (lf 7329637663262728) (lf 29178038921) (lf 29178038921)) (node (lf 65920747) (lf 8174478674646052) (lf 65920747) (lf 65920747))) (node (node (lf 48049811) (lf 7470652178059288) (lf 48049811) (lf 48049811)) (node (lf 31283) (lf 15417622970422) (lf 31283) (lf 31283)) (node (lf 21274185) (lf 8319473013542920) (lf 21274185) (lf 21274185)) (node (lf 62037) (lf 8316453383075878) (lf 62037) (lf 62037))) (node (node (lf 11817509) (lf 6415121812836382) (lf 11817509) (lf 11817509)) (node (lf 24878338713) (lf 14522662278152) (lf 24878338713) (lf 24878338713)) (node (lf 31765017) (lf 14317562913804) (lf 31765017) (lf 31765017)) (node (lf 218399) (lf 8316454725253168) (lf 218399) (lf 218399)))) (node (node (node (lf 43330181) (lf 215971) (lf 8317830993846334) (lf 43330181)) (node (lf 8245123388097674) (lf 13216720650280) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 101059) (lf 16247776401468) (lf 101059) (lf 101059)) (node (lf 28625445) (lf 8319473818849294) (lf 28625445) (lf 28625445))) (node (node (lf 14179603649670) (lf 25812596800) (lf 14179603649670) (lf 14179603649670)) (node (lf 32128197295) (lf 12530331184174) (lf 32128197295) (lf 32128197295)) (node (lf 53843595) (lf 6485625043702792) (lf 53843595) (lf 53843595)) (node (lf 31871060172) (lf 8315765919867940) (lf 31871060172) (lf 31871060172))) (node (node (lf 12664958429320) (lf 7259958260816920) (lf 12664958429320) (lf 12664958429320)) (node (lf 8470160935) (lf 8951012525644864) (lf 8470160935) (lf 8470160935)) (node (lf 28105611464) (lf 11289867855884) (lf 28105611464) (lf 28105611464)) (node (lf 65147) (lf 8315629286219818) (lf 65147) (lf 65147))) (node (node (lf 24606232199) (lf 11840988928030) (lf 24606232199) (lf 24606232199)) (node (lf 32801341) (lf 28369254412) (lf 32801341) (lf 32801341)) (node (lf 128733) (lf 16380497262604) (lf 128733) (lf 128733)) (node (lf 216367) (lf 8390122004863024) (lf 216367) (lf 216367)))) (node (node (node (lf 52252295) (lf 217471) (lf 17623922301032) (lf 52252295)) (node (lf 14642600485) (lf 7895890450753576) (lf 14642600485) (lf 14642600485)) (node (lf 30789700229) (lf 12112894105608) (lf 30789700229) (lf 30789700229)) (node (lf 61198023) (lf 8315626333429780) (lf 61198023) (lf 61198023))) (node (node (lf 25101) (lf 28496949332) (lf 25101) (lf 25101)) (node (lf 8386960926002318) (lf 7895341500241966) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 29717011141) (lf 17615844040712) (lf 29717011141) (lf 29717011141)) (node (lf 32138698415) (lf 17617461999652) (lf 32138698415) (lf 32138698415))) (node (node (lf 57750676) (lf 7190826466705432) (lf 57750676) (lf 57750676)) (node (lf 33199842983) (lf 14595404113992) (lf 33199842983) (lf 33199842983)) (node (lf 14872050501780) (lf 15964957591564) (lf 14872050501780) (lf 14872050501780)) (node (lf 34560925375) (lf 8175716430542890) (lf 34560925375) (lf 34560925375))) (node (node (lf 14105727527) (lf 7190827272011806) (lf 14105727527) (lf 14105727527)) (node (lf 16543263) (lf 14523743364132) (lf 16543263) (lf 16543263)) (node (lf 32815693) (lf 16386939738124) (lf 32815693) (lf 32815693)) (node (lf 200005) (lf 8316592432643122) (lf 200005) (lf 200005))))) (node (node (node (node (lf 71301) (lf 212315) (lf 8319479455993912) (lf 71301)) (node (lf 31319216807) (lf 14589768017950) (lf 31319216807) (lf 31319216807)) (node (lf 17480567057566) (lf 16383600024618) (lf 17480567057566) (lf 17480567057566)) (node (lf 15491736383696) (lf 17615040304142) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 71179) (lf 15419376713758) (lf 71179) (lf 71179)) (node (lf 16241464267940) (lf 7190141956287532) (lf 16241464267940) (lf 16241464267940)) (node (lf 5912387943877872648) (lf 8383657005292552) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16042568028328) (lf 6696460157996068) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28628560517) (lf 7188490004479000) (lf 28628560517) (lf 28628560517)) (node (lf 58931) (lf 13218599698486) (lf 58931) (lf 58931)) (node (lf 27836386959) (lf 6909211901459464) (lf 27836386959) (lf 27836386959)) (node (lf 25303558692912) (lf 6486041387098150) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 49689) (lf 8951007156935704) (lf 49689) (lf 49689)) (node (lf 17068585) (lf 15420844195918) (lf 17068585) (lf 17068585)) (node (lf 126615) (lf 12255702310924) (lf 126615) (lf 126615)) (node (lf 218023) (lf 17616122962992) (lf 218023) (lf 218023)))) (node (node (node (lf 5509637) (lf 203117) (lf 8388199470112828) (lf 5509637)) (node (lf 8174891678910600) (lf 11979770059816) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34544647857) (lf 16246163167282) (lf 34544647857) (lf 34544647857)) (node (lf 120515) (lf 8175712672446478) (lf 120515) (lf 120515))) (node (node (lf 12336655) (lf 13769707917376) (lf 12336655) (lf 12336655)) (node (lf 14914706983) (lf 14179330202668) (lf 14914706983) (lf 14914706983)) (node (lf 31327621769) (lf 17614233421832) (lf 31327621769) (lf 31327621769)) (node (lf 61707947) (lf 6274934884556836) (lf 61707947) (lf 61707947))) (node (node (lf 78361) (lf 8948395816800280) (lf 78361) (lf 78361)) (node (lf 16020005) (lf 7261750335934528) (lf 16020005) (lf 16020005)) (node (lf 21273161) (lf 11289062546444) (lf 21273161) (lf 21273161)) (node (lf 31780407) (lf 8317827772620838) (lf 31780407) (lf 31780407))) (node (node (lf 8033879178167428) (lf 7259546749259806) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 24878076056) (lf 14527762571272) (lf 24878076056) (lf 24878076056)) (node (lf 59093705) (lf 13081412923404) (lf 59093705) (lf 59093705)) (node (lf 202021) (lf 17617733581872) (lf 202021) (lf 202021)))) (node (node (node (lf 69127) (lf 201607) (lf 17623374417982) (lf 69127)) (node (lf 6588487205) (lf 7472853348814888) (lf 6588487205) (lf 6588487205)) (node (lf 11428729413) (lf 34418293822) (lf 11428729413) (lf 11428729413)) (node (lf 62247653) (lf 6274108103346196) (lf 62247653) (lf 62247653))) (node (node (lf 7693) (lf 14595423774792) (lf 7693) (lf 7693)) (node (lf 32123999911) (lf 7472304398303278) (lf 32123999911) (lf 32123999911)) (node (lf 10354461197) (lf 8174474916549640) (lf 10354461197) (lf 10354461197)) (node (lf 16317982808236) (lf 6697697108586532) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14868143221896) (lf 11977622576152) (lf 14868143221896) (lf 14868143221896)) (node (lf 24878343847) (lf 15418964099136) (lf 24878343847) (lf 24878343847)) (node (lf 43603) (lf 12664262633484) (lf 43603) (lf 43603)) (node (lf 32823869) (lf 6697285597029418) (lf 32823869) (lf 32823869))) (node (node (lf 31050256007) (lf 7189590321421342) (lf 31050256007) (lf 31050256007)) (node (lf 32801341) (lf 14523469160462) (lf 32801341) (lf 32801341)) (node (lf 108235) (lf 16243326221324) (lf 108235) (lf 108235)) (node (lf 214327) (lf 6697698987634738) (lf 214327) (lf 214327)))) (node (node (node (lf 19149321) (lf 12528862129176) (lf 19149321) (lf 19149321)) (node (lf 8199096845) (lf 15415742873640) (lf 8199096845) (lf 8199096845)) (node (lf 8036632260609156) (lf 13487288883208) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 8315763772384276) (lf 62770855) (lf 62770855))) (node (node (lf 41481) (lf 17483252431956) (lf 41481) (lf 41481)) (node (lf 12869161) (lf 14179597589550) (lf 12869161) (lf 12869161)) (node (lf 15146256012484) (lf 8175024672367624) (lf 15146256012484) (lf 15146256012484)) (node (lf 16455422287022) (lf 17617730436132) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 57768084) (lf 13214572118040) (lf 57768084) (lf 57768084)) (node (lf 8668436978558118) (lf 17481623728200) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 45591) (lf 12666678561804) (lf 45591) (lf 45591)) (node (lf 9024756340341950) (lf 7331428933073962) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 7663276581) (lf 13215377424414) (lf 7663276581) (lf 7663276581)) (node (lf 33324575) (lf 15971281588260) (lf 33324575) (lf 33324575)) (node (lf 58043085) (lf 6203738553337870) (lf 58043085) (lf 58043085)) (node (lf 214345) (lf 17623908145202) (lf 214345) (lf 214345))))) (node (node (node (node (lf 71303) (lf 213345) (lf 17624178154552) (lf 71303)) (node (lf 24876765861) (lf 8952244912832542) (lf 24876765861) (lf 24876765861)) (node (lf 17071677) (lf 12942905735216) (lf 17071677) (lf 17071677)) (node (lf 54887) (lf 6697144399978510) (lf 54887) (lf 54887))) (node (node (lf 40705675) (lf 26213939230) (lf 40705675) (lf 40705675)) (node (lf 89647) (lf 13217256472620) (lf 89647) (lf 89647)) (node (lf 27030030985) (lf 5851894024521736) (lf 27030030985) (lf 27030030985)) (node (lf 120427) (lf 8385310030842916) (lf 120427) (lf 120427))) (node (node (lf 8139287) (lf 10878109891608) (lf 8139287) (lf 8139287)) (node (lf 16654588003474) (lf 7895342573983798) (lf 16654588003474) (lf 16654588003474)) (node (lf 8389164252632206) (lf 17617723096072) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64874163) (lf 6626916315456550) (lf 64874163) (lf 64874163))) (node (node (lf 20003) (lf 8951419473799192) (lf 20003) (lf 20003)) (node (lf 31748649) (lf 15421649502292) (lf 31748649) (lf 31748649)) (node (lf 23374409) (lf 13492657610764) (lf 23374409) (lf 23374409)) (node (lf 198925) (lf 8175442357940272) (lf 198925) (lf 198925)))) (node (node (node (lf 9705989) (lf 213361) (lf 17623373893692) (lf 9705989)) (node (lf 12343851) (lf 12529524829224) (lf 12343851) (lf 12343851)) (node (lf 34544644785) (lf 12943979477048) (lf 34544644785) (lf 34544644785)) (node (lf 8530729332999330) (lf 8175850111400974) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27824823947) (lf 14594341644352) (lf 27824823947) (lf 27824823947)) (node (lf 23802500775) (lf 15416280793132) (lf 23802500775) (lf 23802500775)) (node (lf 8177095005538440) (lf 6485350165793800) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32823909) (lf 7330466055086116) (lf 32823909) (lf 32823909))) (node (node (lf 5047131659050690568) (lf 7189452077160472) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 29205) (lf 7262025213843520) (lf 29205) (lf 29205)) (node (lf 25469513) (lf 12663457324044) (lf 25469513) (lf 25469513)) (node (lf 66973415) (lf 8389845784776742) (lf 66973415) (lf 66973415))) (node (node (lf 5298136284355380230) (lf 11566111019038) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16546347) (lf 28358748172) (lf 16546347) (lf 16546347)) (node (lf 47691) (lf 16242520911884) (lf 47691) (lf 47691)) (node (lf 200999) (lf 17618538891312) (lf 200999) (lf 200999)))) (node (node (node (lf 37556871) (lf 215421) (lf 17623912863812) (lf 37556871)) (node (lf 8199099941) (lf 8950596987555880) (lf 8199099941) (lf 8199099941)) (node (lf 28642218693) (lf 16386429344872) (lf 28642218693) (lf 28642218693)) (node (lf 62245541) (lf 17614236567572) (lf 62245541) (lf 62245541))) (node (node (lf 12852745) (lf 15420594372684) (lf 12852745) (lf 12852745)) (node (lf 25681546895) (lf 8950048037044270) (lf 25681546895) (lf 25681546895)) (node (lf 14649952781) (lf 6486037360566280) (lf 14649952781) (lf 14649952781)) (node (lf 33349167) (lf 8386546981433380) (lf 33349167) (lf 33349167))) (node (node (lf 81563) (lf 7190139271932952) (lf 81563) (lf 81563)) (node (lf 25684176535) (lf 17480549986368) (lf 25684176535) (lf 25684176535)) (node (lf 108179) (lf 11704333781004) (lf 108179) (lf 108179)) (node (lf 13449173917023294) (lf 6627329169190954) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 8104935117636742) (lf 8948808938970142) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50428588) (lf 14522665423892) (lf 50428588) (lf 50428588)) (node (lf 104091) (lf 16244131530764) (lf 104091) (lf 104091)) (node (lf 209815) (lf 6697973865543730) (lf 209815) (lf 209815)))) (node (node (node (lf 22722974343) (lf 13770107686936) (lf 22722974343) (lf 22722974343)) (node (lf 23801976485) (lf 17477328760872) (lf 23801976485) (lf 23801976485)) (node (lf 60658375) (lf 16373517916168) (lf 60658375) (lf 60658375)) (node (lf 119401) (lf 17616920932372) (lf 119401) (lf 119401))) (node (node (lf 39660179) (lf 30115952736) (lf 39660179) (lf 39660179)) (node (lf 25133) (lf 14591915501614) (lf 25133) (lf 25133)) (node (lf 16247379040964) (lf 6908799584595976) (lf 16247379040964) (lf 16247379040964)) (node (lf 29153873) (lf 8388196248887332) (lf 29153873) (lf 29153873))) (node (node (lf 25677346447) (lf 7472851201331224) (lf 25677346447) (lf 25677346447)) (node (lf 8668436843023510) (lf 14595942033484) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111315) (lf 34403273740) (lf 111315) (lf 111315)) (node (lf 34560918209) (lf 8317003675764778) (lf 34560918209) (lf 34560918209))) (node (node (lf 14107824677) (lf 7895064474849310) (lf 14107824677) (lf 14107824677)) (node (lf 25954184879) (lf 34415134756) (lf 25954184879) (lf 25954184879)) (node (lf 48719) (lf 8385169639098382) (lf 48719) (lf 48719)) (node (lf 216397) (lf 8175718309591096) (lf 216397) (lf 216397))))) (node (node (node (node (lf 75403) (lf 220075) (lf 8316593774820412) (lf 75403)) (node (lf 31321313957) (lf 11842330056744) (lf 31321313957) (lf 31321313957)) (node (lf 17070641) (lf 15971284734000) (lf 17070641) (lf 17070641)) (node (lf 124645) (lf 8315625528123406) (lf 124645) (lf 124645))) (node (node (lf 53302923) (lf 14041901471788) (lf 53302923) (lf 53302923)) (node (lf 6589009423) (lf 13767013339180) (lf 6589009423) (lf 6589009423)) (node (lf 29180138181) (lf 6485212726839304) (lf 29180138181) (lf 29180138181)) (node (lf 62773995) (lf 6485628801799204) (lf 62773995) (lf 62773995))) (node (node (lf 41759383) (lf 6415121007530008) (lf 41759383) (lf 41759383)) (node (lf 14968357) (lf 14592988194870) (lf 14968357) (lf 14968357)) (node (lf 13040393805) (lf 8177086256685064) (lf 13040393805) (lf 13040393805)) (node (lf 62067) (lf 8175441015762982) (lf 62067) (lf 62067))) (node (node (lf 85667) (lf 20433661976) (lf 85667) (lf 85667)) (node (lf 16257413657) (lf 30097338464) (lf 16257413657) (lf 16257413657)) (node (lf 31769177) (lf 16378886643724) (lf 31769177) (lf 31769177)) (node (lf 218393) (lf 6697973597108272) (lf 218393) (lf 218393)))) (node (node (node (lf 18106885) (lf 219505) (lf 7331843934292030) (lf 18106885)) (node (lf 31587130027) (lf 7190828614189096) (lf 31587130027) (lf 31587130027)) (node (lf 17618139969712) (lf 34415145016) (lf 17618139969712) (lf 17618139969712)) (node (lf 27576901) (lf 8177087061991438) (lf 27576901) (lf 27576901))) (node (node (lf 27829018247) (lf 25801293859) (lf 27829018247) (lf 27829018247)) (node (lf 25682075303) (lf 6767929756511278) (lf 25682075303) (lf 25682075303)) (node (lf 104011) (lf 8174200038640648) (lf 104011) (lf 104011)) (node (lf 16805829165) (lf 17615851380772) (lf 16805829165) (lf 16805829165))) (node (node (lf 24870464137) (lf 6415533324393496) (lf 24870464137) (lf 24870464137)) (node (lf 93751) (lf 8950875086690368) (lf 93751) (lf 93751)) (node (lf 30253883085) (lf 15962004790284) (lf 30253883085) (lf 30253883085)) (node (lf 31773241) (lf 6626779413372970) (lf 31773241) (lf 31773241))) (node (node (lf 5299825684776764422) (lf 7189452882466846) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16541227) (lf 28366102540) (lf 16541227) (lf 16541227)) (node (lf 6237280849675981850) (lf 13494268229644) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 199979) (lf 17620149510192) (lf 199979) (lf 199979)))) (node (node (node (lf 39657095) (lf 210303) (lf 8390126299830352) (lf 39657095)) (node (lf 14645746219) (lf 14041354377256) (lf 14645746219) (lf 14645746219)) (node (lf 28641168005) (lf 9776422983688) (lf 28641168005) (lf 28641168005)) (node (lf 27577895) (lf 8315214016566292) (lf 27577895) (lf 27577895))) (node (node (lf 21258767) (lf 15420854419534) (lf 21258767) (lf 21258767)) (node (lf 6697148857535630) (lf 13767280726062) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 5984586550283110412) (lf 7330462296989704) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 34288293583) (lf 7331290688813092) (lf 34288293583) (lf 34288293583))) (node (node (lf 41760395) (lf 12527377345560) (lf 41760395) (lf 41760395)) (node (lf 25683650215) (lf 14045648296008) (lf 25683650215) (lf 25683650215)) (node (lf 29181184661) (lf 12941289080844) (lf 29181184661) (lf 29181184661)) (node (lf 34560931567) (lf 17616926699562) (lf 34560931567) (lf 34560931567))) (node (node (lf 7661178405) (lf 12528182651934) (lf 7661178405) (lf 7661178405)) (node (lf 17071647) (lf 16246155302932) (lf 17071647) (lf 17071647)) (node (lf 25475661) (lf 16383181627404) (lf 25475661) (lf 25475661)) (node (lf 219457) (lf 8386823738390578) (lf 219457) (lf 219457)))) (node (node (node (lf 27017941637) (lf 21917397016) (lf 27017941637) (lf 27017941637)) (node (lf 31855040165) (lf 7189592200469548) (lf 31855040165) (lf 31855040165)) (node (lf 8106588688450694) (lf 5991119685426184) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31773225) (lf 17620142170132) (lf 31773225) (lf 31773225))) (node (node (lf 7400970914441363) (lf 34142485624) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25950510765) (lf 8952247060316206) (lf 25950510765) (lf 25950510765)) (node (lf 6020685853485732878) (lf 8386543223336968) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29139505) (lf 17623367602212) (lf 29139505) (lf 29139505))) (node (node (lf 15281266961550) (lf 7262019845134360) (lf 15281266961550) (lf 15281266961550)) (node (lf 14970393) (lf 8952251086848076) (lf 14970393) (lf 14970393)) (node (lf 111255) (lf 12942094390284) (lf 111255) (lf 111255)) (node (lf 34560655552) (lf 8319477576945706) (lf 34560655552) (lf 34560655552))) (node (node (lf 14105727497) (lf 14040011151390) (lf 14105727497) (lf 14105727497)) (node (lf 34276212399) (lf 14527770435622) (lf 34276212399) (lf 34276212399)) (node (lf 114383) (lf 7329775907523598) (lf 114383) (lf 114383)) (node (lf 216399) (lf 8175855748545592) (lf 216399) (lf 216399)))))) (node (node (node (node (node (lf 5639) (lf 217429) (lf 17618540988472) (lf 5639)) (node (lf 31317118629) (lf 14177451154462) (lf 31317118629) (lf 31317118629)) (node (lf 34275679903) (lf 14526160865322) (lf 34275679903) (lf 34275679903)) (node (lf 34553051857) (lf 7330050785432590) (lf 34553051857) (lf 34553051857))) (node (node (lf 13766479907972) (lf 13216058474526) (lf 13766479907972) (lf 13766479907972)) (node (lf 31859235493) (lf 11980306930732) (lf 31859235493) (lf 31859235493)) (node (lf 14114132489) (lf 7328125834763272) (lf 14114132489) (lf 14114132489)) (node (lf 31332864681) (lf 6203878945082404) (lf 31332864681) (lf 31332864681))) (node (node (lf 55913107) (lf 6414433812757528) (lf 55913107) (lf 55913107)) (node (lf 25816292520) (lf 7261199237939254) (lf 25816292520) (lf 25816292520)) (node (lf 32132931271) (lf 8175711867140104) (lf 32132931271) (lf 32132931271)) (node (lf 25303559753808) (lf 6626366559638566) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 33311) (lf 7473263518194712) (lf 33311) (lf 33311)) (node (lf 7664849433) (lf 14596209420366) (lf 7664849433) (lf 7664849433)) (node (lf 114327) (lf 16240641856524) (lf 114327) (lf 114327)) (node (lf 201607) (lf 6697286402335792) (lf 201607) (lf 201607)))) (node (node (node (lf 6836920372497540) (lf 207209) (lf 17618542037052) (lf 6836920372497540)) (node (lf 31321313929) (lf 7471066642406440) (lf 31321313929) (lf 31321313929)) (node (lf 34544647869) (lf 14524552343602) (lf 34544647869) (lf 34544647869)) (node (lf 118467) (lf 8316175283941390) (lf 118467) (lf 118467))) (node (node (lf 20208141) (lf 26220228662) (lf 20208141) (lf 20208141)) (node (lf 14910510631) (lf 14041891248172) (lf 14910510631) (lf 14910510631)) (node (lf 31325522569) (lf 8174062599686152) (lf 31325522569) (lf 31325522569)) (node (lf 62772939) (lf 8315216164049956) (lf 62772939) (lf 62772939))) (node (node (lf 41758343) (lf 7892864646271000) (lf 41758343) (lf 41758343)) (node (lf 13388309) (lf 8952248134058038) (lf 13388309) (lf 13388309)) (node (lf 25469519) (lf 8389841758244872) (lf 25469519) (lf 25469519)) (node (lf 64085) (lf 17617462523942) (lf 64085) (lf 64085))) (node (node (lf 5263725831013024772) (lf 6766965536346142) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25952604825) (lf 14523467587592) (lf 25952604825) (lf 25952604825)) (node (lf 59093717) (lf 16241715602444) (lf 59093717) (lf 59093717)) (node (lf 220447) (lf 8386823469955120) (lf 220447) (lf 220447)))) (node (node (node (lf 51718789) (lf 217465) (lf 8388199738548286) (lf 51718789)) (node (lf 16103487915146) (lf 8950047231737896) (lf 16103487915146) (lf 16103487915146)) (node (lf 102083) (lf 34415147068) (lf 102083) (lf 102083)) (node (lf 51781) (lf 8389842563551246) (lf 51781) (lf 51781))) (node (node (lf 14179607584394) (lf 26222852160) (lf 14179607584394) (lf 14179607584394)) (node (lf 32124526223) (lf 8949360842271790) (lf 32124526223) (lf 32124526223)) (node (lf 61710027) (lf 6626362533106696) (lf 61710027) (lf 61710027)) (node (lf 31871060140) (lf 8386134664569892) (lf 31871060140) (lf 31871060140))) (node (node (lf 14863981684872) (lf 7471064494922776) (lf 14863981684872) (lf 14863981684872)) (node (lf 5588619561984091158) (lf 7895893671979072) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 30119664844) (lf 11702186289164) (lf 30119664844) (lf 30119664844)) (node (lf 66975475) (lf 17615852953642) (lf 66975475) (lf 66975475))) (node (node (lf 31052354215) (lf 8948671500015646) (lf 31052354215) (lf 31052354215)) (node (lf 31277) (lf 31193878540) (lf 31277) (lf 31277)) (node (lf 113307) (lf 34409052172) (lf 113307) (lf 113307)) (node (lf 220463) (lf 17623907620912) (lf 220463) (lf 220463)))) (node (node (node (lf 6977933276680327) (lf 219519) (lf 17624190737512) (lf 6977933276680327)) (node (lf 8200149517) (lf 14591109146664) (lf 8200149517) (lf 8200149517)) (node (lf 8036632798268098) (lf 12662652016648) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 17615847186452) (lf 61197991) (lf 61197991))) (node (node (lf 41485) (lf 28505337940) (lf 41485) (lf 41485)) (node (lf 8386960790473870) (lf 14042158635054) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31864494789) (lf 6486174799520776) (lf 31864494789) (lf 31864494789)) (node (lf 34288279215) (lf 7331428127767588) (lf 34288279215) (lf 34288279215))) (node (node (lf 29577262228) (lf 7261195211407384) (lf 29577262228) (lf 29577262228)) (node (lf 25683644055) (lf 14595405162568) (lf 25683644055) (lf 25683644055)) (node (lf 15146928408724) (lf 16239836547084) (lf 15146928408724) (lf 15146928408724)) (node (lf 34291441343) (lf 8316453919946794) (lf 34291441343) (lf 34291441343))) (node (node (lf 7661178377) (lf 7261196016713758) (lf 7661178377) (lf 7661178377)) (node (lf 33324599) (lf 14524548673572) (lf 33324599) (lf 33324599)) (node (lf 59095765) (lf 34421659660) (lf 59095765) (lf 59095765)) (node (lf 202053) (lf 17617734106162) (lf 202053) (lf 202053))))) (node (node (node (node (lf 75397) (lf 218459) (lf 17623372845112) (lf 75397)) (node (lf 24874667657) (lf 8951420279105566) (lf 24874667657) (lf 24874667657)) (node (lf 17480567053470) (lf 14523746509872) (lf 17480567053470) (lf 17480567053470)) (node (lf 17622443342040) (lf 6274931931766798) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 3938827) (lf 21918969886) (lf 3938827) (lf 3938827)) (node (lf 16243075668650) (lf 7471616935095340) (lf 16243075668650) (lf 16243075668650)) (node (lf 5912387943877871624) (lf 17611280620552) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16042568028328) (lf 7329778860313636) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 55913093) (lf 7258858749180952) (lf 55913093) (lf 55913093)) (node (lf 32662972051) (lf 8950049110786102) (lf 32662972051) (lf 32662972051)) (node (lf 32132402831) (lf 7331424369671176) (lf 32132402831) (lf 32132402831)) (node (lf 25303290257456) (lf 7330466323521574) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 25461273) (lf 7895888303269912) (lf 25461273) (lf 25461273)) (node (lf 17068569) (lf 8952251355283534) (lf 17068569) (lf 17068569)) (node (lf 8670640303869078) (lf 12668020744204) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 220075) (lf 6627329974497328) (lf 220075) (lf 220075)))) (node (node (node (lf 9703941) (lf 207213) (lf 17620152655932) (lf 9703941)) (node (lf 8175441434724488) (lf 8948810281147432) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 25953661617) (lf 16383602121778) (lf 25953661617) (lf 25953661617)) (node (lf 120483) (lf 8316450161850382) (lf 120483) (lf 120483))) (node (node (lf 20725263) (lf 13770118172736) (lf 20725263) (lf 20725263)) (node (lf 14910508559) (lf 14591646017580) (lf 14910508559) (lf 14910508559)) (node (lf 31329718921) (lf 5992768952880136) (lf 31329718921) (lf 31329718921)) (node (lf 8812479994762410) (lf 6486041118662692) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6564361) (lf 6133920906631192) (lf 6564361) (lf 6564361)) (node (lf 31289) (lf 7895069038252096) (lf 31289) (lf 31289)) (node (lf 25469517) (lf 11426502024204) (lf 25469517) (lf 25469517)) (node (lf 33353271) (lf 8388196517322790) (lf 33353271) (lf 33353271))) (node (node (lf 15690632610948) (lf 7470652983365662) (lf 15690632610948) (lf 15690632610948)) (node (lf 13219017609368) (lf 15352396292104) (lf 13219017609368) (lf 13219017609368)) (node (lf 59093657) (lf 13493731356684) (lf 59093657) (lf 59093657)) (node (lf 207141) (lf 7331842055243824) (lf 207141) (lf 207141)))) (node (node (node (lf 3936775) (lf 211325) (lf 17623911290942) (lf 3936775)) (node (lf 8200149547) (lf 7895065817026600) (lf 8200149547) (lf 8200149547)) (node (lf 5840188786643076100) (lf 16246171031632) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 6485214337452052) (lf 61196997) (lf 61196997))) (node (node (lf 12852749) (lf 26894725192) (lf 12852749) (lf 12852749)) (node (lf 25681548943) (lf 7894516866514990) (lf 25681548943) (lf 25681548943)) (node (lf 14651005509) (lf 8315212405953544) (lf 14651005509) (lf 14651005509)) (node (lf 31869474988) (lf 7331015810904100) (lf 31869474988) (lf 31869474988))) (node (node (lf 14868143220872) (lf 8948808133663768) (lf 14868143220872) (lf 14868143220872)) (node (lf 24878343831) (lf 15418965147712) (lf 24878343831) (lf 24878343831)) (node (lf 109267) (lf 16237689055244) (lf 109267) (lf 109267)) (node (lf 13378667731269692) (lf 8175029235770410) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 6415535501558918) (lf 7893277768440862) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 16794286637) (lf 14524542906382) (lf 16794286637) (lf 16794286637)) (node (lf 128723) (lf 16380765699084) (lf 128723) (lf 128723)) (node (lf 219447) (lf 8316180115779634) (lf 219447) (lf 219447)))) (node (node (node (lf 19157513) (lf 13424765463576) (lf 19157513) (lf 19157513)) (node (lf 14645746213) (lf 15415743922216) (lf 14645746213) (lf 14645746213)) (node (lf 8036632797480068) (lf 14311925749768) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 17616115622932) (lf 64868007) (lf 64868007))) (node (node (lf 21258761) (lf 30107562080) (lf 21258761) (lf 21258761)) (node (lf 17064495) (lf 14179598638126) (lf 17064495) (lf 17064495)) (node (lf 16245767640260) (lf 17616112477192) (lf 16245767640260) (lf 16245767640260)) (node (lf 17486886575278) (lf 7331840444631076) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 81439) (lf 13214573166616) (lf 81439) (lf 81439)) (node (lf 8668436978558102) (lf 7895482965728332) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 60999) (lf 12941557517324) (lf 60999) (lf 60999)) (node (lf 9024756338244798) (lf 8316591358901290) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 6587435529) (lf 13215378472990) (lf 6587435529) (lf 6587435529)) (node (lf 17062194735) (lf 16246159497252) (lf 17062194735) (lf 17062194735)) (node (lf 113365) (lf 6625951021549582) (lf 113365) (lf 113365)) (node (lf 216393) (lf 6697974670850104) (lf 216393) (lf 216393))))) (node (node (node (node (lf 75399) (lf 215393) (lf 6909218880781372) (lf 75399)) (node (lf 23800924809) (lf 21238968350) (lf 23800924809) (lf 23800924809)) (node (lf 17071673) (lf 14525088692272) (lf 17071673) (lf 17071673)) (node (lf 6381115388755739682) (lf 6908250634084366) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 44899979) (lf 17476666063902) (lf 44899979) (lf 44899979)) (node (lf 6589011495) (lf 13217257521196) (lf 6589011495) (lf 6589011495)) (node (lf 31327621831) (lf 5992631513925640) (lf 31327621831) (lf 31327621831)) (node (lf 29153899) (lf 17614509198372) (lf 29153899) (lf 29153899))) (node (node (lf 14430743) (lf 10878110940184) (lf 14430743) (lf 14430743)) (node (lf 32527697042) (lf 14043233425462) (lf 32527697042) (lf 32527697042)) (node (lf 8389164252630158) (lf 7331836686534664) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65922739) (lf 8175028698899494) (lf 65922739) (lf 65922739))) (node (node (lf 22051) (lf 15413595389976) (lf 22051) (lf 22051)) (node (lf 31748633) (lf 28486725716) (lf 31748633) (lf 31748633)) (node (lf 31765077) (lf 14317294477324) (lf 31765077) (lf 31765077)) (node (lf 203021) (lf 8316179847344176) (lf 203021) (lf 203021)))) (node (node (node (lf 18094597) (lf 215409) (lf 8390123615475772) (lf 18094597)) (node (lf 14373640747) (lf 12529525877800) (lf 14373640747) (lf 14373640747)) (node (lf 13288409755824) (lf 14525359225912) (lf 13288409755824) (lf 13288409755824)) (node (lf 117349) (lf 17617724668942) (lf 117349) (lf 117349))) (node (node (lf 27829018251) (lf 14594751899712) (lf 27829018251) (lf 27829018251)) (node (lf 25682075307) (lf 23118016556) (lf 25682075307) (lf 25682075307)) (node (lf 8177644761352328) (lf 6626087655197704) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32823885) (lf 8174890991509540) (lf 32823885) (lf 32823885))) (node (node (lf 20574972553) (lf 11840182573080) (lf 20574972553) (lf 20574972553)) (node (lf 31269) (lf 7895343916161088) (lf 31269) (lf 31269)) (node (lf 41545) (lf 12938336279564) (lf 41545) (lf 41545)) (node (lf 66973367) (lf 17623368126502) (lf 66973367) (lf 66973367))) (node (node (lf 5299825684777029154) (lf 8948396622106654) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16546331) (lf 28362950668) (lf 16546331) (lf 16546331)) (node (lf 42571) (lf 16379960389644) (lf 42571) (lf 42571)) (node (lf 202023) (lf 8177091625394224) (lf 202023) (lf 202023)))) (node (node (node (lf 39654023) (lf 217469) (lf 8319482677219408) (lf 39654023)) (node (lf 6051088909) (lf 7473128226723880) (lf 6051088909) (lf 6051088909)) (node (lf 30789702341) (lf 34420663912) (lf 30789702341) (lf 30789702341)) (node (lf 60132005) (lf 6204151675507732) (lf 60132005) (lf 60132005))) (node (node (lf 21241353) (lf 27431596108) (lf 21241353) (lf 21241353)) (node (lf 32128196263) (lf 7191379175313454) (lf 32128196263) (lf 32128196263)) (node (lf 5984586550283113540) (lf 6626774849970184) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29138479) (lf 17616925126692) (lf 29138479) (lf 29138479))) (node (node (lf 79507) (lf 7260508016634904) (lf 79507) (lf 79507)) (node (lf 33201943223) (lf 17480549988416) (lf 33201943223) (lf 33201943223)) (node (lf 109141) (lf 12116652214284) (lf 109141) (lf 109141)) (node (lf 13449173914926142) (lf 6908804147998762) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 8104935922943110) (lf 6767927609027614) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 97855) (lf 14523470733332) (lf 97855) (lf 97855)) (node (lf 128667) (lf 34411153420) (lf 128667) (lf 128667)) (node (lf 211265) (lf 6909080099649586) (lf 211265) (lf 211265)))) (node (node (node (lf 27017941639) (lf 14182424550424) (lf 27017941639) (lf 27017941639)) (node (lf 25413638827) (lf 17477328762920) (lf 25413638827) (lf 25413638827)) (node (lf 52792967) (lf 34395396104) (lf 52792967) (lf 52792967)) (node (lf 27577929) (lf 8316450967156756) (lf 27577929) (lf 27577929))) (node (node (lf 47000211) (lf 17484854656096) (lf 47000211) (lf 47000211)) (node (lf 25129) (lf 8951422426589230) (lf 25129) (lf 25129)) (node (lf 106063) (lf 7331012052807688) (lf 106063) (lf 106063)) (node (lf 29153841) (lf 17620146364452) (lf 29153841) (lf 29153841))) (node (node (lf 15277104901262) (lf 7895063669542936) (lf 15277104901262) (lf 15277104901262)) (node (lf 94777) (lf 8951426453121100) (lf 94777) (lf 94777)) (node (lf 114393) (lf 12117457523724) (lf 114393) (lf 114393)) (node (lf 67501280) (lf 8177090820087850) (lf 67501280) (lf 67501280))) (node (node (lf 14103628297) (lf 13765133242398) (lf 14103628297) (lf 14103628297)) (node (lf 25954184863) (lf 34418280484) (lf 25954184863) (lf 25954184863)) (node (lf 65119) (lf 17614234994702) (lf 65119) (lf 65119)) (node (lf 218445) (lf 8316455798995000) (lf 218445) (lf 218445))))) (node (node (node (node (lf 83595) (lf 197987) (lf 17617736727612) (lf 83595)) (node (lf 31317117577) (lf 11842331105320) (lf 31317117577) (lf 31317117577)) (node (lf 17068593) (lf 16246162642992) (lf 17068593) (lf 17068593)) (node (lf 117443) (lf 8385994272825358) (lf 117443) (lf 117443))) (node (node (lf 13904191757451) (lf 13426113413166) (lf 13904191757451) (lf 13904191757451)) (node (lf 14911036967) (lf 8950597524426796) (lf 14911036967) (lf 14911036967)) (node (lf 31327621829) (lf 6625950216243208) (lf 31327621829) (lf 31327621829)) (node (lf 65919723) (lf 6626366291203108) (lf 65919723) (lf 65919723))) (node (node (lf 40185479) (lf 6766964731039768) (lf 40185479) (lf 40185479)) (node (lf 14968341) (lf 14592989243446) (lf 14968341) (lf 14968341)) (node (lf 21274189) (lf 8317823746088968) (lf 21274189) (lf 21274189)) (node (lf 64115) (lf 8316178505166886) (lf 64115) (lf 64115))) (node (node (lf 87715) (lf 17475181277208) (lf 87715) (lf 87715)) (node (lf 16255308313) (lf 17484844953696) (lf 16255308313) (lf 16255308313)) (node (lf 25473561) (lf 34405900300) (lf 25473561) (lf 25473561)) (node (lf 210207) (lf 6909079831214128) (lf 210207) (lf 210207)))) (node (node (node (lf 39129733) (lf 203659) (lf 8176268870715454) (lf 39129733)) (node (lf 31587128971) (lf 7472303592996904) (lf 31587128971) (lf 31587128971)) (node (lf 17618139967664) (lf 34418290744) (lf 17618139967664) (lf 17618139967664)) (node (lf 27576869) (lf 8317824551395342) (lf 27576869) (lf 27576869))) (node (node (lf 27829026447) (lf 25812594752) (lf 27829026447) (lf 27829026447)) (node (lf 23802498703) (lf 7471617203530798) (lf 23802498703) (lf 23802498703)) (node (lf 20748875) (lf 8314937528044552) (lf 20748875) (lf 20748875)) (node (lf 6561611424266754092) (lf 6486178557617188) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 29165431433) (lf 6767377047903256) (lf 29165431433) (lf 29165431433)) (node (lf 8470687283) (lf 7473268886903872) (lf 8470687283) (lf 8470687283)) (node (lf 30253883081) (lf 16236883745804) (lf 30253883081) (lf 30253883081)) (node (lf 13237654827085880) (lf 6908254392180778) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 24607806119) (lf 7259821627168798) (lf 24607806119) (lf 24607806119)) (node (lf 11056284949308442) (lf 28366627852) (lf 11056284949308442) (lf 11056284949308442)) (node (lf 114397) (lf 14318905096204) (lf 114397) (lf 114397)) (node (lf 203051) (lf 8319478382252080) (lf 203051) (lf 203051)))) (node (node (node (lf 43851399) (lf 211867) (lf 17623916009552) (lf 43851399)) (node (lf 14641550861) (lf 7895478133890088) (lf 14641550861) (lf 14641550861)) (node (lf 30788651653) (lf 11288257239048) (lf 30788651653) (lf 30788651653)) (node (lf 29150759) (lf 6274932737073172) (lf 29150759) (lf 29150759))) (node (node (lf 6665) (lf 27700031566) (lf 6665) (lf 6665)) (node (lf 8386960926004390) (lf 13767281774638) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105348805) (lf 8174887233413128) (lf 28105348805) (lf 28105348805)) (node (lf 34288293551) (lf 8175715625236516) (lf 34288293551) (lf 34288293551))) (node (node (lf 49624725) (lf 12527378394136) (lf 49624725) (lf 49624725)) (node (lf 25683650199) (lf 14045649344584) (lf 25683650199) (lf 25683650199)) (node (lf 15147331855556) (lf 13078728558604) (lf 15147331855556) (lf 15147331855556)) (node (lf 34560931519) (lf 6697972791801898) (lf 34560931519) (lf 34560931519))) (node (node (lf 5513169417) (lf 12528183700510) (lf 5513169417) (lf 5513169417)) (node (lf 33325631) (lf 14522669618212) (lf 33325631) (lf 33325631)) (node (lf 32817757) (lf 34414305292) (lf 32817757) (lf 32817757)) (node (lf 220481) (lf 17617465669682) (lf 220481) (lf 220481)))) (node (node (node (lf 27022135941) (lf 26212364312) (lf 27022135941) (lf 27022135941)) (node (lf 31859235499) (lf 7259960945171500) (lf 31859235499) (lf 31859235499)) (node (lf 102985) (lf 6202225919532040) (lf 102985) (lf 102985)) (node (lf 27562537) (lf 17623363407892) (lf 27562537) (lf 27562537))) (node (node (lf 76309) (lf 34142485628) (lf 76309) (lf 76309)) (node (lf 25950510761) (lf 23386452014) (lf 25950510761) (lf 25950510761)) (node (lf 6020685853485730830) (lf 17616917786632) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 28627537) (lf 8390120394250276) (lf 28627537) (lf 28627537))) (node (node (lf 7824008685366414) (lf 7895338547451928) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 31748663) (lf 27412983884) (lf 31748663) (lf 31748663)) (node (lf 108231) (lf 13079533868044) (lf 108231) (lf 108231)) (node (lf 34560655552) (lf 17623369175082) (lf 34560655552) (lf 34560655552))) (node (node (lf 14107824649) (lf 14040012199966) (lf 14107824649) (lf 14107824649)) (node (lf 34276212383) (lf 14523476500522) (lf 34276212383) (lf 34276212383)) (node (lf 130783) (lf 8174200843947022) (lf 130783) (lf 130783)) (node (lf 218447) (lf 8316593237949496) (lf 218447) (lf 218447)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214359) (lf 8177092699136056) (lf 4650039322884967428)) (node (lf 24876765863) (lf 7895889108576286) (lf 24876765863) (lf 24876765863)) (node (lf 13219822918814) (lf 15971283161130) (lf 13219822918814) (lf 13219822918814)) (node (lf 34553049809) (lf 8174475721856014) (lf 34553049809) (lf 34553049809))) (node (node (lf 13766483841670) (lf 13426109218846) (lf 13766483841670) (lf 13766483841670)) (node (lf 12942929384612) (lf 8948810818018348) (lf 12942929384612) (lf 12942929384612)) (node (lf 5912387943877872708) (lf 8172550771186696) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333140680) (lf 6485353923890212) (lf 31333140680) (lf 31333140680))) (node (node (lf 40184453) (lf 6766277536267288) (lf 40184453) (lf 40184453)) (node (lf 25816291496) (lf 7894517940256822) (lf 25816291496) (lf 25816291496)) (node (lf 28105870991) (lf 8316449356544008) (lf 28105870991) (lf 28105870991)) (node (lf 25303559753776) (lf 8174478943081510) (lf 25303559753776) (lf 25303559753776))) (node (node (lf 49695) (lf 14176644799512) (lf 49695) (lf 49695)) (node (lf 16255315497) (lf 14596210468942) (lf 16255315497) (lf 16255315497)) (node (lf 126663) (lf 16378081334284) (lf 126663) (lf 126663)) (node (lf 201987) (lf 7330605104653360) (lf 201987) (lf 201987)))) (node (node (node (lf 68101) (lf 209257) (lf 8177093236006972) (lf 68101)) (node (lf 6486041818646664) (lf 7893279110618152) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 25954185905) (lf 14526162962482) (lf 25954185905) (lf 25954185905)) (node (lf 118435) (lf 6909075267811342) (lf 118435) (lf 118435))) (node (node (lf 9434640309031940) (lf 24470419510) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14914706987) (lf 8950872402335788) (lf 14914706987) (lf 14914706987)) (node (lf 31329723081) (lf 8314800089090056) (lf 31329723081) (lf 31329723081)) (node (lf 62772907) (lf 8385584908751908) (lf 62772907) (lf 62772907))) (node (node (lf 48053911) (lf 11565304664088) (lf 48053911) (lf 48053911)) (node (lf 26149) (lf 24460193846) (lf 26149) (lf 26149)) (node (lf 25469519) (lf 17623360262152) (lf 25469519) (lf 25469519)) (node (lf 126583) (lf 8175853332626470) (lf 126583) (lf 126583))) (node (node (lf 11842341913732) (lf 7048440515153950) (lf 11842341913732) (lf 11842341913732)) (node (lf 25818393768) (lf 14524541333512) (lf 25818393768) (lf 25818393768)) (node (lf 56994505) (lf 34406425612) (lf 56994505) (lf 56994505)) (node (lf 198949) (lf 17617465145392) (lf 198949) (lf 198949)))) (node (node (node (lf 51726981) (lf 219513) (lf 17620153180222) (lf 51726981)) (node (lf 16103756350602) (lf 7191378370007080) (lf 16103756350602) (lf 16103756350602)) (node (lf 104131) (lf 34418292796) (lf 104131) (lf 104131)) (node (lf 51749) (lf 8390117441460238) (lf 51749) (lf 51749))) (node (node (lf 14179607584390) (lf 17480559688768) (lf 14179607584390) (lf 14179607584390)) (node (lf 25681548967) (lf 7190829419495470) (lf 25681548967) (lf 25681548967)) (node (lf 54367883) (lf 6907837511914504) (lf 54367883) (lf 54367883)) (node (lf 16317982808236) (lf 17616119817252) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14868143221908) (lf 7893276963134488) (lf 14868143221908) (lf 14868143221908)) (node (lf 5588619561984085014) (lf 14594330372160) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 30119664840) (lf 12114504722444) (lf 30119664840) (lf 30119664840)) (node (lf 66975467) (lf 6486179362923562) (lf 66975467) (lf 66975467))) (node (node (lf 24607805063) (lf 6415534129699870) (lf 24607805063) (lf 24607805063)) (node (lf 64061) (lf 67216908) (lf 64061) (lf 64061)) (node (lf 128735) (lf 14319173532684) (lf 128735) (lf 128735)) (node (lf 210231) (lf 17624176057392) (lf 210231) (lf 210231)))) (node (node (node (lf 70153) (lf 221567) (lf 17624191786092) (lf 70153)) (node (lf 14645748269) (lf 14591110195240) (lf 14645748269) (lf 14645748269)) (node (lf 7473132551373956) (lf 12937530972168) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64872167) (lf 6486176410133524) (lf 64872167) (lf 64872167))) (node (node (lf 21258765) (lf 28496951380) (lf 21258765) (lf 21258765)) (node (lf 90673) (lf 14042159683630) (lf 90673) (lf 90673)) (node (lf 31867642573) (lf 6626912288924680) (lf 31867642573) (lf 31867642573)) (node (lf 17486886587598) (lf 8175853064191012) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 57768090) (lf 7472301445513240) (lf 57768090) (lf 57768090)) (node (lf 33201942183) (lf 15420037840968) (lf 33201942183) (lf 33201942183)) (node (lf 45639) (lf 16377276024844) (lf 45639) (lf 45639)) (node (lf 34290392767) (lf 8386822664648746) (lf 34290392767) (lf 34290392767))) (node (node (lf 14107824679) (lf 7472302250819614) (lf 14107824679) (lf 14107824679)) (node (lf 16539167) (lf 14525085546532) (lf 16539167) (lf 16539167)) (node (lf 59095757) (lf 34422184972) (lf 59095757) (lf 59095757)) (node (lf 209221) (lf 17620150034482) (lf 209221) (lf 209221))))) (node (node (node (node (lf 83589) (lf 207763) (lf 8390123078604856) (lf 83589)) (node (lf 31321313959) (lf 15414400696350) (lf 31321313959) (lf 31321313959)) (node (lf 17480430476446) (lf 14524551819312) (lf 17480430476446) (lf 17480430476446)) (node (lf 17622443342032) (lf 6486038165872654) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 11278859) (lf 26213937182) (lf 11278859) (lf 11278859)) (node (lf 16243074880676) (lf 12530061700140) (lf 16243074880676) (lf 16243074880676)) (node (lf 28104298181) (lf 6484113215203336) (lf 28104298181) (lf 28104298181)) (node (lf 31333126312) (lf 8174203796737060) (lf 31333126312) (lf 31333126312))) (node (node (lf 14588969297028) (lf 7469964983286808) (lf 14588969297028) (lf 14588969297028)) (node (lf 24474633362) (lf 7472855227863094) (lf 24474633362) (lf 24474633362)) (node (lf 8389164252632262) (lf 8175849306094600) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 124531) (lf 8174891259944998) (lf 124531) (lf 124531))) (node (node (lf 49729) (lf 14588961663000) (lf 49729) (lf 49729)) (node (lf 31752761) (lf 27681419342) (lf 31752761) (lf 31752761)) (node (lf 111193) (lf 12942899699724) (lf 111193) (lf 111193)) (node (lf 206089) (lf 6697698719199280) (lf 206089) (lf 206089)))) (node (node (node (lf 18092549) (lf 209263) (lf 8319479992864828) (lf 18092549)) (node (lf 8175442375036040) (lf 6767928951204904) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34544646841) (lf 34415141938) (lf 34544646841) (lf 34544646841)) (node (lf 124611) (lf 17617456232462) (lf 124611) (lf 124611))) (node (node (lf 20733455) (lf 14044585826368) (lf 20733455) (lf 20733455)) (node (lf 5444222897855681550) (lf 14591647066156) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8177645701663940) (lf 6203875186985992) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 121453) (lf 6626778608066596) (lf 121453) (lf 121453))) (node (node (lf 7656974857) (lf 6415395885439000) (lf 7656974857) (lf 7656974857)) (node (lf 14961173) (lf 13769696645184) (lf 14961173) (lf 14961173)) (node (lf 25469517) (lf 11701380979724) (lf 25469517) (lf 25469517)) (node (lf 66973427) (lf 17620146888742) (lf 66973427) (lf 66973427))) (node (node (lf 15691169481860) (lf 7892865451577374) (lf 15691169481860) (lf 15691169481860)) (node (lf 25818386584) (lf 15971274248200) (lf 25818386584) (lf 25818386584)) (node (lf 56988313) (lf 14318368223244) (lf 56988313) (lf 56988313)) (node (lf 208165) (lf 8176266991667248) (lf 208165) (lf 208165)))) (node (node (node (lf 10228231) (lf 212349) (lf 17624179727422) (lf 10228231)) (node (lf 6588487181) (lf 13766475419688) (lf 6588487181) (lf 6588487181)) (node (lf 5840189336398889988) (lf 34418303056) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 6625951826855956) (lf 61196965) (lf 61196965))) (node (node (lf 21241357) (lf 26894727240) (lf 21241357) (lf 21241357)) (node (lf 32128196267) (lf 13217524908078) (lf 32128196267) (lf 32128196267)) (node (lf 10891856397) (lf 17615038731272) (lf 10891856397) (lf 10891856397)) (node (lf 122479) (lf 8175440747327524) (lf 122479) (lf 122479))) (node (node (lf 79387) (lf 6767926803721240) (lf 79387) (lf 79387)) (node (lf 33200369331) (lf 8952249476235328) (lf 33200369331) (lf 33200369331)) (node (lf 108227) (lf 34398545932) (lf 108227) (lf 108227)) (node (lf 130687) (lf 8315766725174314) (lf 130687) (lf 130687))) (node (node (lf 8104935923207842) (lf 11978426833950) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 32799277) (lf 15349176627214) (lf 32799277) (lf 32799277)) (node (lf 108187) (lf 34409577484) (lf 108187) (lf 108187)) (node (lf 212283) (lf 8386548860481586) (lf 212283) (lf 212283)))) (node (node (node (lf 9808654857) (lf 13216056901656) (lf 9808654857) (lf 9808654857)) (node (lf 14641547789) (lf 8952246255009832) (lf 14641547789) (lf 14641547789)) (node (lf 20746823) (lf 15961199482888) (lf 20746823) (lf 20746823)) (node (lf 60657319) (lf 6627326216400916) (lf 60657319) (lf 60657319))) (node (node (lf 41521) (lf 30115950688) (lf 41521) (lf 41521)) (node (lf 25135) (lf 7895891256059950) (lf 25135) (lf 25135)) (node (lf 16247379040970) (lf 6627324605788168) (lf 16247379040970) (lf 16247379040970)) (node (lf 17486885526702) (lf 8177090014781476) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 16530959) (lf 7191376222523416) (lf 16530959) (lf 16530959)) (node (lf 8668024526163094) (lf 14183625169996) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 36375) (lf 14315952294924) (lf 36375) (lf 36375)) (node (lf 9024755801373886) (lf 17617732009002) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 14105727525) (lf 8950045889560606) (lf 14105727525) (lf 14105727525)) (node (lf 17062194719) (lf 16247770109988) (lf 17062194719) (lf 17062194719)) (node (lf 113357) (lf 7329638468569102) (lf 113357) (lf 113357)) (node (lf 211277) (lf 6909080904955960) (lf 211277) (lf 211277))))) (node (node (node (node (lf 83591) (lf 217441) (lf 7331431348993084) (lf 83591)) (node (lf 31319216805) (lf 17475986583582) (lf 31319216805) (lf 31319216805)) (node (lf 17071665) (lf 12942908880944) (lf 17071665) (lf 17071665)) (node (lf 118501) (lf 7330463102296078) (lf 118501) (lf 118501))) (node (node (lf 53288587) (lf 17480961031198) (lf 53288587) (lf 53288587)) (node (lf 8468586027) (lf 7472853885685804) (lf 8468586027) (lf 8468586027)) (node (lf 28104298121) (lf 6203737748031496) (lf 28104298121) (lf 28104298121)) (node (lf 28628523) (lf 6204153822991396) (lf 28628523) (lf 28628523))) (node (node (lf 14433815) (lf 8947708622027800) (lf 14433815) (lf 14433815)) (node (lf 16654588003474) (lf 7895480012938294) (lf 16654588003474) (lf 16654588003474)) (node (lf 8389164117101710) (lf 8176261622958088) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17212950553778) (lf 6627328632320038) (lf 17212950553778) (lf 17212950553778))) (node (node (lf 26147) (lf 15413596438552) (lf 26147) (lf 26147)) (node (lf 8739115545) (lf 17483234340948) (lf 8739115545) (lf 8739115545)) (node (lf 23374361) (lf 15966568210444) (lf 23374361) (lf 23374361)) (node (lf 206093) (lf 8386548592046128) (lf 206093) (lf 206093)))) (node (node (node (lf 9710085) (lf 216433) (lf 17623910766652) (lf 9710085)) (node (lf 5372023466279846922) (lf 8949360036965416) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 9020487664496816) (lf 16246164740152) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 28627557) (lf 7331837491841038) (lf 28627557) (lf 28627557))) (node (node (lf 23529856647) (lf 15418975371328) (lf 23529856647) (lf 23529856647)) (node (lf 23802500751) (lf 17477865631788) (lf 23802500751) (lf 23802500751)) (node (lf 8177645701663880) (lf 6696456399899656) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32823853) (lf 8315628480913444) (lf 32823853) (lf 32823853))) (node (node (lf 24870465173) (lf 11840183621656) (lf 24870465173) (lf 24870465173)) (node (lf 31253) (lf 14044574554176) (lf 31253) (lf 31253)) (node (lf 49745) (lf 13075775757324) (lf 49745) (lf 49745)) (node (lf 64868023) (lf 6274935689863210) (lf 64868023) (lf 64868023))) (node (node (lf 5299825134215644166) (lf 6133921711937566) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16016939) (lf 29973563404) (lf 16016939) (lf 16016939)) (node (lf 63059) (lf 34408001548) (lf 63059) (lf 63059)) (node (lf 208167) (lf 8317829114798128) (lf 208167) (lf 208167)))) (node (node (node (lf 43848327) (lf 219517) (lf 8389851421921360) (lf 43848327)) (node (lf 14641550885) (lf 7895340694935592) (lf 14641550885) (lf 14641550885)) (node (lf 27567426181) (lf 16386966215788) (lf 27567426181) (lf 27567426181)) (node (lf 16248995154084) (lf 6274520420209684) (lf 16248995154084) (lf 16248995154084))) (node (node (lf 25103) (lf 27423209548) (lf 25103) (lf 25103)) (node (lf 32123997839) (lf 7261747920015406) (lf 32123997839) (lf 32123997839)) (node (lf 5984585725245949964) (lf 6697143594672136) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17074789935) (lf 6697971986495524) (lf 17074789935) (lf 17074789935))) (node (node (lf 79499) (lf 7471614250740760) (lf 79499) (lf 79499)) (node (lf 24878337687) (lf 7262026287585352) (lf 24878337687) (lf 24878337687)) (node (lf 22317589) (lf 12254091692044) (lf 22317589) (lf 22317589)) (node (lf 13449173378055230) (lf 8175441552633898) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 86569) (lf 7471615056047134) (lf 86569) (lf 86569)) (node (lf 17071671) (lf 14524544479252) (lf 17071671) (lf 17071671)) (node (lf 8811378329097370) (lf 15970863194124) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 213313) (lf 8175717504284722) (lf 213313) (lf 213313)))) (node (node (node (lf 27022135943) (lf 14594741413912) (lf 27022135943) (lf 27022135943)) (node (lf 31856089771) (lf 6415536008748076) (lf 31856089771) (lf 31856089771)) (node (lf 60661447) (lf 5780013451320328) (lf 60661447) (lf 60661447)) (node (lf 27576905) (lf 17617457805332) (lf 27576905) (lf 27576905))) (node (node (lf 47001235) (lf 42793080) (lf 47001235) (lf 47001235)) (node (lf 33329) (lf 15416548180014) (lf 33329) (lf 33329)) (node (lf 6020685853485732934) (lf 8175436989231112) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29151825) (lf 8319476771639332) (lf 29151825) (lf 29151825))) (node (node (lf 15281266963606) (lf 13764327936024) (lf 15281266963606) (lf 15281266963606)) (node (lf 17068599) (lf 15420574711884) (lf 17068599) (lf 17068599)) (node (lf 111303) (lf 12254897001484) (lf 111303) (lf 111303)) (node (lf 67501248) (lf 8317828309491754) (lf 67501248) (lf 67501248))) (node (node (lf 7663276553) (lf 13765134290974) (lf 7663276553) (lf 7663276553)) (node (lf 34276212407) (lf 14522670142502) (lf 34276212407) (lf 34276212407)) (node (lf 48671) (lf 6203875992292366) (lf 48671) (lf 48671)) (node (lf 210255) (lf 8386824543696952) (lf 210255) (lf 210255))))) (node (node (node (node (lf 99979) (lf 200035) (lf 7331843665856572) (lf 99979)) (node (lf 24876765833) (lf 6415535471877160) (lf 24876765833) (lf 24876765833)) (node (lf 11263474171670576) (lf 16383601597488) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 117411) (lf 17615845613582) (lf 117411) (lf 117411))) (node (node (lf 11803147) (lf 13426115510326) (lf 11803147) (lf 11803147)) (node (lf 8468585999) (lf 7262022529488940) (lf 8468585999) (lf 8468585999)) (node (lf 28104297097) (lf 6696318960945160) (lf 28104297097) (lf 28104297097)) (node (lf 62248651) (lf 6696735035905060) (lf 62248651) (lf 62248651))) (node (node (lf 48050839) (lf 7048439709847576) (lf 48050839) (lf 48050839)) (node (lf 29235) (lf 8951423500331062) (lf 29235) (lf 29235)) (node (lf 21274189) (lf 8388192490790920) (lf 21274189) (lf 21274189)) (node (lf 32830037) (lf 17616925650982) (lf 32830037) (lf 32830037))) (node (node (lf 91811) (lf 17475181279256) (lf 91811) (lf 91811)) (node (lf 25952612009) (lf 17484844955744) (lf 25952612009) (lf 25952612009)) (node (lf 31765065) (lf 12668289180684) (lf 31765065) (lf 31765065)) (node (lf 213279) (lf 7331292299425840) (lf 213279) (lf 213279)))) (node (node (node (lf 43324037) (lf 211321) (lf 8317006360119358) (lf 43324037)) (node (lf 11980319310986) (lf 7894516061208616) (lf 11980319310986) (lf 11980319310986)) (node (lf 17618139443376) (lf 14527776202812) (lf 17618139443376) (lf 17618139443376)) (node (lf 55909) (lf 8388193296097294) (lf 55909) (lf 55909))) (node (node (lf 11978432910470) (lf 25801295424) (lf 11978432910470) (lf 11978432910470)) (node (lf 32124526247) (lf 7893829671742510) (lf 32124526247) (lf 32124526247)) (node (lf 54368971) (lf 8385306272746504) (lf 54368971) (lf 54368971)) (node (lf 31871310509) (lf 6626916047021092) (lf 31871310509) (lf 31871310509))) (node (node (lf 29173822101) (lf 7048852026711064) (lf 29173822101) (lf 29173822101)) (node (lf 7664854567) (lf 7895481355115584) (lf 7664854567) (lf 7664854567)) (node (lf 30253882057) (lf 16374323223564) (lf 30253882057) (lf 30253882057)) (node (lf 33356411) (lf 7330466860392490) (lf 33356411) (lf 33356411))) (node (node (lf 23532490375) (lf 7470927861274654) (lf 23532490375) (lf 23532490375)) (node (lf 96829) (lf 28368203788) (lf 96829) (lf 96829)) (node (lf 113363) (lf 15968178829324) (lf 113363) (lf 113363)) (node (lf 207147) (lf 8389847126954032) (lf 207147) (lf 207147)))) (node (node (node (lf 52240007) (lf 213375) (lf 17624184446032) (lf 52240007)) (node (lf 8200149541) (lf 14178792283176) (lf 8200149541) (lf 8200149541)) (node (lf 30791801541) (lf 11425696716808) (lf 30791801541) (lf 30791801541)) (node (lf 62771943) (lf 6486038971179028) (lf 62771943) (lf 62771943))) (node (node (lf 12851721) (lf 27700033614) (lf 12851721) (lf 12851721)) (node (lf 8385998717799566) (lf 8950597792862254) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31864494795) (lf 8315624722817032) (lf 31864494795) (lf 31864494795)) (node (lf 34288291535) (lf 8316453114640420) (lf 34288291535) (lf 34288291535))) (node (node (lf 58030741) (lf 8949357889481752) (lf 58030741) (lf 58030741)) (node (lf 33201942195) (lf 7895482428857416) (lf 33201942195) (lf 33201942195)) (node (lf 7755433910044820) (lf 13491046991884) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34560929519) (lf 6909079025907754) (lf 34560929519) (lf 34560929519))) (node (node (lf 14103629349) (lf 8949358694788126) (lf 14103629349) (lf 14103629349)) (node (lf 17062723119) (lf 14523474927652) (lf 17062723119) (lf 17062723119)) (node (lf 24422989) (lf 16248963387404) (lf 24422989) (lf 24422989)) (node (lf 222127) (lf 7331430006815794) (lf 222127) (lf 222127)))) (node (node (node (lf 27022144137) (lf 21917399064) (lf 27022144137) (lf 27022144137)) (node (lf 25413638821) (lf 7471067179277356) (lf 25413638821) (lf 25413638821)) (node (lf 14114132549) (lf 6483700898339848) (lf 14114132549) (lf 14114132549)) (node (lf 16267907625) (lf 17623900280852) (lf 16267907625) (lf 16267907625))) (node (node (lf 22293011) (lf 5921852599843864) (lf 22293011) (lf 22293011)) (node (lf 25950509737) (lf 17478134067246) (lf 25950509737) (lf 25950509737)) (node (lf 28105873095) (lf 6697968228399112) (lf 28105873095) (lf 28105873095)) (node (lf 28627505) (lf 17623904475172) (lf 28627505) (lf 28627505))) (node (node (lf 15897) (lf 14039205845016) (lf 15897) (lf 15897)) (node (lf 8739122729) (lf 17482160599116) (lf 8739122729) (lf 8739122729)) (node (lf 126675) (lf 13491852301324) (lf 126675) (lf 126675)) (node (lf 67485888) (lf 17623906048042) (lf 67485888) (lf 67485888))) (node (node (lf 23800925861) (lf 8950870523287582) (lf 23800925861) (lf 23800925861)) (node (lf 25683648159) (lf 14523744937002) (lf 25683648159) (lf 25683648159)) (node (lf 114335) (lf 6204150870201358) (lf 114335) (lf 114335)) (node (lf 221519) (lf 17617735679032) (lf 221519) (lf 221519)))))) (node (node (node (node (node (lf 69253) (lf 210267) (lf 17620151607352) (lf 69253)) (node (lf 23800925833) (lf 14589766969374) (lf 23800925833) (lf 23800925833)) (node (lf 17480567057582) (lf 16246161070122) (lf 17480567057582) (lf 17480567057582)) (node (lf 9022690991124688) (lf 8385581955961870) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 13766483841668) (lf 13770109259806) (lf 13766483841668) (lf 13766483841668)) (node (lf 8316454742348964) (lf 7049404466883628) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 5912387393181747208) (lf 8313288260590600) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 31333140648) (lf 6626091413294116) (lf 31333140648) (lf 31333140648))) (node (node (lf 55915157) (lf 7047752515075096) (lf 55915157) (lf 55915157)) (node (lf 28211) (lf 13218598649910) (lf 28211) (lf 28211)) (node (lf 32132931215) (lf 17617454659592) (lf 32132931215) (lf 32132931215)) (node (lf 25303559741488) (lf 17615046595622) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 33305) (lf 14176645848088) (lf 33305) (lf 33305)) (node (lf 16255315481) (lf 15420843147342) (lf 16255315481) (lf 16255315481)) (node (lf 102039) (lf 34404324364) (lf 102039) (lf 102039)) (node (lf 203659) (lf 8315767530480688) (lf 203659) (lf 203659)))) (node (node (node (lf 3412485) (lf 199021) (lf 8317830725410876) (lf 3412485)) (node (lf 8175442375036068) (lf 11979769011240) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 34544647865) (lf 15971285258290) (lf 34544647865) (lf 34544647865)) (node (lf 124651) (lf 7331287736023054) (lf 124651) (lf 124651))) (node (node (lf 73231) (lf 26220230710) (lf 73231) (lf 73231)) (node (lf 14910510607) (lf 14179329154092) (lf 14910510607) (lf 14910510607)) (node (lf 29180138121) (lf 8385168833792008) (lf 29180138121) (lf 29180138121)) (node (lf 65918635) (lf 17615046071332) (lf 65918635) (lf 65918635))) (node (node (lf 48049799) (lf 11565305712664) (lf 48049799) (lf 48049799)) (node (lf 26133) (lf 17479207811126) (lf 26133) (lf 26133)) (node (lf 41551) (lf 17623897135112) (lf 41551) (lf 41551)) (node (lf 33354359) (lf 8177090283216934) (lf 33354359) (lf 33354359))) (node (node (lf 15691170269858) (lf 7189178004557854) (lf 15691170269858) (lf 15691170269858)) (node (lf 25818393752) (lf 15349175054344) (lf 25818393752) (lf 25818393752)) (node (lf 56994457) (lf 12943973445644) (lf 56994457) (lf 56994457)) (node (lf 199973) (lf 8316592164207664) (lf 199973) (lf 199973)))) (node (node (node (lf 13491068014725) (lf 199555) (lf 8319480261300286) (lf 13491068014725)) (node (lf 88621) (lf 7261747114709032) (lf 88621) (lf 88621)) (node (lf 100933) (lf 14527776727102) (lf 100933) (lf 100933)) (node (lf 26511909) (lf 6203739358644244) (lf 26511909) (lf 26511909))) (node (node (lf 3938825) (lf 17480969944128) (lf 3938825) (lf 3938825)) (node (lf 23533014671) (lf 7261198164197422) (lf 23533014671) (lf 23533014671)) (node (lf 105037) (lf 7330049980126216) (lf 105037) (lf 105037)) (node (lf 31871047852) (lf 6627328363884580) (lf 31871047852) (lf 31871047852))) (node (node (lf 7612489329617032) (lf 11977621527576) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25684176563) (lf 14594331420736) (lf 25684176563) (lf 25684176563)) (node (lf 30119663816) (lf 12251944200204) (lf 30119663816) (lf 30119663816)) (node (lf 34157225194) (lf 6626916852327466) (lf 34157225194) (lf 34157225194))) (node (node (lf 31052357287) (lf 6767377853209630) (lf 31052357287) (lf 31052357287)) (node (lf 32799277) (lf 67223052) (lf 32799277) (lf 32799277)) (node (lf 114331) (lf 15968447265804) (lf 114331) (lf 114331)) (node (lf 213303) (lf 6627330242932786) (lf 213303) (lf 213303)))) (node (node (node (lf 10760713) (lf 11222520970264) (lf 10760713) (lf 10760713)) (node (lf 14642600461) (lf 8951421621282856) (lf 14642600461) (lf 14642600461)) (node (lf 8036082504795268) (lf 13074970449928) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770887) (lf 6626913899537428) (lf 62770887) (lf 62770887))) (node (node (lf 25097) (lf 28505339988) (lf 25097) (lf 25097)) (node (lf 12869165) (lf 7895478939196462) (lf 12869165) (lf 12869165)) (node (lf 31867640517) (lf 7330599735944200) (lf 31867640517) (lf 31867640517)) (node (lf 17486886587566) (lf 8316590553594916) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 29577262228) (lf 7894513913724952) (lf 29577262228) (lf 29577262228)) (node (lf 6697699689188502) (lf 26876112968) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 61017) (lf 34402748428) (lf 61017) (lf 61017)) (node (lf 9024756340350174) (lf 17617463572522) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 14103629321) (lf 7894514719031326) (lf 14103629321) (lf 14103629321)) (node (lf 33324591) (lf 14525353983012) (lf 33324591) (lf 33324591)) (node (lf 115421) (lf 6202639041701902) (lf 115421) (lf 115421)) (node (lf 213321) (lf 17623371272242) (lf 213321) (lf 213321))))) (node (node (node (node (lf 99973) (lf 211297) (lf 17623909718072) (lf 99973)) (node (lf 31317118601) (lf 15414401744926) (lf 31317118601) (lf 31317118601)) (node (lf 98881) (lf 15349185540144) (lf 98881) (lf 98881)) (node (lf 54885) (lf 6626775655276558) (lf 54885) (lf 54885))) (node (node (lf 11279883) (lf 21918971934) (lf 11279883) (lf 11279883)) (node (lf 16243075668644) (lf 12530062748716) (lf 16243075668644) (lf 16243075668644)) (node (lf 31325523653) (lf 7328538151626760) (lf 31325523653) (lf 31325523653)) (node (lf 31332602024) (lf 8314941286140964) (lf 31332602024) (lf 31332602024))) (node (node (lf 77335) (lf 7892177451498520) (lf 77335) (lf 77335)) (node (lf 32528492194) (lf 13768354467894) (lf 32528492194) (lf 32528492194)) (node (lf 7825252091006094) (lf 8316586795498504) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 58931) (lf 17615851905062) (lf 58931) (lf 58931))) (node (node (lf 18979) (lf 14588962711576) (lf 18979) (lf 18979)) (node (lf 14963225) (lf 15421648453716) (lf 14963225) (lf 14963225)) (node (lf 25473621) (lf 13080339177484) (lf 25473621) (lf 25473621)) (node (lf 208137) (lf 7331017421516848) (lf 208137) (lf 208137)))) (node (node (node (lf 5511685) (lf 211313) (lf 8389848737566780) (lf 5511685)) (node (lf 8175442375035016) (lf 7893828866436136) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 34544646833) (lf 34418287666) (lf 34544646833) (lf 34544646833)) (node (lf 124579) (lf 7331425174977550) (lf 124579) (lf 124579))) (node (node (lf 23529856651) (lf 14182024780864) (lf 23529856651) (lf 23529856651)) (node (lf 5444222897855679502) (lf 15416279744556) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7614145052117128) (lf 6274243931687944) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32823915) (lf 6697147352768548) (lf 32823915) (lf 32823915))) (node (node (lf 14955017) (lf 7048714587756568) (lf 14955017) (lf 14955017)) (node (lf 29221) (lf 13769697693760) (lf 29221) (lf 29221)) (node (lf 41549) (lf 12113699413004) (lf 41549) (lf 41549)) (node (lf 64874167) (lf 8319477040074790) (lf 64874167) (lf 64874167))) (node (node (lf 7394316839) (lf 11566109970462) (lf 7394316839) (lf 7394316839)) (node (lf 16546355) (lf 34415120392) (lf 16546355) (lf 16546355)) (node (lf 15422343712920) (lf 15967641956364) (lf 15422343712920) (lf 15422343712920)) (node (lf 197927) (lf 8317004481071152) (lf 197927) (lf 197927)))) (node (node (node (lf 10231303) (lf 213919) (lf 17620154753092) (lf 10231303)) (node (lf 14642600491) (lf 13766476468264) (lf 14642600491) (lf 14642600491)) (node (lf 5840189336935760900) (lf 16248990390376) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245573) (lf 8314801699702804) (lf 62245573) (lf 62245573))) (node (node (lf 7689) (lf 15420585984076) (lf 7689) (lf 7689)) (node (lf 32123999887) (lf 13217525956654) (lf 32123999887) (lf 32123999887)) (node (lf 14651005453) (lf 6274931126460424) (lf 14651005453) (lf 14651005453)) (node (lf 33349199) (lf 8316178236731428) (lf 33349199) (lf 33349199))) (node (node (lf 15899) (lf 7049401782529048) (lf 15899) (lf 15899)) (node (lf 25684176551) (lf 25802371136) (lf 25684176551) (lf 25684176551)) (node (lf 124627) (lf 11429454825484) (lf 124627) (lf 124627)) (node (lf 13449173917031518) (lf 17616121390122) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 8104385361822854) (lf 11978427882526) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 50690733) (lf 34415123470) (lf 50690733) (lf 50690733)) (node (lf 128715) (lf 14319978842124) (lf 128715) (lf 128715)) (node (lf 220475) (lf 17616928796722) (lf 220475) (lf 220475)))) (node (node (node (lf 4758337233296296964) (lf 13426107645976) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14645746189) (lf 22581145640) (lf 14645746189) (lf 14645746189)) (node (lf 54366919) (lf 16236078438408) (lf 54366919) (lf 54366919)) (node (lf 8671741968485542) (lf 8316176089247764) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 75283) (lf 30107564128) (lf 75283) (lf 75283)) (node (lf 12868137) (lf 14591914453038) (lf 12868137) (lf 12868137)) (node (lf 16247378252996) (lf 6697693350490120) (lf 16247378252996) (lf 16247378252996)) (node (lf 29153897) (lf 8317827504185380) (lf 29153897) (lf 29153897))) (node (node (lf 5155429569463331854) (lf 7261744967225368) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8668436978551958) (lf 14595940984908) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6165082517612825622) (lf 16240104983564) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 8989227831901374) (lf 7331841249937450) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 7661177353) (lf 7472852006637598) (lf 7661177353) (lf 7661177353)) (node (lf 17062190623) (lf 16383598451748) (lf 17062190623) (lf 17062190623)) (node (lf 49759) (lf 8174063404992526) (lf 49759) (lf 49759)) (node (lf 212301) (lf 7331293373167672) (lf 212301) (lf 212301))))) (node (node (node (node (lf 99975) (lf 218465) (lf 8175856285416508) (lf 99975)) (node (lf 24874666633) (lf 17475986585630) (lf 24874666633) (lf 24874666633)) (node (lf 17070649) (lf 15352406777904) (lf 17070649) (lf 17070649)) (node (lf 120549) (lf 8174888038719502) (lf 120549) (lf 120549))) (node (node (lf 44906123) (lf 13426111840296) (lf 44906123) (lf 44906123)) (node (lf 8468586023) (lf 13767012290604) (lf 8468586023) (lf 8468586023)) (node (lf 31325523593) (lf 6274106492733448) (lf 31325523593) (lf 31325523593)) (node (lf 29152811) (lf 6274522567693348) (lf 29152811) (lf 29152811))) (node (node (lf 40185491) (lf 6133646028722200) (lf 40185491) (lf 40185491)) (node (lf 16020019) (lf 7895892329801782) (lf 16020019) (lf 16020019)) (node (lf 107089) (lf 17618528405512) (lf 107089) (lf 107089)) (node (lf 31778389) (lf 7331016079339558) (lf 31778389) (lf 31778389))) (node (node (lf 84643) (lf 8952244107526168) (lf 84643) (lf 84643)) (node (lf 16257413673) (lf 17483234342996) (lf 16257413673) (lf 16257413673)) (node (lf 25473609) (lf 16241447165964) (lf 25473609) (lf 25473609)) (node (lf 208141) (lf 17616928272432) (lf 208141) (lf 208141)))) (node (node (node (lf 18098693) (lf 218023) (lf 17624179203132) (lf 18098693)) (node (lf 23533541003) (lf 7050091124785192) (lf 23533541003) (lf 23533541003)) (node (lf 17618139969720) (lf 16247775352888) (lf 17618139969720) (lf 17618139969720)) (node (lf 53861) (lf 17618529978382) (lf 53861) (lf 53861))) (node (node (lf 27824823943) (lf 15419385626688) (lf 27824823943) (lf 27824823943)) (node (lf 32124526251) (lf 17477865633836) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701662856) (lf 7329775102217224) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28613165) (lf 8385997225615396) (lf 28613165) (lf 28613165))) (node (node (lf 24870465161) (lf 8948670694709272) (lf 24870465161) (lf 24870465161)) (node (lf 18965) (lf 14044575602752) (lf 18965) (lf 18965)) (node (lf 28105874121) (lf 14312731057164) (lf 28105874121) (lf 28105874121)) (node (lf 17487962426550) (lf 6486041923969066) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 5299825683971458054) (lf 7048715393062942) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16016923) (lf 28364526604) (lf 16016923) (lf 16016923)) (node (lf 63051) (lf 13081949796364) (lf 63051) (lf 63051)) (node (lf 197931) (lf 8388197859500080) (lf 197931) (lf 197931)))) (node (node (node (lf 52236935) (lf 221565) (lf 17623379136592) (lf 52236935)) (node (lf 8199099917) (lf 14041353328680) (lf 8199099917) (lf 8199099917)) (node (lf 30791799493) (lf 34421712492) (lf 30791799493) (lf 30791799493)) (node (lf 29151847) (lf 6485626654315540) (lf 29151847) (lf 29151847))) (node (node (lf 41487) (lf 14596229081166) (lf 41487) (lf 41487)) (node (lf 32128196239) (lf 7472854154121262) (lf 32128196239) (lf 32128196239)) (node (lf 5984586550283113484) (lf 6908249828777992) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6597710727469374510) (lf 6909078220601380) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 41760403) (lf 7893826718952472) (lf 41760403) (lf 41760403)) (node (lf 33200369319) (lf 7895344989902920) (lf 33200369319) (lf 33200369319)) (node (lf 6128138514200037396) (lf 12666410125324) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34560931575) (lf 8316179042037802) (lf 34560931575) (lf 34560931575))) (node (node (lf 6587436581) (lf 7893827524258846) (lf 6587436581) (lf 6587436581)) (node (lf 17071663) (lf 14526155098132) (lf 17071663) (lf 17071663)) (node (lf 25475669) (lf 16245742149644) (lf 25475669) (lf 25475669)) (node (lf 215361) (lf 8316454993688626) (lf 215361) (lf 215361)))) (node (node (node (lf 22722974341) (lf 15419375140888) (lf 22722974341) (lf 22722974341)) (node (lf 25412589221) (lf 7048854711065644) (lf 25412589221) (lf 25412589221)) (node (lf 54365831) (lf 5850382196022280) (lf 54365831) (lf 54365831)) (node (lf 31773257) (lf 17617726241812) (lf 31773257) (lf 31773257))) (node (node (lf 47003283) (lf 51181688) (lf 47003283) (lf 47003283)) (node (lf 23802501801) (lf 15416549228590) (lf 23802501801) (lf 23802501801)) (node (lf 6020121941324106766) (lf 8316174478635016) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29151793) (lf 8389845516341284) (lf 29151793) (lf 29151793))) (node (node (lf 15281266963598) (lf 13764328984600) (lf 15281266963598) (lf 15281266963598)) (node (lf 14970409) (lf 15420575760460) (lf 14970409) (lf 14970409)) (node (lf 126681) (lf 12667215434764) (lf 126681) (lf 126681)) (node (lf 34560655552) (lf 17620147937322) (lf 34560655552) (lf 34560655552))) (node (node (lf 14107828777) (lf 7895339352758302) (lf 14107828777) (lf 14107828777)) (node (lf 25954180767) (lf 14523475451942) (lf 25954180767) (lf 25954180767)) (node (lf 115423) (lf 6626088460504078) (lf 115423) (lf 115423)) (node (lf 215375) (lf 17617467242552) (lf 215375) (lf 215375))))) (node (node (node (node (lf 83603) (lf 199017) (lf 8176268602279996) (lf 83603)) (node (lf 31321318057) (lf 6767379195386920) (lf 31321318057) (lf 31321318057)) (node (lf 25954187961) (lf 34415140912) (lf 25954187961) (lf 25954187961)) (node (lf 120551) (lf 6697694155796494) (lf 120551) (lf 120551))) (node (node (lf 20191755) (lf 14594749278262) (lf 20191755) (lf 20191755)) (node (lf 8468059687) (lf 7895341231806508) (lf 8468059687) (lf 8468059687)) (node (lf 31329718981) (lf 6907425195051016) (lf 31329718981) (lf 31329718981)) (node (lf 62248619) (lf 7330053738222628) (lf 62248619) (lf 62248619))) (node (node (lf 41758355) (lf 7259545943953432) (lf 41758355) (lf 41758355)) (node (lf 16016933) (lf 15417621921846) (lf 16016933) (lf 16016933)) (node (lf 21274185) (lf 17620139024392) (lf 21274185) (lf 21274185)) (node (lf 64121) (lf 8175715893671974) (lf 64121) (lf 64121))) (node (node (lf 84517) (lf 6133646834028574) (lf 84517) (lf 84517)) (node (lf 25952611993) (lf 34124396664) (lf 25952611993) (lf 25952611993)) (node (lf 23368217) (lf 12943168136204) (lf 23368217) (lf 23368217)) (node (lf 217375) (lf 8175717235849264) (lf 217375) (lf 217375)))) (node (node (node (lf 51712645) (lf 214393) (lf 8177093504442430) (lf 51712645)) (node (lf 16103756617378) (lf 13216719601704) (lf 16103756617378) (lf 16103756617378)) (node (lf 35395) (lf 16246165788732) (lf 35395) (lf 35395)) (node (lf 28625477) (lf 17620140597262) (lf 28625477) (lf 28625477))) (node (node (lf 14177456166022) (lf 26222850112) (lf 14177456166022) (lf 14177456166022)) (node (lf 25682075279) (lf 12530330135598) (lf 25682075279) (lf 25682075279)) (node (lf 61709003) (lf 17614501858312) (lf 61709003) (lf 61709003)) (node (lf 31869737645) (lf 6697284791723044) (lf 31869737645) (lf 31869737645))) (node (node (lf 29173822089) (lf 7189589516114968) (lf 29173822089) (lf 29173822089)) (node (lf 8470687271) (lf 14182013508672) (lf 8470687271) (lf 8470687271)) (node (lf 15421268400328) (lf 34396969996) (lf 15421268400328) (lf 15421268400328)) (node (lf 64123) (lf 8174891796815914) (lf 64123) (lf 64123))) (node (node (lf 31050257063) (lf 11840987879454) (lf 31050257063) (lf 31050257063)) (node (lf 33341) (lf 29978816524) (lf 33341) (lf 33341)) (node (lf 113355) (lf 16243057784844) (lf 113355) (lf 113355)) (node (lf 208171) (lf 17623370747952) (lf 208171) (lf 208171)))) (node (node (node (lf 43855495) (lf 215423) (lf 8390129521055848) (lf 43855495)) (node (lf 6588484109) (lf 14178793331752) (lf 6588484109) (lf 6588484109)) (node (lf 28642216581) (lf 11700575672328) (lf 28642216581) (lf 28642216581)) (node (lf 64869095) (lf 8174888844025876) (lf 64869095) (lf 64869095))) (node (node (lf 21240329) (lf 15421668114516) (lf 21240329) (lf 21240329)) (node (lf 8386960926004366) (lf 7473129032030254) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31863445189) (lf 8385993467518984) (lf 31863445189) (lf 31863445189)) (node (lf 34288291503) (lf 8386821859342372) (lf 34288291503) (lf 34288291503))) (node (node (lf 49362068) (lf 7050088977301528) (lf 49362068) (lf 49362068)) (node (lf 24608853655) (lf 7895894745720904) (lf 24608853655) (lf 24608853655)) (node (lf 15147331855508) (lf 14315683858444) (lf 15147331855508) (lf 15147331855508)) (node (lf 34560929471) (lf 7331291494119466) (lf 34560929471) (lf 34560929471))) (node (node (lf 6587436553) (lf 7050089782607902) (lf 6587436553) (lf 6587436553)) (node (lf 16543279) (lf 15348108648484) (lf 16543279) (lf 16543279)) (node (lf 32815701) (lf 34420609036) (lf 32815701) (lf 32815701)) (node (lf 198981) (lf 8175854943239218) (lf 198981) (lf 198981)))) (node (node (node (lf 11565309168772) (lf 26212366360) (lf 11565309168772) (lf 11565309168772)) (node (lf 31856089765) (lf 7893279647489068) (lf 31856089765) (lf 31856089765)) (node (lf 10890807817) (lf 6624438387743752) (lf 10890807817) (lf 10890807817)) (node (lf 6489412817325690920) (lf 17624168717332) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 22295061) (lf 6062590089247768) (lf 22295061) (lf 22295061)) (node (lf 23802239144) (lf 17478134069294) (lf 23802239144) (lf 23802239144)) (node (lf 32132931275) (lf 6909074462504968) (lf 32132931275) (lf 32132931275)) (node (lf 28615217) (lf 17624172911652) (lf 28615217) (lf 28615217))) (node (node (lf 17055257) (lf 14039206893592) (lf 17055257) (lf 17055257)) (node (lf 8739122713) (lf 17482160601164) (lf 8739122713) (lf 8739122713)) (node (lf 108183) (lf 14316489167884) (lf 108183) (lf 108183)) (node (lf 199555) (lf 6486180168229936) (lf 199555) (lf 199555))) (node (node (lf 24874667685) (lf 7895476791712798) (lf 24874667685) (lf 24874667685)) (node (lf 34275684015) (lf 14524550246442) (lf 34275684015) (lf 34275684015)) (node (lf 115297) (lf 6485625849009166) (lf 115297) (lf 115297)) (node (lf 212309) (lf 8176268065409080) (lf 212309) (lf 212309)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f83a53c0cf020024eff3288d85349cd4e2ea4c670cba0cd235c9ce26f8ba90d5c32e3268355184cca214ac32e0d5435b02e8b150d3c882235434b0308b150cac0b60e741ef0498dd9024c32e0d3404b024832e1848356020991e635804a005835a123a1be689832a07b864e19a99ce680861a13b850614a998e68d834a04689a23bf8469184cca2349435b024832e0d38ca285a40930cb80920d699e618e99ce198a1d90d6c43268c80920cb835a6738f066808c6619a998e3dc991d0d6c43268c8c6e0ff996e32c80920ea832a07b832e184860e193991e020835a3288ca668d9a2621f8f72663852634a83663098f6242490393dce0d2020832e121a1d644c4f07024a16e024873a1e8409307b99b20cba1e2663a1e66738092679843268c8c6685c9a01319c762685868e18681e619a991d024c09268d8506319409387999ce878998e123832a07b832e34aa1c268098d6046866264781e6186852a11a8f723c18f6202461e7878998e123832a183876a68085066359a360468d2a879863a67961e766383aa07b83fe10c996e1499a3232c836686e8469878c4f213b9a36680a1c307ba1c266c61df4238f5d0cac3220c9996e663a1de0ff99e60ca84ee319c656680432b0ca99ce0c98c6666361db6478082079a1da0d661df0c9998e0cba1de32884f20d361df877a169349da3607b8d2666c61bf0cb808a329835585ada3607b99b20cb834e349cc9a86f434b68d81ee66c832e3488d2634a9a3a663a1de0d28012120859e85a61df0cb84ee680864219a99ce64780820798356876cc321894f6732e8d0d3c3cf0e3d951330cb835a3299a263289a3607b99b263589d62689131875c48e07b99b20cb80120d698d632884ce68d6173141a171874c88602e8a1633388f1873cd82872cd3634e8ba914ad98e66c852614a86b26854093079832e1898e26316861a02083aa07b99b2024840686f409319c97525d5996e0d880920278046641812a048a1c70ae8ba9870c656679843286fcdfa68c618309386dd319c32e3198c2e30c862600c8485319c32e0d680120058626313848507bc1ee31999e6860866264761bb3d890923dc4caf0fe832e158a1ba0d48c2a30b8cad86ec00e004839e30f848186dc56211f61b30cb80120d661af0cb835986ae19a3c8616f0cba16d869c8820228ca62334ef73b08ef5868c8820228ca6234619f0cb8c9a0d3619b4238f6d860c1ee0cba18132bc39e0088481278caf21b749d72788b7e27541ef0cb84fe13e84e268d9a02635998e32b81ee6898ca60d5842219599e5865e12a0b3619335d814a4158f2b4068f2985fcb4a85ecbd62af4eff3bf8f6d414cf263f1d0763f141ef635806613f9a362688c7e21f84fa68084e26638cae34a848e0cb81ee0d58c323a48d764148f0e3f1889e1da8aaa673a17e64741ef635806613f9a3626884fa138998e046848e0cb83fa10a996e68c8cb207b8eff3bfa17907bda3631f887e34a83266809036309876a38699ce18981e607b82bd32bc11a123804a0228082689991e21f8c7e268814a3c98f0e3f18aaa2274c67108832e8629a26864834e020991e635804a005801221f832e30b8c323198c9a3289a3268d89a22aa889e3ef8fc63bf8f0e3d790363c98cae6638e1f04684b60524caf120852215b856a1589a3a641996e3498cae02783223098372387867218899cd864c422863c32e0d2618b0cb808a32983513d4d0763d4618735481321216183020834a0d6842230c99e618e99ce85fc1e6189617721587a144cd13285d8359364cd3e364617b3c8814985dcca285ccdfa68d616f186861e0058c320d6616b63581966414d972f18b463044d8f3638c2e36561671408d85858c32602785420da4f3742d8f35062cc963424187061802206256ab2998a5e29396a91cbc72e1c0873248c615f0cea15b0a98625855c09a32c8369422c33a84a804607982c13f5c2aa04c8ba93c5c12634f8489347cd1e4d28cf24f94f13421908a3c48f163f58f322448ada098452765b99b2149998d347ccf633b935d346cd1e30a8d19854cbee2a58b462c5614f0f083ae651614b2fb8a7225e8a1d851c2a20b961432fca10584fc3220c78326740613b3528dd184de0f20bd896f0ac8045258c96e2ba896184bc32e3298359351c522054a12d350cd463508ba984ccb5a0a3612f480815a485612b0a982aa01161272d68291848d09e3ff611f0ac8135846d09e40861172628a29844c32e0cc8455843cbf62c58eae2ea4ff73c58ff5842cbf2237897a29b8a1d841c8de28961032fb8a7a2f28c0d83fc7464d760fb3898625376cd4a1224dd73768c3e375429739988150a0c2962bc828183dc12e12160f308f82ae0bd60ef1ba87aa83ac60e1a160e703e8965838cdea378a059837e0de0c6830650660df4f4830a5a460db0a882e9835e0d61c586f258360d74b486ea4ac60d33158c2e833c0820d65abb079862164fc31e0d158d364f806201598d164fdaba013993d) (ReplayFast.packedGroup 6 0x313847a8d4c0321894ab72d28bd22ad634f0a8a23f08c82e93aacbe63aa62372fda23d88ccbfa88d61472a5a231153c326153591f0cd991d0cac3320ca61172fea1453c5c3363c560fb2fca11583dc33a83e4ddb0cd8dd9231c88223148d322088d138aca9e38a59cf0cda0f507ccaa207c43530cb83510e8c3320e843a70cc83a511ec33611e4c1b2fb8c19304cbee3044c0f2fb8c0d0e7c3320e7439b0cc83990e5c3320e54ac72a58ac52aeca962ae4ac32a58ac1232c88223248cf22088cd287cbf228748f322188f1122c336122447f0cd847d121c33612144830cd8481288cbf22884a1b2fc8a19289cbf22894a2b2fc8a293b7cbf63b74ecf2fd8ecd3b5cbf63b55943012994107bc1ee67346270ce8625188c33a188461f0ce861d6aec33a6ae42f32fe82f10b9cbfa0b942eb2fe82e93b4cbf63b44edb2fd8ed98c3cb528c36277396a27587dc33287d61870cda18532bc4e232b61032d4a10183ccbfa83c634b011909a08b82858d1cbce305cbee2d48c158d0c10a34699b58cfc0a203fa33b004817d8cdc2a209287fa0bdcbfa0bd60db2fea0d98ccc8e22c5632f00982198cac97a27642ef2fe82ed8c8cbf68c86257200a2558c9cc4234363230928802836623f398a23d8c7cb120a2631b2fc88de2c56317198866e7634f3b3e68f398c3cbee8c34fe740c8fe58c4cc9a344630f2f28a7a304630b2c389698c1cbee3ba8c153f4d0823f4630339d907a42cd0b62f990b23a862973a0a2958bfcaa22c562fb1c2a2f73948e75889cbfa200a225841cbfa05da1052abca922ab62f32fb8c158bbc8da24462eb0fd99518b6c2820a1823a1d2508739d8d9e8b690858b9cbee2d58c1565ec0ba060594f691994e0ee99793fad0b63fa62e32f98e4e3688e123aa8ad3893905d1a2cad22b386892adca962ad622f2a5a22d8b7ccfa2ce80d62368a4224462db384906b41b90693e1cfba3e14f83430906e3e04fab3ff8fa98b5ccee24446d325e8ba91b3c6ce2c486d18b4c20e08e8b4e0a262cf2838185895cb862dda2558b2e12a0b0617f2a5a17d8b1c6863e3c7763e38f9b4278f993e2d0b63e262c32f382a22fe82322d5a0da305943721182c950cd43638f9431892cbd68924db736da2b98afe24e41e62bb3968e6231862b72fda27e1fd8b123b4617b2a5a1798accdee39d4fb73ee8fb58abd0c23fcd06e3fc60eb39486f683a62ab2ce8cee39d62a70a8a2598a8ccc6344629f84a82c98a6c15e01162972f98e561f18ea18a4cbfa1f9a25a88d82ae01161e32a5a1e13d1cfba3d1628f1999d898a2c6863e4d0823e4628742c85ea42d8fa620e62832fd87f63b48ba60ba627f2fd87f6836627b3a28e8631862772a78e8638a4abf2a58abd2adc8a22ad62733248d8589bca962ad502f40c902d043c8e62c5410b042800e043626b32ea2673248d11898cdb636f8c61897c6f21a1625b2fe87e6895c24a0ba62530a882c9893d0b642c624b08382c5891cbe639587da3a8509b08282020114fff42790993f3c9163ff909e3f350034209001890c2320a2623f32e8ecd846e11a4264f4340c8f4188ec23a39986d5365cbee36562370ac82e90d1c0720d162332d28bd62ae622f2f488a22ae4cdb3368cd62c5622b3528dcd889ce663b45a270cc8cda68961770cc874a1ab8b16336a175856cc4e315a1593ccd0323cc6223331a21f3248d0d886c48e361621707b99ce012864a650621307b99ce012863e650620f04b8ba9149c33a14961b734fa1b5882cc4e36162073248cc61048d0d880c85e1e841ef07b99e6012865e65061ff0ce86b2331841215c839987ecd32146454f34b854e047846987dc57633184120ca61f302c8b1587bc1e6186c33a18661eb32e8dcd879c11e1508469878cbc62af6177030839d85cc21a85acbd60b2591f049991d65bc87e268889d647c56a1204f5f3248d810d9e1de3d243630ee996d07be1760ce804a650831e85c86721a38692685996e85a836268c8c7632c83ba0d18f4a4238f5e0db8366027852214f855264181ee66343630d8833a012994219b991e079862630c8c4210f8d0d876ccb233f61770d8848e876a17668061db012994213498d5875ccbe31861c3212857e1815a3b239804568dc11a052575721f8aaa226436366c804a65083620eb996e0ea86920ce83da68c8cc60e880be03080265d497561888c323888b161d48b5a345462b0ce86293dbc33a30f8c4e0e9862b00986290d8c3621a4a171149c02200c83a631086290d8d9b20ce996e0d8852214c852614d990607bc1ee68e436366c804a650831e0d8908e3d2a1c268d8f6e0d1616b01299423dbc062635436365b99b285c8f6e3d7833a01299420c7867285a83623088cb6001809e68e9906870846a6638d4a167812612261c3012994212f98d585cc33a186804a65081e619b991d85ac04a650831e19c869265b83ae0d960cf2d28b1568dc04a3229941689c0c20e8513334c8d853dccf763c3a1613c1c58e02d8482)) (q (ReplayFast.packedGroup 6 0x8ad8b823a2a2528bc8486215a5763b696aa3909636578860e7a456ab2e78b8205d8dbe16aa27a1148d063248a8a27796aa7f2dfca1929de595fe27e08f821a0208b120a887f60bba53a21688628948b823b7a576952a57b167847995dce42556657338f9b3d95bcf523c95b3f1cea4a26cfa56b3919631959c2fa4ec5b3f1839b3d35ccd723a55b3f92887466cfa563391a51d6cfe28a1d187f60a8a27e0bb8b1208f821a0209b3e957c5fa1e7850a14782ca3c58b821678edd6cfe4a26cfa55b39195556cfe4a21e287468a2a27e08f821a020808601d801e00687f694e873a87b9b3e11e9e92955ce465775b3f17da5566cf9f0212f9d79955c2a21fd82ee05d85f689f8b122bc885a0aea2f28ad8eda2e78dbe16aa27a1148c9234189de5aa8a8a7f264a31d1933292883125cc5e931ef84627a464a31d1a28a2f38ee28bc8aee2bca282935628b1d1873a8a2873a1d186e638f8e42928654b952a55a9559e721349ae5956c49212f84ba6bc655712884a66c6654b9529d5a6a984ae74a654b9529aa21319d35954c49213084ba7b1654f12884aa7d0654b12684966ac632f003a32d951c7c61f387d24e26543368a09994fccee8b854234cb82fa508653b0048032086652f2cca52d94dc0860d365333e490be8a5652f2c98b424c5492725289262c5652b3308cbe2c5652737285b9948d31a2cd971d947e4ce4c6651b4ec82fa4ac65170c092b1944c4a212e9e858a3e5128a39fb5944c6421929dc1943cbae29a90b1942ce5642cd0b22f765074ab82fa4eb65032fe8bf620664ff089a0e993ed63650487da5cb64f7079821993cd73e1f694252abc8922ab64db936931d93bce3e5c864eb93a92220c2932593ac312939c2fa50664e33889ab9937c2fa50a64db0be9411935d332934c2fa50964cf0be940d929cbda0b2628b1b9a28a9318e4692964cb216a2f1931ce464c6628b8a29331930cbae2f764bf1f1a0e992ed31a92dce464cc64b33908e3e58d64af3908e3e4c764ab8bc883e2bc82e98a2d64a8a2973d929d6325caa28b8a587c6089860e395a289928d31e58d972e5c98226394a2961f1860e8a2e28a42f649f2e98b820b0649b216883e73b614703e874208ea12522cc8b2085a14542cd0b240763970048101402cb228e549932649009925cda23aa64931768da2384648f04980453c1c1263c14eff34f8efd922c7f23718ed9921cb120bd64830e280458eec7ce8ee647f1839efd91ec37611364773408d0631864730de844991bcd32318646b1fc8ed1865c012865646715e8dd1918c00e0e84f5b3f28f59917df622aa9cc5916cb5691364570ac81620b9645323c8b15913cbce8bc4fe73f990c590fd0163f48ade39d891208786e690f644b1979acd42bdb5a1979abd3e7cf9e42b644726089dd910c236041643f032829190ec8de286643708e829190cc0e208d828590bc59e84e642b25d9009909cba2276642302188d1907c8d232789d9906c2f6905c15e05a8045904cbda8e461972f6a195903c9f60688e11902ce568e0640725e8a29900cca60d363ff08ca1158fecb7a0b163f72c482918fccff240a63ef08c82918fac2368d263e72378a858f8c0aa11363df223a26d8f6cb0a28a552720082e93f3c8922ee8fce2ab55235498e3e54863ab8ea90c18f5c9ea8ab8e9d8f4c16e84563cf2f382c98f2cb120ba63c72f38b5230463c32e789dd8efce662008edd8ecce7a393a3b1043c0b204363bb3688ea58edce7a8eccd9e3a763af2db8e9d41fcb4641f63ab3fc89f18e9ce4e3a763a301d8101427d09e2ea62f71c3a2f58e7c8de287639b26089d141dc24e41d63972248aae2698fe240163930a882c18e3cff641c62cb2f3a2c98b5c8da8b5638b08f80458e1ce4e8e0ce7a2fa637f3598e0d8decaf2845637725e8a198dccbce304636f31d993d8dac2a28d9cbd60b0636308f81f18d7cd4237463173598e7e3a562933a08be9880ce663b461e732588cd86dc3761b761830e0a18184bc08a84b616725d89e9855c086233614f36887d63aa61370dd86cd65bc9ba2ea50b736789e9427c982011509301d807e2ae508f093908302b8b1541fcbc63035077090804541bc24a8a44f132cf8f11416cbfa84d504b19aa3150d1cc8e0d1503b0cca1b53c1c3363c150370c8a1e540ccc7e65b501b140a2013eecd368594ea30efa14d300c3ce855436b0c883690dcc3220dc446b0c98469225c87e225489b21f8899227c87e22749ef2f889ed2f7cbde3004beb2f98ea10b7cbea0b74ea72f98ea53a7cbe63a749f72f889f527acbe227a49f32f889f13e7cfba3e74b7340c8b71002d076002500f424900d3c0d0923c04fc34248fc13d3d0923d34fe341b8fe12b7d0822b75017420907d3c2d09e3c24fdf4278fdd402d0b64024fa33e89059404cfa24124fcb3e88fc93c6d01a3c64c274239036309500f40e8c252dcd0162dc500b4038b713c2d0122dc4adf4028add002cf0a002635b32c836f0c8836d8d5c47e) (ReplayFast.packedGroup 6 0x43b50e33118c52372803a0b5802e05f8c36342910243890e6746cd9e0559c8565ce46a3b350e343d8cee438595b6919e620ed9ded3a8d95a7618ea274683d665c676322088862d68965999e4a28496663999a6619d7c33e99184d6997667799d850d988cbf62a6888618fce6618f5feb2d3a6217ecc2a22ea5f9b6c59b621279aed761d95a66d9d660ed9e1918fc23a2c5462f761862e768863e7fa462f18c862e76f5d877619f9a1949fb19d6e1ae17e852934de68a3608d363b367572c78bdd8dfca5e8df67532f18ab99d3c5e235a8e0d95ec12695e674b55b8d9e554535336793519d1ccc60fe8c9a0d4800e0e767435a593d60c092d59cfc15a5014c030c88c019cec0aa03f67372c18ae60a167330cd84863148045607d81e133986d9cbcc9a10d807a0d4672b30f8d899c9cbf62fb8ef19c8c5b23348dc99c7c7e2219648311ba4819c6d3ca22493bd9c5c7c24f6671302a83a19c3cd2a11a670b9be87ce2fd8bfa1f293d99c1d6960c293d59c0c0b60e566fb1eba6f99bfc15656366fb2fd8bfa1ec87b64e866f701d81059bcc0aa0e754433688d9e51066ef2fd8bfa20454871f494859bac7b64d966e72fd8bfa4e387d256866cf026a6cd9b8ccd20e766df34b84699b6c09e155a6cd9b5c0aa01166d351587d24cf66cf32d83699b2cd7a31866c70498dd99b0c0a205f66bf9af935a0c491f99afc30a0be92459aeccd20ca66b71979dc99acc3da0f999a19abd9b66918de669066ab015993d9a9c0c202d8a1d9a8cd3e13a991d9a7c06264f669b24ea1a59a5cdaa3a966932d5828997acb123b38ed233485a61b183a591acc5297aa46a372668f1968636754668b34c8d81847c16284766872518c9601f88d19a0cb2e8fccbb62f763bb3a0a3b92b3c24a1f982f127aca46367a6823a78ace2b58bde8fc89e99a0d0c24318ff240b89ea2b28bdd8d9c20e8d9667f2cb8a6242c667b6c69d5a1369f4199dc51e11f667301f8c9625188cd99bcd3e32884f2362666b1c886f61c99231988c20e2ae5e3378c9d9a74683c66515e3378c83b20f7997178cd9ea0ed9e31789c8f6342595b65683da0f083f2648595b78983e60ee9959789e62264a59d375c84d26cd595f67483e60ee995d674de260ed99d1999e66676c84a66dd666712b84a26af66637af9afe1349d3d991e6629919af212a9ab1991c4b699166636df9dba1299ec5997e65e12b84d2751665f6c184a26b1665b996a65e7b584ae6e4665f12c84de6bd665b80c9eb612d9b6d995c02a00ba2b9994ca72303664f6e184a67b3664b76c9b7612f9f39991c4da74d664342a875198fc49a6ce663b7bf9f1a1dc9e6d98ddd726b384ce77e663315ba62998bd9ce2ea662b352847d989c0ee0388045988c3ce741661f109a18d986c60e4ec6617183963d74bdd2e98584aa1299b45985dd8212d9aa974bde9a74b84da6ba66131bd872649c5ccb732865e1989c91732dcca19b9d75983e60e6aa84926c4660f129849a754660b6ba9e6a12f9d2d981cca202466032f18b468bc4cbf32f8e6d97fced63b68e6289e6293393a29197ecbb22f765f705b816201165f30cc832e11465ef0208ac597acc463148dd1979cc2e37465e30e98e623348edd977cbd689b49a72f089a5976cb6e27a49a73598b462f18d9628b89768ec90ba3f7a3de2694fe725d8d9e26b8fe63a765d71878e263888ed18a6e5ae8daa0da0a882ee08582468a6622f2d2a22d974cc3e34242d32f582160b465cf2f5a25185ae12a85a496f96b82f20bb824625b65cb8ae8ed90afc2be2e182d1971e27a36dced236d8ed5970df7206e9bb596fcc3218765bb2f682c5928caf22c3896542ae4a239090a90d9cc7664f83660da65b738f972d96cc22a92f50ab9288e3e42a87460c4931d928e4a21d1931a0c490a93cecf3a1dd65af0ab823e0ba64a3391a4a196ac5e249965a71d183124cc64ef190868542ad0aa93ba5a35c78e465cc64ef42a9723390a4ed58bce4258b940a3e397213d6cf5a22563630aba3613e3c29e1e28e7e3e34f971f0822a5aa829e3e58f420b7659f0a882c5966c4be1369cc1965c60e4ad65933c69045963ca0e2a164b725d89f192acb9e3b5638b091a3893e3c60e1f08f8e5aa649b2c98b3a4b862833b8a3ca8bc8aee2bca2818f2cb862e087f68f287f63b460eb05d82ed42ae49a39090a95aac22a83a50ab92696aa92aa4b642a65870a9861994cc22692fe53292f651f18387c21e29fa192de49a1d1a571926d6aa92a874694787465aaa58692a8bce92d81fe39194261f0a49a0b4658b0a982c5961c73a96187465aaa4aa94665871cea4b1960cbce0b064ab2f382a20b1885a92a60eb1f0a0e995fce4242a5b3f0c4922542ace3e5044b732dc90a95aadb3e38f87465aa9b3e95de55e95cc2fa92b655f39094118adc862215a28b8ad8b828945e9311e84861678e8a3b756ab1d1a28a1fd82a20bba27e2c4823e0868082957808601d801e0068af26cfa53a1cea1ee95ca57e))) (q (q (ReplayFast.packedGroup 6 0x3b888661729c410b6cb4685e91f6021a6023b88d96327a85e3638d822338c3e24682da218a896184873a39ba15208782faa4242db2f5808632788ce9ea82062d1a602a1786269a28d8e365a1e63b8a77a0b5a8c2a28a87217c8852a3d94420618cf20b648af2638d962d1a6023b88bd61e7a4ca26c885e2118b4685e898e47d8086879a87a22b82fa49a933a4bb87d235b8cee823687b26380868798b462f58c66a3f845ea1e692730b8c323a369230798625a47e3e203a845da46c4be6df69170cc86aa1aba8ee9ff68d733ba8d5a3dc726a3d69130e5839a02f8cd9a43e1e6869a3e1510d4e6510862da25cc9ea25690b4ada8d392f9339710e90a17e85f20be933a493a8d24a442db7fc82da710690b2638d8e0be926a4ce8d6e1f4878680c690721782bda40c1569ed68ff24e909223368fb0be9269a30c206085a6023b88b469de8d962f58d8e47d8c9ea308d8286f8d3e142687b0be926a4938d6e1c8a879a3dc7224934263893a14d088cb420888261a3cc13212268ef239a0cda3ae1862ea68e734f8485a38c32e0cd85092d8ce3ea3649b31e78d8d26ac9aa2d889b1a37ccee82b68db0be9329a35c5da8b868d333c87d28b868cf33c9491a32cba60b2677f9df90a5a31c7ca1f495e5879c93687968c3363879ea2868bf0e286e1a2ee0f62ea68b73298c65a2ccc92a22a21da2bc2fa49468ab2808ba9a29cc9e34e8d81a28cd8e32785fa9fc8d822338866315893624ea876011689f17e8879a26ca524b96897142a89334f8d81a23cc92342a88b30f8d819c7c5f29c768872bb8af21b5688302880fda1fcee21faa201a1ee01276783e667b687711683820de8819a1cc4fe363686f1c98722491601b7c9a01237ba019a1ac6ba1ad8b15a19ce663b668637cba02237ba0152b9cae62ea685f30c8c4e360685b21682bd2c9cb262ce96bda15cd3e11f685328ca5f9a13cca286b68132f5a17ea04684b7b39e8612e9d4da11c8ee28a68432f58ba9a0fc17201163e38f8845da0ec79e0af68371f390b135cce7e35c49e32bb89e18f8e3e204068331f4a291920c5c292085bd35cc78e35c682f3a08a5a42c63e7259a3e6258682b327a535a09c0aa04168232888a2a2378a8da07c34276e486b17c8869a06c20e0af681707d82bda04e1a62b1680f4248285a02cda692da38e38368072978da692da38e8df64b7369a4b5a00c6261b867ff081821601167fb0cda2c962add6a9539e81627ce3e390968d60dd8366278dee62a67f74f582fa4b565273128336315a5259fcc2aa0b25ed79fc9ed67f0876a80c67f39fc9ec61d79e999fcc7721d89fad9fbc48630ba1ad9fac8862a68b1597ccc3a3128d0a97c67e715e85723b767af2d3a7ad8facaf28fa4a7f23b8a7d801c43224d808d7d7c64a6d25ee3801a01e2689b6979dcaaa6a2422f08b84ce1269ee108bdf5e12d9e7507cc22e07c631f2bba31d9f8cb9a84a8b1631288f19f7c2aa26281356a0da966a084c26a267db0ce83321b667d72be8a9e18986d920cc83220b88367d248337cb88327fb67d39f5a7d180bdf3267e83f280b67d720b882620d9f319f4e7d27c688327f567d320a88227c553bb1ec93b99f3c2a60ce8622316a1299f2c31a0c1941d5e6c3060c694095e5d79a5e58b159f1cb5a65c820e24e82859f0d0ba3e687753c2ca922ee8f099efe4b68e38e11421ce4e42167bb2948cee3f367b7393a7b33678eaa8aba4b5586d6c63e3961986dc7fe399823a1d0a1b59ebc20e85e67ab2d48a7630467a70c192259e8caea304679f09287fa8364aaf2ee8aad9e6ccf233b92394eec7aa1ed93b99c2c3060c6921d8c5cbc28c55e930499e913f3cb223f366e79c2a6e59acc3e29ac614f395a14d08fc23e0b9654f124a54d948e52e94862f72d0a2f59d5cbae9d5670b148a7099e5ccba88766532f2a65197ac0be97a611f262a11d987c07a987649b2d0a4998e6cbda8e6552709295250d1c31e0d1503b13a903940cc06640c67933888c4e3108dd23898edd9d4cb469d4678f3a087b69e0678b1cf823a9a46787367a5da3a967833938be99dfd06a38560cf2a5a0cd9dec88297767773a089e99dcc7828c5676f9db86561999d9d9dbdfe61979db9473ce4238f91cd9dacc5230d8d869d9cbda7985d1b1789f413f9ca363f959732f59fe9656c88247d995a47b8e42473595b22091f638f8e46471594f22091f72d18bc689b51d3656994e0f383e674851af2f2a2f1466c8827fa51933a38ba9438cc363148d8636088822228c461e78bda0b289d22e9a7668c38a724388ee28bc8aee65c50e300e82d600b817e30d8c4634288823148dca0be90e27fa919247b91f646e919a33b9d19464cc363118d0a46491ae3918cee47151934648e3a46551af3118c5237291d200e82d600b817e74691b638e91ad9d9cc5230d8d822f688824399fea0c291e239191bd474ce46474646b1228509798c88222289dd77be0a67d98de682a5d873738a29440c4260d450e70c282fa) (ReplayFast.packedGroup 6 0x568c7ca568697730f8d85a5ccf8e580696f34f99cda5acba20b24f9f3e78e95a59cc56361696386f89dda57cd5a7e684b61339e6da56c78e3a561f302ea1f1a55cee621b6953909a4a5a53c8ee852641f90789d1a52c156575694730d80457ffce661ff9ffda50e2629d260ef0dd8e661ff86dd41ed07a3e2a0ed522ccf233b94899e8cbca29ca7a28dd693329c8c11a2fcb5630448b322e91f5107c8b2107a7fd8e3ce128e389f5a27ce66a2f63df2818b15878d06a4294ff733b8b3a405a3de2b5a2a93eccff63ec42dba27a9322d582da083a1e1a4eccee3e668cf33ba8cd0b6c2da0c1989d27bc97627b69330c1a931a4ddb36670818e70e633339aa331a4cc2da38f96953eacfaa20e692b1de8839879c15205592813e6c29e1f48e82879a78242e8f9a195863a1dd689f0b6a89da31c376114689f0c1a89da28ce3a4b2689f0bea88b38f92d527bca3a27b687b33ba2f5a16c6962c5680b2d1a1e168ec88668e67bb29785daa0263072d48bce8c163df3f4a3de242674b39987fe3b766b73998ecd96dccee594652b1249dc1949ceea98064fb3248d0935ccbc235c61130de845180bcba20b35fff3be8ed17efccee2948e1158ecddaa3c94930aa8ba9116e15e0b0441f41da8ed0b6c2daa28a45a116a89e213885a21887461078bce2d58c1228b8ee27ffa1ee09ca87a3469492390a8c658ea02e1909fbd7ffe45aa16845918bcc56360850d116e45a3b8841e18b820e2f38b563048a2ea1e84595f3cc2aa22445b9168ee2116862e083949296d561b92f956d18bc41e2f38b563048a2e916828218ba7aa24e99723b8a4f918bc2be1168d1a263a7ae2d5828a08d828226c810601f9ffd116c41e2f38b569168ee22fba92a586845a09980fa038919218ba7f217ea90a426462f03e80ca07d898e9eb8d8e5f38852109844218b57cf03e826646480e2082a90a8a751933118c5a39ba7e918be76e9ad8d6e359a7ba54c445b586841ea4aa1ee082898e2f38b569168ee20b5829208d845a9ea97ce341862e9fc85fa05f88662069192656a349464c332949488b3168c52222919118be1ae84485f6375862d844c2d6219844a20685a618bc98e363a76e18b8d6e359a7495f3c236082a1129d8a29d116cb560a482360828bce11697ce8a7986730e8c4a34257cf30d8c46342445b2d5829208d8b0e082a45a3b88bce304a1125f3a7f217ea34a219845a222881a2a085a21698a295f3e1122d5829208d820a2f397ce117a1ae30da29d5f3e1122d5829208d820a9168ee22f38c1217da9322a0561ba4a820a263a7ae107a45a3b88bce2d58c122fb885e21189b20ada93a09980fa03888ca2a0a90a262961a10da52a2ea97ce39096395f3d86619797cd262c88a262909994acb96a4d608f94a8d09586ce42586963a33ba08e81d89a26e366b7586963a33ba6b5a4ee92a0ad898e916885e1e7841e9eb8bce2d58c1228b8ee22fb8292a4ea87b9eaa4fb390a87a58ec2d61f4a4fa3e39639a4ec20a2a0a90aa4ea1ae112845e3318d09a4ec2362bf8c36a49909a2628ba9a4ae45a2d5828290c80ee03e82be217a90a656a2c9107e78a08282021cfa2d208e8b560a48bce3048a2e9168ee2263841ea4aa942214a8c202a81069eaa946363a61ea4ea76e3598d6e1f4956da51c3329fc85f24268c460e769439168ee21cfa2d29e2a92a2d58bce304841e21987a62fb823a0a487e20b2a93e39a8b0a0aa8ba228ba9429eaa939a50c2d6263a876346a8f62a08a2a3738d327ff693f0aa8b9a08ea7da9fa908e426693b390a87b38fa879a4acb569168bce3048ee29e2841e082820208e873e0a482d6263a1460388a82a4a8866a4287e2a4ce9320b2693794aa92634269330aaa12a05e9d85a4ac852103a8c1761cc462218c522229d85107c20207d873e8b4823a0a4898e21189b2a3080aa107a6f624e89527ffe9327ff8722a4a5fff8049b5e2689ffda4cccf2a4ace42a3165b7390a92a2cea8c61c8a1e696d68c738f94c9524ccee33c949238e949d107c23a0a480ca8518376100841ea4b8cee9eea8c69ad692f390a92b38f96c5a47cc3a3128d0da45cc2a94d66b79ad9ff1a42cc3a31283320cb8d0a113690308e86dda3fc4ea36368f70288179a28e8a25c868c31b786ce3978625a28e7ae0b6689f216a819a25d0aaa2742db38f82da0be8e424c76403022a401a1ed72ea409709a1dc8ca02182bd9a6cd3e12264cb0359a49879ce4e3a087d28c05d1b30b8c3e3435c4302085295aac5da57c54432548d192d8c5963c548af020a84d0b6ce3e2d891f62d1a17a22b898e98082da21886e636580868798ee29de8bee2f5a7f20be933a39387d23a0a78242f90163e4a2aa5aa92ee4ad893a1cea91686f8ea249342db22b898e0b691f62d1a17a98094422148d96021a1e63b8a77a2f582d6710a7f2746850e0be83369ffa91ea3d924e33c85e67c85d1b021a1e60cba69a86fa8769ff5c430be926a1e18d6e746544322b8d9628ba602)) (q (ReplayFast.packedGroup 6 0x8898ba6549597b2d5824a2fb8e662009526895aa4288c8b9a3048b162829979030c0c20e763732d5a371a6bc24a836665f08d80e6849664781a9dc212a9ecd921e4863b7642b09282e98edc7cea6b4a3328ca5fa90a901d3dccf7240d63331638cc60ca4d8b1238d8983ac9263465ccf08e8b5a8cc5a2713e809102fda260e880be2c55c93212860553ec50218254e3008801204154d309c82bd52ed4d219994b9534d4d219a864e75e54d3724864272654bb19b864a73354af008801203f4fdf3f7a64542dd43253ea75e3f7e65e13784b26a84f7fa2080a28d3817d0dacf6a3df80070da800611a4b3f2e982f527ccb523034263aad924aaae94d20c382fa51f935e8a0a2a60a894e251889f252e8a3a5138b3e098905d2cfeaba5348bce27c94ba9ea949a299aab6492830e51f82fa4d782a227c94ba28e944eaae94d28a094e22f38da21768e0e5378d6a50c8adf1e7a25128ec7ee83a49f3aad924a0c3947eaae94d20be935e8a094e2aaf8ade526a30e8ed94ae42e897628e94de3678fde2f08d6627c819226b4adfaad924a0c3947eaae94d20be935e8a094e28a9946239582262f98b3e23690b62b790beaad924a0c3947e0be935e8a99462aae94d28a0a29653850b729088daaafaab6492830e51faaba53482fa4d7a2825388b6642d6abf3fc90c28edeab6492830e51faaba53482fa4d7a282538a2a65188e568ed94dd9a5e2ae9a56abbaad831249262c7395822a0a787863a0860e8b16ab7537a7ae531ce465316ab305da335aabd09a0b064430a2a4420a0508f2fd8e664236aab083a3699ecca369ec6aa720f874daa8c68e1866a9faa7865a1919f9daa7dce218c9cd5aa6c3b60f59e1d8f9e3e62a3670b9c2920a0c292cdaa5da0e240a045aa4c8e225949872618a29832cdee37ea0c9a9fc012a9f67b728da7b5aa3d4b252b8e3a5296a8b186a1ee07a8285aa0c96686f8ea1a45c3a2a45aa81aa1c20aa0e6a8368983a23318965a9fc126a86534f4d88d664d36a7b86f852a3268965a9dc1261226a7318485168636a1708ca27da51c32ea518529a50c07a0d568f30498479a03e80e7df8dea7dc680f37c8dee82b42132d38212a03667b8ab89f5542c29e08a87c20b754fb991851a50c54f331c8c022258fc23d84b6353c851e2d8850953cc082184852a1458c2e049859612254ef99eaa1553ae28254294eaa5094f953ace9a98095063ba94f249594ea0be936953ae6022d08e9a39e8eeaa3c94ee33ba2a653a870e1f1a301a3ccd968c38a76a3c6a133538485a77c2820a4820a2bf8b0608da9dd9d6c32ea84a759a9bc20a0af6a6b3b8a601a99c73e8b46a638d3a59e20fa241157c35e1576a5f13baa3e18980329fb6a5b13ba18d725c64e725691b0a882ed99eea5a99e84baa46667ba969b2e134a679a96c4d613684c26c66a17a96aa166a984de99e6a17132aa15a96dd6a6b184c676e6453336a451a95c81e1c6a0d5a94cd4e11f642b2f88bb290a6a4f3998edd8ebc9f627c8ad68eb6a4b399848a3538ecda91ca1e2c382e5a90c2320bc6a331a7aa31a8fc01600484ee1218c4e1896a3b2408895a8dc4f2a136a3316883fe0e56a2f02c80ba2c5827a1d36a2b29a8a665955cdb73686667256a270c39521354cd521206a230a4886602a840e0e76a1f3b8886d53de7ae38e94f953cd5025418e7a2f98b56393a94253e8d9628b94f28c38a7253b94f633b8d9e8ec88da42fa3d62d9a43d53ccbfe53c82da8b09369a50ce3a54168f353c89a653d68a709386d59bec172a7e66e789ea941118c1521186643990874d92dca3692d4b272cc8b253dbc9bea294aaf2c88aad0abe6fa9b9423f0ab823d1accd52a3c45271ac858a1498f6e122643f2cea43d903ca4e903616b0b4a1699dccbc29dc697ba5e89d18f6e3da3b6608725f8d55574c15605495d1820e0868208dde81f6a1b14586121426a171339ab1a84c01e3186a0f3268c65a82c6563a56a0739e8e95a80da6e06e9c299e1caa22a786213aaceaa2b5a785a7fe10a161a9b9a7ec97aa1156532989651928c0fa92869f71c986f64a664a32d6a4a20a369f30639a21a7be7ae62769eb2608135a79c4ae7a169e33909709a77e12a2ea69db7539dfa12d9acda75d08e04169d325e8a21a73e11a3a5695b39f8d6aa56683f081821641da8c11b4cbf21b44abb22f8ab92c2c166a0f40c72c280c5a72cfc241069c735a85e238569c32f68d7e1478ca627769bf034a215a6ec97a29ba439118c7ca118455b39987ea3b64463173846215656db29296d980be02e2745a3368c9dda0ed9e4d594ca4659469b72e882c18b8c5d28b84e7723a8b1533eccfa1c88e75a6cc20e0a069af3a0a3018fdcaee8fd62fb33ca2f9a6ac37611269a7327834da68c7261c89235a67c01630c8625a66c7021cc92ad0e0c38203169970b692618c0ce4e8c06993020a18da63c2da4b6617f9ffa17da62c2da59b69872ff82d9a60c0b60e8697f327a26d8e3cda68e3697b3278d85) (ReplayFast.packedGroup 6 0x5ac819206d821266e85aa37799bd5acdae66c487726c750b79168ee22d5836a8b6820a18f823a0808bce42da7f2a51a7f214a8c3230b82caa9ca15e12287fea2750b79168ee22d5836a8b6820e5ac463f2d5a45a3b8836a8b6820e18f90b65acc2b65499792249cd1a24950b7916863e3468b560da8ee28b6820e2f382ca0a89792249c9263e8db2a06d99b5249c306347463f2d5a45a3b8836a8b6820a2f3a3728c38fa29888e6608e8bf620982ca18f89260aa88e68d28c3a0cc83363158ea21428d8242d4fa39168ee22d5836a8b6820e5e4a37208e8e662fd882624982b654982020c18fa26ca9aa663083e6098908f38f93613e8cb5618f88e68dc8bf65498a762f381b6064992a084817e04a8baa83d864a66748275dc81b65d1436b2f3882607d82c22d588268dc836a03c80e624aa45a3b88b9a0aa82a6a51863e1d2861a07d9cca9a38646725463f2fd863d282c2a2442910684a49e719b9d5d0dac82607d8bce0b08b9a9168ee22d5836a041a44242387490dac36a084a45a20981f62f382c20a889e63478ee22d58bfe424807e3e88a0a5224fa30b681920c19b2236bd68a2249659282e45a2f3882607d82c20a889e6347836a0848ee28dc8a720c1815696d967d279c36a084a37251081926ca45a308d90810dac82607d8bce0b082a20aa8b9a8dca45a5108ee22d58bfe2fd8e9a0289bfa05e81062798a0e29c8a0a148807a5b08ebe16585a22c5826e70696b26ca9f227869f7a79f83b232d8d2e1298dae3e883695accd1e52282da09883ba0f89e11522d48a0988cf65ac5c1b7599d567418d1e0f282620b694895b0c1f6927a74a3b7874a8c748279eb9c1a084a10e9168ee25e4882670682128dc82725b0871a0649b155b0cee25e4944209887127c88cf65b08e465b3482770682128dca45a3b88b5624a893a65c8826838d792843826609c82b6838610f0649a89209cb568dc893a65c892a70682129168ee22f382c2099827220960e32fda7d23af8b16606882e60948272fd97928388b163af81926c588266c760e30649771706e37291694423b88b562f380a2706892a24e8a7665c9bfa0b0826609ca0e205f812a84398326068e725e4871209860e309c82662fd9526836a1ee3af8b1672fd81618e9819706c0a29bd810672f90920b082a23479c170c197916fec1220a8817d6fac4b674a5bcf3779b3127ec1926cb482330aa975084cbf691682122089c3636f8dc63ae89fa1545793627969e396ce465a249fb5e4a3722d588f22c5826e70682661989bcd23cc92a02b88f1208c2123669bea9168ee22d5a7ae27e91cea7b8e5a6fe87fe86d9c228b688220828202707a4821e85bfb9eba4b2aa2860e7054e5b2d582129eb89fa9168ee2a7b9bfa70691ce6fa8272927a74a3965bfb1c0882692c87fe70849fb27e82329168ee283882329eba45a3b89bf9953d1c639191ed6fac3320cd85b9396c74a90c80ee8b249fb9168ee2845a7ae953455363d81b669742135e4a45a3b88b562f3a3722fd855208e8e66988a1162c58e5a3b08eb670d821255c9bea369a54e38f823a5e4a9e223b89fa2ea82aa4269bce0a2868e1939c15953dbfa838d4260c1969d6fece465a283065035beb0cc83366fa85466fe557353f95035778e4657d54ff38f94f739095e1396c23a8459792708821239694f6627959953dd4f638f87b24e654f71ec939d396c7ae6278e59084c23a9f1a2d208382121d0a9d60a14e5b1f293d1154c55270782be080861a1909c151a0d38e1f09571154e45a3b894ea5e48b562f38bf653d9c361549bea1a08ba60ad94fd1a0d792a4494ea70882c2080820e1e8861a70586821529bfa1ac84ee2ea8d4e12280220e98cda331826a099845d1a0d50219d9c1a0ff864a6f445532f3a45a3b894ea53d9c36708855239682c2080820e1869c161a0950392c957d396e45a3b894ea7088bce53d9c36154aa422e982a63b78e5a1889c161a095721ec938953ddc222fd8eb253d82a60aa8dda6fe87721869c1553fcbf6978a432a4454f75e482c2350a1ee58e9c161dc9bf953ad4ea845880953ac23a08c8809262c202082827203e80e2a42804626289822a0536b0b8a8a9495d4fe53d9256540830e0be952253a936953dd50253d9505814e052838a04a377a04d814e0528178df68195d5b756a5529539e71756dd5a76e849e74d6ae37fb9dc20ec9e45736c3de0f19d0d412d04a7366adf57a8e3e57b6adb1999d757e3df8e18e865e75e5f8f763864a7e36ad710aa19dab4c7228056acf2cea939ab2c7ea399a23a83d8ed1a72c05231b89022aa889aa728cfdab0c272ab05a271089a25ab1c4fa9876ac301d843aa2063ab32084da9a74dab36a815a8ea8e9d99ecd9e99ea3b1859cd9e2938e7a8df905e2b5cfea893a1662b58e9daafcbce8946abb2f2a93197ec70e8aa611b846a5f9aadccba3738c2e34367c3183a7c28a56257895aab6210883e7cb6ab78959ffa2159f51895c85a211885e7c66233)))) (q (q (q (ReplayFast.packedGroup 6 0x38e93794dbe30e0be8bfe49882da499525f497952e0be936e8a0a2a654da5325436443200a86590cc2fa499434b0d2a4518fac56aa3c63db08d82918f4cc4239a86261b563bf0c2938140dc05a40d63af73699658e8c076086638f02188c98b6c7c654762cb1fba2998a8cc423456243916875168ac89268a61ab2f38c1985dc2fe499616315ea6e1843e3f6a405757240805a35b94f101bc06e5d55e132f49e113dfc57e3df60e3104a2a13c7cfca3c780dd7b7c43a09c8759440c07a440445ba48845953ec85610f94f979fccfe96480dd5b9c8f60404f473d196fd416e41641650cb0a8a5813d1cf4638e96e53d1c81e3d1a5265bc4f470c193fa0a883168d993013cfcf464328f3e3fc8156367a3ad786e3a20b05e13022a5ed72fd5262e9a3bd71ae38a2c55c1b1cf8e661b74a432368a4227d58173a0a5091a2cf921a257ef2f5820e2d3aa6119ed81a605867a5fb58a33798dfa6285b3392aa3d968ecbc69ea599f01e828165ee45a0848ee92b7cbda2b758d38fa8291619ca0e37558572f6a96a277544b1f287ce4d9492f2c5892e0a4533f512830a0c4933e8d3922d613c7ce51594da0c287be4d9a2a651a57df0ce83321b3503731caa39001ccb634b85460014c23877a19a8588c2240d433f0cf9d160f39a310cfc33e0f99a315f4dc72641890271a57877b78902663575b01698d15ace06e7b38546791559b20181763b78b9e2e98a2a2c382f5562c0b61638395470c2368f450878618d3e98b4fb32a18ab62a249e72939085084d58a2d5a7ae916870226282121728bce1df94724e2836a65e8232845814e0daa7ae3ec8e4647096de57789e6a0197053ecc232845814e8d387a60da96f647a95f659289e61ba8fb25c6558b9eb898a5aca37229c8a7a2d587029eba54e91682123b88bce2fd82a28d382320daa11665e82c23b08ebe3ad8602181a1ee082959a0b2901a13e958a5f480e202e8b165f7978606d97595f4e7ae953909a2608baa5f7984e19297d15f7d85619297d637797dd615d8563779851562c02a00d81811c0d4721c082a2458e7ae4e247038dc8bce08491620b0820e262947229e85ca56282ca1de938a8d3997a1e9a4b21c08e5220e8fae405a2aaa4b559b619843e1108292a7789828fa558b083836a4e251ab86a8469458ce3e51c91629168b562f3a3724fd91aa08c89e62a0a7c639096e151cc30626251639eb8e3e45851cb08ca24210e8285458d1629168bfe0b68b562f391ca279a55d472ce4247251632ff82da26282122f3916251c870238f95893eccfb292d558b172938aa78a34e0daa1161e994fe053a4b63fe82a23eda92a0b254732ff82da3908e3e504a32258d51632ff8232263999d3e7ce3e4ed4f3b3ffa771262e45a3b8a7ae5e448f302aa6f51ddc15a8e342139168ee223c82122628775084c8f2084a3729168ee229d8f3a8d38232201a7c64588f9e38e85da564477723c82128dca45a3b8877629c8f3a8d38806a7b916317695993e7c5da5674f3ba7b93d25a7967e17685e6055959a51fa1b65838e7e1e2829e54287c21838f391ddc8f2084a45a3b88b562f3a3722a089e6458966a4f4969e17685e63598bc2566947e86d960e39f878a0a787c21838f9e1dd516391688f20848ee2458966e17993c21769472562a1b6a5c51632ffa45a3b888f20b68e429eb93c9279cbf60a8a34e08c82e60588ebe05ba7eaaab498b45da7ae390916123cc5ea08448273b085b90dac8068d3426f06799b9084e7ae249a3729168212209836a262820203e8272a4280ee038a12a099a7ae3b88bce5e4826e54996b109bcbf609ba786a2e426f2fd826e3ad9cbe2ea426f83696b1084cb56916836a209a7ae03e80ee0388ee22f3a3722fd82c20af82a21e889268b2a7fa30e8c4a0cc832e315a90a144826e1d08d8229c9bfa23ca7e20848ebe16c9792838863e27948279eb882566fce465b74fb33ec8839667d38a38f8e420b696e1473db2e06d99b9427db3206d99bd249d1ce953482766789269168ee22d58bce8dc8bf60a8a34e08c82e60b095262018ebe3ad82924278a76209aa2e2ea936b04a8181427c2320a882e68d388264da8a81249c36a9168ee22d58bce8dc8bf629ea5f224982a28d382320b982c25498ebe3ad829208282029fa8826a8b909d667e45a3b89745249e45a3b8892608397475e496b30c1938b95f90b75098e4650349270daa37229c8b562f3a4320b09bfa5d1463f1ec87aa1eb93890dac36a9168ee218f8b561d2829208c82362c3a2da083820a5e489268c3aa7aa4590b664a865e66850b70a48b0e08c8926a9e96b2a2c81b642d9aa60f79b155acc2922c38232999aa82a6990b70c181b64d39b2d414d052052463f9168ee22d5836a8b690b6080863e0cb820aa9e9a3a0aa95268dc8a765ac87fe061974708496c3067819263056b32d5a45a3b8836a8b690b6082863e0d582020cbaa7a68e8fa214a8c322f3a7f2189823a0a4aa5a2bd86123998bf61b8a176) (ReplayFast.packedGroup 6 0x381c23246449f72fb8a9a2f38a4a27d82a222249f7292801e46d8e0646591f244688da28f8ea636790c23fc815627d4e07292801e46d8e06443912a9e38d9e42f90c23f48ff241a8f11381c3060074a4b292801d311ddfa6f184a67be4a4b084994e0c390fe43d8e3a43a48870c590f51c0dece7d2849e81a401f442917e46d801e45b8a4a1c0918e54c8e06407a24e8a487a68d34703007916e54c910a00e802e08c836a543401f45f95461c09546221912e43780ce45f873600b801e03f910a3118c368c88d0e1d58cf267a510b44282fa437830a45b94725524e07220a75665c9165221c88645f91866538e3a459488745b954a46d88822218da644d954245b8a4e9d5901e3cd953286d836a44e910a0559509221d17e45b91b62938882221953a459a756407902640a8fea3f4906a3c4915655390de03e8b5a9d8895e3388a863818bda3569e61553c31245b553b45b888254e554b46d8a4e45f88824638e82367a3a6431902e551916e9d59541551d1b645f918e3678e828e990be3f490c23fc906a3c4a3064554f132938b3a33b88da3c45543459953b65c953154dc24a0bc4b3f200a2260928b3d54cc312437552f732863a1929c95438d0e29d9486b1fc88693f7e75e3f754f708c94f554ad52aab69f8d54ac6567e3551f0ada1c553dc03a00b94f53a9c7b63a95513092803a00ba79e543c1828454ea73a08d9e3a9550718387aa7e451bb0c591e146dd1b638f91b9540c436a5054f78d3a11650dc7ee06053872e58b8a2c553836ab9aee12a9b6149ec7ae57c526b2f28c0d495c5760ca50b3872a27141ee1262d6a3093cfc9a26e14b23313a85e99d490b2c8890a1f987ee3cf8e4655d97ee41e4f3f1e987f61fb8b222428f3e42c97ee4e0950142ccbb64a58e829028e561e28a6a42ea67e42c8ffe2c7a31649e92853cfc312242cb2224287e61fb87f61e9957a57c92562ef95da5fb8f3e4a252571e98b221fd87ee24295f21f9957a395a38242e8ffea5692562b7926a570538338f8b2149ed27e2ad92792c8cb2224287ee57b83125fb92912c8c7ee1fd95fe1f987ee1e98b2256095e23a08e562c7a50d3aac4feab54b2324287ee57b490b1fb8b224e194f61e98b221fb890a4e187f657f87e65608eaa5728d969808a76213885237595d64e08d9e9ed92921c381aa7ca538738f8b214e0cd962d4a3ee4a0c93a47d490b3aa8b2224287ee1fd87a656e95a68a490ba3ff95b649ac78a8c54eab24287ee8c395b61e9890a1fd87ee8c395ba2c8a29242e8ffe2ff926a56b8bbea568ea949ac7a624287f61fba30e56e8b228a490c241a8bfe3658a2e29c95aa367a74e3aacade4954b2324287ee0a88bce56c9436305490b1fb87f624295fa1fb87f62428eaa38e95fd242ceaa1f987ee242958238e957d242e29642f8fd240590ba8488e563aa8b2224287e61fb928257d8cee8aa86e698482322d5a6928fb81f60328a662ab926a8bb8bcaa4c95d54a0ce463aa4f13903a2ed3aac90a1f987ee1fd95765798eaa8b092853aace568a590be405a5fa577490b1f987ee1fd8d969808bc628b8846242958657e8cee5fb9296034870e8bd8f1207da59d242c7e61fb87a63a0890a56095f62ce8cee1bda301242ce82980885221387e61fb87a624287e61fb957e395a29642f8f923aa97ee4a34eab1fb87e655f87a63aa490b3658a2e2d188f68e18b3a33b90be8c08fd247da80a2238086242891623680ca8fb928203492714a0c70a1c3922e4a08a72a43537b669937706a98fd4dbdb166ab84926bb526b57195be38e95c9497e38e0b0507b0c49271418c84e9164fdb0a8a4a53e6c7c63cfce563cf498b2368a3e367a5da8e947333e6951e262926a3f693821cc95620c5a2a6548473355982de2ce8f9a5478fda4e0898a49aa2a69e7a322548950655b873233ba3b53f6c98aa3e4f9b262926a3e682fa4e04f9b3e695625598e520b7898a49a82263f6952241e898a49aa87a5594fdb3e69562559898a49a82268a096193e6c98a0c492693cfe29642f8f923aac226183a25d262c98a3909565262c98a558a3beaaa95592b5c73e90d498b65e82de5598cee2ce881e262a2c255b8f9a4e049af8938fea3678a4e3aa49a716186010b7d25e26990628c38bce9eaa37228b821226b9546552953a550a2c24dc81561f4829e3cfa67a2b682dd26bcbfe2b58fda26b95668b082da4e04fdb0848bfe55aa2c20b6938526bce7a26b4ad72ff954e8b082da4dd49af2f08d662978976367a1662b581c23f689ad2dccb728c5525f54b89a654ca7ae38e9529418d97a2694f3b3ce9061269c9a63f9d26a38f9265269c9a6a894dab0c191fd269d25e269a2828c3a2a636a9542544926294c954936ac9a68a08b522ff8bce8a9a7aa3048a2e3f9956e559955239389768b68e829ed8daa05392561fba9193f9cbc28a9a2823598e3e55a951a5538e7a8598e563f987c6065a7b1269cb528c3936e4e093722f3a44e9ea937e3b893764e189a6)) (q (ReplayFast.packedGroup 6 0x2de89da141a12d095cafe2b88291037c4320d540532a78aa218997d65ed805213e980219097f9014dcca5f597b601482560ea83fa108842a5fa97fe6028c6e39ca8b66028cb25d0809a601805a2408cfe40f90468778f1a0db86f203742575f5a9925ed40535f597b62e68b7a01497fe095980a3269a260b342575e897d65ed80525ff842286298062aa9cca2bf8ae20a18af62b89cca33889665d098062408a9609592e1014dcca5d097a201497d65ed8a962bf8ae21b9825a0a398120ea83fa10a97ea602809a32c8c6e39ca9ca601a1a223d9e7d604dcca5d0825a5f597b62e58b922a58af62bea18a6018aaa49083c60fd97ea602a74687d857a9f9981228a93223679305732d7d65eda61e5f597b673297fe13e86566005ccb5f597b698797d65ed9cca2e68b7a13e82cd732c07a2a58aa209c8219726c07ea695c972e6a3f95f5d7d65ff9c1a6c89929710c8f60424a9b32e8a99706d74206d976d6c8ca962a89aa309ca3a153cc90253c5a8f39199bf38f95552a6ca9e2a68c9291b595b34c8dd164acb9a2de82c15f5ca9e19686325e8a9225fe575b2e68b7a0b256732a78aa21894ae72b88ae558ec4966df561b586963a6b984b26c6563b13784b679c561b6cb9e8212b9f4157fe95e7e6849a7ab55fba579f25579d5e612f84ce1269d45579d5e66b184926c155e712784c26a855e312f84ce5f54f473d19671575cc2a30b8dcd571ca96a10403b00b803a05e55bf2f6a41d56eca5e29a96ad265c9966e9a09e267a0a1284cbf22bd8a122ea55b780386568154997265a0b62669bc5265c9962689bb53d1cf465be55af202a6b6205504b41295ae198865e726552b7e3864254a55b3373a22a87e55af19590490a5c29620255ab34b85469b3a1ba11a51c710391c5569ce5e875559b79d9b214dbd36e5669d561269d31566c4be1299e6d561c152a525583242a34d55fc902226468318f868153cc05a53c55771f0a2c554bc5da54b4f5b01c8f5955bc4ee448512b0749129559c23a706500b2a8900953dc03a53d489f323889d3bfc4f23bf556334ca271556c50236355531a3861d553c0ca5d6406f321806d552c59a3765547761801d550c4f6a5b4d5304c8d5154ecb8ea4f5533352963954bc15aa014a3728da7bd544c4468014cfb2ce8cf9543c15a9ee500b2bfa7d52eecbba40254f700da19551cc71aa68489f01c889d3a7ce9e8ab8a4150dc38e1b751e32f68bd60d34f5b3238f5a0d151c702aa16146fcb563be51bb0798ab2021821946dc80e2428819466c5aa9ae519776683ce7424abb2f48ab9464ca8246b8a890f6c3da4649d620f09dd9464c3ba0eb9f650f6de4e78583da745518f76784ce6ab51870cda5ae44da73211e802e05a896d41bcbfa2ea8afe0ba45578da879e41b85560ea912254b883e8a9a34e990513b29a8a5e4bd51370cd801200e812625b506f0cd906e11e84861fb8c4e44be5ae189506f008801200c803a41b8619448c0928638c2e0048485155c79e86185564488126a84912e44ea8f20cd8176007a2ca42a856a44d8875459ce3e66f5157296a89944fda9218e9a8d320cc829aa513b2fe82a28368bce2bf8ba944bc79e4488126121855696ba8f215a912e44f885a44e513f21da2a6890513b3138c2e189809254b51378368ee62c49e9144bc79e44881261218d3e3138c2e155a8f205daa1215aa18650ca5ae2fea2a60a8a0da1888afe0248baa2f68a8644b81da0719aa66a286466c4512f44b81c275884da7da512f6c99abe1309bad44ac1ce06d9b25448c556a46510f6eda0b61369de5155c79e210890a1fb87e620f884611fa8f211ea62a30b8c4e0048032188aa9e86b8556749853677f45577419d6e1559bd1438c59e9b14f13092a8c13c2cc328c94eaf37195992f8c80637181766cc959a3aba4852a4e0ae82d8dde82e4a4b0b691a128cce3a44f49f73fb90be26249eb0fb83e264a476f6ed81967dc47670c09119007ca4a65691da47b8e7e46d88823c491a6007829e0c090f665c91c62a48b1e28c401f29291ee39f995a47691b62ed8f12469897627a91f23598c363148d82316801e2f88042446a2a627d87f689f862243d8af22cda77aa1491c64088ffe3c2a3161d9876e7f04f13292801e438911a3c4a765439cb323a0a835381ce063a9c7f688f4e078968e05292d95a3a990e62924ea72209972292995a0c28ea5442c73eab250ef7af9e7a12e9d3d43ac4327104a4b2928e3e4484f133148c363608ade3614a4b292a77a2494a4b007803a00b8af28459436836488b2bca27e0a88bfa2a68bd622249f753d801f00789f643a83060c38a4a44490ee5448b5a3c44a4b27d8bce3058a4a3ba50eb0c6801d437c30e43b4f1300e802e2fe82328d3a1163c491913fccb4a9774f1320181813a9d1e238e91bd27dc01e27d892646d8ea6476919647b8a469a08e7e1e08bb64088ffe9dc8e964698d5a2f49e613a9cbd63a9919a38f90fd3a9ce3e46e4b7339f8be225d8b71) (ReplayFast.packedGroup 6 0x730defe75d84c27e5496f905896d177c3421779d55579c23a84d8376a3086de079a31d541d5e65414bdf2cc8bdd72bc49a72d863a72e5cab01e84028635ca71339e696a5da9672b864e7a25a97198863a72a5a8772984ce6a15a8b6a2849a12d9cc16a2da8a1279a95764cc6630ca921738c47e11e8c2e86c5beba1395f957fd4fea8fa1ad57ed5fe57e5ae712484be6c35aa775c9e861299b355f6cd3287a550754197da1369be95f6daa612a9ae518dea9e18d9ca15efd7da13397bd5f0c63a5f0584f6b39d721269d4d606c4ce606518f4639d555fec4ce7675567559865e1989ca1559dce219b9da553fcc2e30ca35212154db1839fc5533df1a18e9f05530c40686754b301ea18d52be5c268f546b187861a3138032121545f17281d6068aa01515c5ca98d84c212f9bc5514c25a219544f1fa9565512cbcaa2f46d71b38cd21b5534f399824a4d386dd511cb96a93534f72f919a0bc534329a8e150acc0a206181820aca23e52b522f33b949d1f9d36238e9355096c5fa09688521f985ca17c9446210922e9af93420c2a81a5308e42098534317e87e617285f2511825a214884248ba6be4d0a81a4d5534317e87e6391936148bd22e91691fa8d182623478d1a4d2810a1c997f948bc7a60bea45a48ba346054826248e8f96299a53e4d087ea4d9533f980a45a08650e7058a0f91f9c25a1f98842aaf47e74cf8ade096890a1fd87e617e94b251994e65358a5e2ec826239590e54cfc5fa38f8261383d05e38352330b68261423cba22e1a9611b5c39a0e78e66a29425b533885e51185f217e908e13f84e286f92320af985650ea1be096934e4cf86d651287be1839fa21959f91512c30a517534f2ff91f6098aa8e0b686d74d39ed5096c08214a8c2a86f86ce096839e09386d68fda6be47da32d50ec082a488c3214a5233533908e217a5ae8d382a20af808285c508f17e85f251194ce5148262423944e50e8ee248c543b51a945650e52334cfa34e1ef92320c4945d423d44a3b8933e1f2908d514d4ce217944617c85fa53f8262514944e759878a5365453511885e17e9d6617c85ca0988e9a3b98bfe1e294524d882fa61382da8dc94b228b8a7a94f949d759dfd61979da9613c78a49354ff0988e3e5398ee253594da513830a4d854db51986f676486667f554cf511879e21b544f96b824a0bc8f128f48329511c86253fa602536885617c85fa916a64261394461f394ce39194e5511d44e5148e3a511544b512a6d1613e87e2e0a8c9515c7c6515546b1f387be51a54ff536884a21885f217e933e53f87528d382627c9830a76654ff1cfa6be896984e2e9a225536c5fa536873e53fa2a69af54ff17e85f2218884a536873e8a9a6020989f22156a87e2e08c1630694fe8b39d654d9e8ae4d954db212886217e9e82536875288f8b868b954db2129e828d39e82212886217c85fa1728adea469f8e4cf94da494913a368a08a963a099536c31251794da52a94d6368a14e7e6cad28df5f8f8ad9e8317e9e827e391fa423a0fd7a0c5fa1d48262212886217ca45a4cf81520c29e817e3c2521d45f237e39f220be922d7e3e6be8d18d1a347a0917c8e6be0be81524949c66950a2ce86a534348c82fa4d05d9b1ef9341759cd1a8249c660548d1d0facb9e3b18a290f5c3d60f783ea75943d77c883d67665f2b3ba8c197c9d45e5358f8e4d65e835178f964d65b2f3fd90a1673c7469898281541d5e675a9e821299b2d4ecc7b21ea93b11cbc6ea541472b9c2872a0c482fa4f3472b0c3a7091a0d9cea3a463f18f86821ef87ca4e946ff1bf872e1ca5f1f4e084b61369d311cac72a1be92b17a4de92197863a7545f0b18e9b117a4dd561929efd79fdf0a18e9f1d79dc24a1fea41979cd1f6855a8091c3c59e0288a0e1c35e6f31f8066225470f04981811bfc6fe48d872e49246ff1bf945a1c3947d1bfc6fe1cb9461798ca0e2a05e1731d83e664f5dff34b854611a57cb12984ae5f25d8730aa72975bc11a0ed84a656a5d0b2fd8bf23755d072f486d1732cbd28ca46a31a88b15706cc9a10a8d116c8dbb606d9a3d689c01e374a5c6372596732885063194b2b948a52e2c78b2a4c94e8b3a18e8a898a5c9604c7be4e5580f412a92254a580780d98067ed580b0cc833616d58071dc9ecd18ddda618d9d89600ca56846a315411d046659510b1fa910a15657ffa738bdd5fec0d267a57f71cea0ed5facc9689b57d71bc9649442c73e559910a88e887607991c60a057b72cc8b1e5c957a305685da70750474119e3d5dbcb4e85e574338fa569529e97a36350470f99d0d40fca728ca4f1b359a77e9dc4c6f165a8f10dbcb922a58b7a900a1a224d89d90d5c59a13ba6290a3ccd216983a5096c4029bc40535f597b670695025f597b6706807a01497f62e48a9e2a58aa22de980a09698065db828e6c8842e5e886122aa980e27789a252983c219397ea5fe8692188428f5ff967218e97f9096ca965f597b68689c1a24ea4025d68b92))) (q (q (ReplayFast.packedGroup 6 0x5079f8e50893ee4878a5e8158a8693a8b4256c93961769f4a83ace165abccf209655b321a85f29228dc61b99f4a392a2b281b4d3736b81da21c8d35508cd8e54fa0693d1d6223e396e934dcd360b6a4e934dc2fa4bd4873980a3469138aee21ca06a363a88e34d9422a258ca23d15423363a88ea259421526ca865b58a4e81553932a396ae299a05536bc72a9808dae0c1830e4dcd226488923338e921936bc72a9808dae8d1a87648c4daf498a6028d1a87681182da36b52630be92c148ce2fa8114f3f4f08d664f547bb8c796fd076c1da1ee9f4a2f3a3463068f3ea23a06237ba06e79881aa7164f3f8d1a06a498a06a7d28dfa379a06281b8cba3428c9a14747bb07693729808bce8d1a876306a2f28118aee2bc8f3e81a8d8e5f3a872a3fa88e12387ba6e19dc27b3811a3d183aa17b834620595b23d2a03681ba19a152a6dd3d1e0620428d1e7a292313cfcbce8bc8af22bba6028d1a8768118c1a4988f3e1eecf4652685ee205a0361f493c21ee9391526d886622a0ea508d48a8185373076887281a93727d28d8e980a8968d1a876a23810a8189a0e347948aaa583f20b694994dccd8e980a896a1c825a8d1a88e0429e8921cc872498d2621cc9eca35b82fa4fd52633598d6a49882fa4dc4873980a8968d1a876346a0468188f3e52241db1ca81da508a2ce7d2887221ea38e1f8a5068a590ba4318ffe3d0a3a28e9c1aa54263a3507a3164fb638f206873a179a6bd8b3d7ce36385f2a1c95b281b8da2ab741db1caa06a076953d349c6b234941db50881da7d285f2ab78da281b9b860718192815a2ce71663837fb9dc2ab883de4719a0d076c1da06a8de6815a327716a58e81b5f8f35993ed54fd53e7e396ed54fcd6a359953d8c7c7d24fd630b47d89c6365620b30ca2098c1cd4e3a362fb9c693c1801db4e76384a67a85faf6d39d8e1369fe55fec3be74955cf36795cd50dc4be5fe4e6b39a94357b2cd6a35b92fd76fce4692b933151bdac61929b4540fddba18c9fad3a7ddbe6e084a67b24b4f14a851d2afcb4e2af4be71f7a0052cecbca140903d27dc0d2033946d244c7ce7c8455f174855d236ccee2ce8a663938e9e27d88da2628fd206889112d9ce4e3678be62368b652f9ce4e2f98cee27d88da90f62f73918e425cf62ef3728a0e16c5f1721388527c55f332189f318b8e69692d62db1369f858b5c5d657062bf393a4968afa2f929fca96a3b8a7e2c562cb28f898b33b8989417e5ea1154e132938cee1dd498b3678e124178fea8938989381cbfa38162ab3a0a2a954ec27254e471720787154d3c8024d346ff20786fd8b1c8623be557f31c957d785c0567855e6f2689e6d8b0c0b6a8c54f700894f58adc5868b362af5f7a83d24bcb5a24b62ab1f1a7c154ec27654e527b1ed92790cfc0ca0cf5b2f6cba3158a8c19664549ef05389ed5fad7ea823629384b91f589fc80636d6263574939a0569401897df520659c6539dcbf239a8e753a2e27a3b74db73a28db5891c7ae480624335b8d661cc623f299a9bd350e15a350623b89da0fd889ca96a5fa1cd87ecd7a91a61cb8728d85383ca4e36789ae38361eb29ca375875c172a5340c32c58cda03061d329c8dd5871cbca14689de2768a7a86861bb05da9d186dc7fa90a61b3324a0e1865cd7e9b2618b35b8d6a5bd61632f2903d03dc0f6114448312080120d4496f2018eae96b801e25b4eaf2018eae05d8b120bc615713da855848db067d2611b3be8ed983ecc4283e60ff371801e89860fb3138dd183be45605b804582de1de30060a329989f63f48b42034a2d51ddc8da1dd5cbf200824a3998bf629e952672f82f22e68ba6874a2263028b15801ccf28b85fc335987d97e4db3669f81b26ed5f8f35b87317c9e8222a14e9f3678e9d1ddc5da1dd5f23299a8d55ffcbb639f878a5ff4b9f2e08b9e274551755586f65455f1f04299f55b8cd7a11c85155b7c7d20a78e821e2a7c12dad6de38f96e12d9cb6a2d9522f48b94dd79cde727c79db61379ac17c7c4d61369b7979cdbba77a84d28164f930ee99612d9cb668f5434b1aa83492f1cbc62d197ea79c47db39e8e5608a87da89190ba42f8ffe3e48e96a82a4ed4dacb46a5f9e71284c0ba2bd8baa284936952ec33a0cb94b97c6c3ba78a5e8b6839dc20f9a0617a0c79aa075e6b12d99ed6bcdcba1939efd1c5d4721c5871249253837c79eae4e084a676759d351ca0d543bd0ee6bc84a26745af36bc9db1760c63a1979d5175add6a7e7865e7625d536aa9d521339d81766cc328a85d6b18e864a7695d5b983a609751c63a4db5d2b2df8b8604d5b076c19ece1319b0d6c1c49a1259b856bcd0ee1259d61674debe1249f3962ae84a62aa52a7d258ab944849675c563b756963a62a84961329d4562add6a12c9d2958edd5a95484d662a561b58699d212e84c66b3561b6e19dc212f9f4938ad61a38a9af212696396bcce2a7b184c66c14e2b13284ce1279af1317cc5e39780461858e2975dcc4239aa801) (ReplayFast.packedGroup 6 0x5769052076898e10394320f89fee6e1840a4a28f22866854e11a9c5a148854a1b1a7010c7c1da2639e160c78f55227ddc207ea06231d91ca81b90529a89c5a2279e460eea6da3d88f4e9a79b85227d03a41441fb77091ca81b9052076898e07e9ece34b889e5ac9b8610291aa4a2489f414a06e076898e87d9c5a1538f7a0c7cf2a4e441fb4729dc25768d3e89c400b3f1831e21f889e0028aa607781fa6a89ce9576d1ca81b9052076898e12384ea6e19ece1028d2e4a28f263c88f52866846a15396b21529c5a80da1f68188c769a783aa0f8a1c27fb55631369b85472e06e81a91ca377a0614e4db864a2c06268d51cb414a06e81a93926838442378944281551a31109441440c48e55850536e181c27d24f1786fa045364c48e8634d4f0288105336c9524a24c531699a25296c1060288d4d1b1c69e80d46af1ab8b15076d1ca1b1a0463148c9e508893a99ca05681881da3368f15076c6c68118c523279b8677081da12384a63649ecd076c6c6811942299ca062472893a8158c527268bd601f88820768a5a3c5ce027d24a5b31d9b86018840a2968f263d4993e0ee9e460cc80aa8a74a5b2968149314c6c681191ca81a942224ea6723c5a055266c48e84b46c747294221b19b867d28c52254a0620768bfe2664c537d29b86072a0551b1c6c65088c5281a8f2f3288cdb13f9101314c6c650891ca23d9b863148cda81589528188f2e3f2c48e9874f2f31f81da2ff889637781168c94cdb336848e12d91027b38c2e647819a7164cdb31f8896378811a045a06e7b39c5a308c4e295e46c75089b8647281da2ff86c67d281ca8158952818899b0658dee8c946c76e191ca5088f2e81a9dc21b184a6a3f9ecd1b1db8647294223cba06a1029dc232388f60768bfe225899a8158952253a062a3f9ece308a06e468988662280a21b183aa0f883ba7fb9e4649585760e586aa33646c734b988662283463d2a1de866800611a9e46148854a10392569c0a0361b18cd9308e58e4719c5a79183ba3088f4a0d1489701990522254f2f770806623d8c5279b84da3f28f2e052811a0459ece71695da071a055576c9521c3a062377a06d573c0820af5423683939306d9b854cbc48ea13528b32e84368c4527b2dfa969472c1da2ff8a8e29aa055431c48e363440b04681161029ecd3c5cdf68184e7706fa055353c1927164c5326789a28158be324ea045294da0e7709e8a0ed8c928389e451bfc67e8d6460b5cd920d14de9920af440b9a89c590e9ca0e90b428f1238609076c1da0a8a3ce0a3432b353aa750a3c28e43142ef11b9d290a3c1da0bbaab20caa0560e982ee0a3853617a9f4a181a1460c391390e9d39229495b90bbc3a60a3832a815853610281768ff82ed14dca5e599432b0a383a60ca853605da3feaac82ef0a882ee4a287a6a66830e4ab932e8a1a29514dc1768ffaab258292ce3e696990cac3a60a382a2102824a0ca82e6314a58e81b8da25a6830e4cb432b0a383a6102824a2a398868d3a3fe4708b5a058a58e851a31a39d86060ca86a614d8832565440b203a03649e949a1f395950e9c3a60a3840a815913a724830e599440b0a382a22f883a688c8a8e4688162963840a05b91c9102e06e31486fe17a9f4a4a2a99a7fb843e102a0625ac8dde3c5a0694a2c30e4c951cb45a916e5a4969638ea17e5a151a37168e070649b85314d5960c392890e9c28e0a88be247082329158c520e99c91314d66646791a28b593924269f4a2d691ca18143a708ca4568d3880247082a2892a3fe2f8828e6218a8e9638b5a8c68e620e98e0614dde4681ba3fe5ac85360cdaa767d28c52181909a4724e0757a95ee38e95d928eca3a36895cd28ed71636995f10a3d0c60a3a0560719b850a3e28a0a88a3a381a2a6508828e80d85331f396450a3c90a368a06e2839c5a0b982460a39e4615085327b39f4a98c84e2212a38209654235aa949a7d2a03621294227fb56471f19579526d6461ef95f1381ce06431ca868158a5e5264e078d387ee08c91c29158e0646791a2431909a4e49f4a2d6884a0a24e073819c93297a055381c23291591c28d387ee0a88ea68ff95822a3a58e2d6a06e3818da247996aa4269f4a0a291ca7245737a6392e9588d622054a6fd588d3c6056938d1bfc6fe1d59fed570d2c20b692d156cd27e0b6928d542c4a66e154234cb86f2591510b4719e45431c5da5704f474c997363e6963d3cdcd3e1aca20e1224d378568ba9076c1da34d8f36916941e508941aa0e820e38e94093d0c5ca83a4f3734d81da3d0a45a4428f460b6973258fa3161f0909680d8f361fc950a05495e93d1d10a3d196ed3d0cd36076a45a5088f420b697365cc87d28c58d66425a06a893a2ce902887a1cf963d3d0d6f24e496eaa0c87d2431a0363d095b2206873e8519fee1c894a956cc7e217c96228e99f4934dc1da34da45a4e5d41e36bce3e5064d37076a45a21c82da83748730c19665076c1da36b8d3621ca3a242890a6405906a)) (q (ReplayFast.packedGroup 6 0x1a8c6a61a8477739093211a1c81e3ba87761a149ef39096351a1c77a0c38bfe83a821f8c892b639492fe1c68bce17a8a5e92ba5961ea883a3ed8b463e98fae3fe8f8a3fd86864bb821e2b6a7aa84589ee4c360eb4bf82da489477783a8bca8428b4679b82a28c38d96aae82c228b82160c390fa4bb930e25b8cee1dd9291842c30e92b60eb2078ee9838e98a4f55b1766881b66c560470c3921980fcbc22da602f06c81ca62c5f8f06f9a5d570d5c24825e6b6319e6a6605e8b38e932179bc30e9e95e472f3a0da2bc8c1178fcbce8de8c11785c30e0c191f976dc30e0c19221288ca222895d2b64298ee0ee98e9288ca222ba8b7e3045c9b03380d64ba5c936f6818e6af5c0370081d271e5c03069818e6ec51c74719afe0699a59471c18e06f9c051abd1c672446ab1aa86ad6f5dc021299bd564dd936632557f016957d314ccd20cc8dc6314588772681c66214eab371801e0cd8ea9736cbf63b19531733cca236041eb07a8619726db7606d9a01724e04a680890280e593766184a664d5c6b6b59b7a63294f26dc5c5b7b084a676d5b6f01e852968dc49a6dd5a0f2f6a02d681c0228e557cb01497ca5e059ff76d9b7a1299ec1647ddaa7ad84a66db46c701d86c5294c07a02a8a527338105031cb12031537b228818907ed37a07e819e707588b23d8a8d420c0a642050474119a6606798c94e4cd52375a22a95e9391621c1d263258672e0a3c15cdcb86909571717c85f614d56ab661964768295f312d98c9576cbda53de7f2376543379083b27f954237a89fe612a9d8d4e4ccce287537729995b94a2d28a8eb9e294a2d28a0ed9cda763528b64d83b2676510b2f6a9513d5cf564429fe20ec9db5471d1c680f890667f51cb0468895471c8fa23f9a05442d10a3d551ab51c87161c792d1466c19e06ba215442c3ca0ee9d8d411c19206d98fd3dccf7241150531369b6d40eea523b34f733dc83ba0f399353ded5864e74f7376d9a060ed9e3d3d5de3e74383e278a4f178139db21369b753aac59a36d4e778908b69381ca6e342447f123847d345d4f61224d1384b9855336c59a54c4c232fe9c692f8e38a84542f78e282f5296d47a0c2934501bcfc601b4a5301ea7391b6d0761b648cf87a8aea994435b04982e305f82e20d6489f2be8b963b346c78cb80fd17fc7fea194543900893641f448306e9b7d0e9cbce91682be0b2a6020d1c2a6086431f916a34604242e302c817d001e19a00141fb0739375076c8f62a0407323d88cd013c8f6345400b414800a0138f2e508404f07e905200281da770804e0ea807268391c679183ba9e5a061045c4a64a240737708d3203283b67a28a527918cba87da10a919404f770800a07e9052076898e0139a0e01c9ece6e18062129928a3c98f5264f834631da0468188442251a26901cc00a07e80724144113129928a95b834501cc4ea15ba855013c04e81581be6e1404f0329dc200281da26389c68119b86323804e7b384a64a2a56e9aa404f0029b86414a6a20c79c59002e06a002a06204481fa414804e68391c6791807201e83a60ea81da81a9b8626382b20b89c5a7b3811615084b69c38f7a3ca8e1e0198be229643a701c905207ea06a002a0626e1804e68391c67918cb204491c679184260ac9c5a0b89ece0e7cd2a12d8f710b8c4e215b85fd0acc586283a2b661986061fd82b1013e06a002a062013811337da055013c39e7919b86044905207e81da81a800a8189b860138072263988662285868ad98663089ece3878f263c38fc6300903614fa04680d89b627082e23b18ba90e7d05207e9b8601c83fa46681130639c5901cc00a81881fa4149dc201c9e8a0ee910901cc1da41481fa81a9b8601884da263a3aa3d58f2a4a2814a7b3811215b8dd9002e06a07e90520768cba6e180720029c1a227905207e83aa32684827b38cba70688f6076898e0138e1e3c98fc679b8f15002c0720ea81da4149b8681a898e77084da0029ece146811a4a28f22866a70e14885fd002c39e791807277083b668381da41481fa6e1806281a84da8e083aa32e898e15ba13a0e99c5a842809e0458d120528c963c9800a81143a715ba13a25ea22a02883a6049860605ea3ca2764073076905207e9b8632ea06a01c9dc2326842a70684827b386c6227da0e336894627546c7076898e01386c63c98e1d120c4e215b8d4a12046c723d8fc679b81be81189368154073076905207e9b8632ea06a26384da018a3aa3d58f2a4a2814a7b3811615ba13a7168a0e732a05627581be9a19a0d002c072002439f07e8cba414857a104839e0088d0e3268dda14685fd07ed052076898e47281fa3cb9a0e1b1a0622279e466e1818e716a6a25ac94f281189c639d489f41491ca07e8f2e68384fe0fe9b860639c5a15d85fd1b1d0524728eaa07ed1ca4149dc207e8e06716a6a2993454b04ba4a50c7c18e68341fb77081da26381fa8188c762279ece0c79e460ee9b86102d28a95ba69d0c7d1ca0c79a0e81b8d2e) (ReplayFast.packedGroup 6 0x50385e235a87d238341034248a9604281028f880a65fa42df2f08aae2ee90022db90a23a5418b838969d043c18a04386860b7997a1c9a8891f1c2fa4f542df062810e1a1997a3ba89b64b4a3220be8349062c79e3b8885e211810e27d89b20b781891eed22a0b693010b7c7261b98bfe1f188f60b789ee1eea9ae0d6a0e91eecfa28d3a22a5218d6e1ee49ef23d92720b747c71b98ae61f18fa2a6c86f627b4ae72ffa9ae0d68ae67b2a2292b9e99647f47c72f3877a1f18b3a2b947c71b9a9b238e8b6a4989515062c9f626c879e217818a23d82de862a229062c10e1b988462178ee21e789f626c818a2f1a9ae93482fa4fc8d664df93a617899b9062cbce461909e23da7aa0b787c68d3927206296f549ccd6a88a5263359a229461e9ae0d692fa4cca5aa3ea8d667d3509f2f3909e2cea4b9427e34e42796f61cc818b35b8189427e34e521818a35a955927dc79e3b8885e211810e27d87262119186a6b810e2178ee21e789f6934810e211885e3b8879e27d9186a6b925a2d1a30e0be937e4e9909d496ce46933518704388462178ee21e789f61c9810e211885e3b8879e27da30e2f1d7d62f186f22d1961e54680d2427c5e235a99aa66e4bc71bca56927dc6e627da30e1de8bc62d1aaba3eba9ae406d01a427933a4bba2324c3509f38f901b4cd92664cc930a3eaa5aa4274faf1f18fa21bd92ba4a792a639e88d91f1d33649993324ac930a96a87c64274bc78c38ae6a6ba4ba9268bc64ce92eea4e92252f1e49a391921a4c8a93a4b846df2fbaaba9e88ae22ba8aee2bca88685286de3508cd216a8dcd2b9e4ba2f18fa22b986f6299929d3e8c6f64ad4bc71bd92a92b9c6f64ae925a4a78cee49c49f78c38bce2fb8b568d3a9b20a0a3f60a4aaba0ad820a2bf89f626082e215449f72eaa926234a1ca27749b7a7da0d5117e2964a6435b2d5a4350d2c7264f4418b6cba22a556410f04391868c8821206286860d296121d3860e432a1ee0d6434b04391868c882a2084818a2f386862fb874e5e48b460d2a226432a1ee3eb8d66580860e0d6d9c606d9b390d2c10e1a1818a46182128c8874e5e48d962d1a77a0a88bce2fba30e2b9a80a47da1ee26d95c63ad834a38f965a58380d218399c50d2d2d243692c64afa29a842410f461821206286869fd9186084868606289f61d3875a1e88bce1de91ce0d2810e17b901a2d18d9628b82fa4f493c23cf938e117950e9ea93c5043ce662f38bee154901a2a58b462cea7aa04381860d682e26fe83764984b3b36585524da8bc67988fa10d2e30e1a1818a461821247389f61d687a20d28b3a17b82fa4f493be4f18e124e3434b8c382121d38e662f38bee154901a2a58b46aae834a0b8835a06182aa498c12a1ff8baa3ac85b5406c2fa58549f7461821206286862ff901a5a792d627da0e1406d1860628686084935e58d901a4988fad4d7c686062918608491ce27de30e06286861e896364d7901a2ce818617b858634689f667b99ea37799f1473ce3e4b4426f09b9c31427cd6a383455342796c2154509f07381aa07098b13e8e26a473909e3778fa189ac1ce070a6ae37e98dd892c7d21f3938d890e18612189de30ba42188cce82236622b17891cd878cc2e97459ab2f38beea02a30a0ada225521d9aa07081ce633534752193456c7db1e63381926405b1f06d819e69a59ab6c781b666a5b2f68781b66e4561739193c91f6cbc21f6535f585935d58ddb1607081ce631561706d819e698526335992623cf55774d182fa48d535f631819263e45df177a716585527335a8bbea71a1e2a81525307098c5461c18a3ba45df1f49271062c846217885a3b8879e6cba29206285de8a9a80a4948216461936e49bce3e1cc525396b861a8a49e921798261177c79e6cb818a8a495764d7963688a926e177925158dc79e55d9b2e8a4818a4d7963688ace3e1cc85de870c2fa4d856371e795766cba292062935e58d8e3e85f535f4d7a1c1062e292365818a47d535f0be937e177935d870cfaa58d5b2f55d9b2d85fc7d24894fab3ea92216cbc79e870a2a685f8e3e6cb617f87a973e85f964987ace465d0931a3e69729870e1c295c9389870e562935618f0be933185fc7c658d55770a0820e2d58ad68d3879e6cb8e3e55d5b2f1cc85e26c555776cb973e509964a55d87316cbce4650396325b79729117d3be6cb93c1062c45e11289363318189842ce1249d563789581ce677555b4df87d255a53a703493e549cc7c64e94fab1f493351cbe3161ea8fa91a1c686207997a1cb830e434ddbe38f93191cbcd9e0a8881e3ba952665e8bce55682c287b8ae68c3874e2fb8d9608591f626d95c63ad830e1cb92b243492a64a7896e3849271556c6862078d9e3ba997a0a89526a9587a21d38bce8e4a1ee0c38e521a18d6617a8fae55685067a44faf67b81b66d84e5338f92f9367c81e65e868638f9db52b9c97a29caaba9e89f2a3ac8ae52b6cd9e293a74d1a1c68620799791a1c30e1a19331))))) (q (q (q (ReplayFast.packedGroup 6 0x4efd306487830a4eece3e48953af4c1a6414e9da4a21899b54dbcbce8c3a3469ea93f23b8940285994294d7e4e64c953230c29b3d4c1c79ea0687461e793062f38212916884e218936a4d793225d096494c8c60e4c894de93c85e67c1536b87ba58a186535f92c8e3e4e2822a390a4be5cb53074ab93054c8e51e4e2530758ba5a14b8ce465c752af0c29389487d32a48792ae3e393254b7d2de4eb87ca55e52df1f098114afdfc61da9ed94a1e85e18752732e88b8627443af0eb9272aa697f91eec7ba4cd52837d49a2206e9b990ebd27265483ae65f5273670aa9a75c5263271851d497d41e39194090e6d32648782da4bd43970e68396310862948cc2fa50751ff96eaa1a0208509473c30a48951ab0c292291f6d3324be8d661f6403b00e9545461c23a2fd8e66030944d39ace6a9b9470b33c870a8054fef3fb9fed42dc5e6176943d157c55e85350a382287627bb509f01ea945424cdde7db508f1ac8ba9406caee85e50072a59d05298ca4629892dd3a2c37e1648e89400c59a7364ffb0ea91a926dea5626d4543150a1a50e0c24e0e04fef2119f153f8c1023be4fb7040aa1d3ebc5fea924fa304082bd3e5c5ca760421f087a1c53e1c7425794d4359c8d41317cc5a3174a132c08a113e0c4fe4234f0705d801e9054e97952a8e653b4e5b1f5a2bd157cf821574e533cd8509384c3024ed4e0f8c18ba9367d45698da2da6cd4c1b6a99ae66134bc71eda2492efdb0e1369d4d1f1cbbe1f1801d2dccbda1b4a35d2abc3164894a43200953527bc1021ca49ab2f08b71155cf0615548936a387311f1cdc617f455b6cd855a7e145cf8a898e5156c9a27d844630ee997d040c102980810291687c61568462087879e459a55a05188924c685ce93348930519dbe26285cf040a44e2bca3462f3a2a600ba0da990884224285ce6c5825e63047c71568462040a45a08796f604093325c98bce8d1879e07f8c1a5b387322ab8a2e22481464018fe286289a9156c10291684623908e3e040a44e2bc879e1cca4da8a9a0da27b87a624285ce8954463040a45a040a602118821e156966a5a281028d1965a22492d20348bce0be93d20a8802e4979a2d156c102980989e118c4620c381029138b4692e44630c38559087c1022f2a2e62f281020878c1a29ca44e2bca6021e7a1021f18bc6118a4c6156c102980a4ad118e2824bb92264c393321cc81563e592b61568d9a2908fee3fe8fd23e1a2de118924e5fd92912f1e282040a602262c2fa4e247c72f281020878c1a29ca44e2bc879e84087c6406879e8a982a20ba8fae1e9890a176a2551f1cbca0408c1a29ca60284082fa1f190b638f89892dbce46505498b501942e82893e91f1c102087a44e2bca2a60a88b6e0baaaa6210890a17699c20979f2d087c7c626292d24b5821ea28498b1f1898a2f19db61f1898a2f1a7a60c18bc638e821e4864bc7040a10286aa44e0a89cbe29c8af22d182ea8458d9e1e988060538bc617a877a383928e3698a423fe8fb6a958839383ce124a48e3a4a14d9f4bb89af4ba8e3a4b8498b1f1810226b898a0c19222489921629c907e48c498b17a81028408a4e367830648a898a4884d9f0c1920d26bc7c6040a1aa91382a229c8af22d182ea26b8bc74c2930e38e930526bc77a1e985ea26b883a1c6a4b926bc7a63e989ae4ce9e8a4cd4bbf1ff8db527dd3d239093c91f1c1029138b460c39791065c1960729c7d177d3ba177421f040a601043ca6668f4103043810208789f6084818b47392d5043c2fa062821e0408bbe1f18bce043825200b92823654bbf062821e0408e3e3964bbb2efa03d1f1ce3e4f4418b08781021f182522f3810e2ff969e062802e2d48c1224e8e4247d968d1f1c10e0948b6e08781021f14b6f2f3a30e00b4b679f6a6d61b6472f83a9331087cd9e27d82122f3810e00ba30e084a322a95877a17a830e0878e5238f872e4ac421f084821e4cc4b3b11ba7dd2b9e72216f49f70408ee91f4c0a602ba1510a7dbea4db402f0a8829e00b9e190a7c2a27869a06003802a0288be1040c79e3b8885a21788460a781025cf87321f4933a1c985e20be942e8a9a0da59381ea91f47d39eba2f65cb410338f829e1e78ee2216885e04387d239181025ca47d39eba2f65ca468701da4f50a7c79e216885e04386860a787d2040a5768a9a4ae3e6a4b127bc7263e847d34cc8f9a592a2a6934429f1a188462ffa34e0a787d227ba7ae2da82da50449ef8dc8a2e2d5a30e9ebaaba5b18b665c247d3390829f211a34e1e786861cc885a217810e1de942617887d20a7a2568aa964a9e2823a080a8c272a865e757468738f8846217885a1a1879e04389f626c8e46040931a27b8f9a8a99631040cbce2fb8b46365a2924a0810127bd5565038d6a1f489ed27dcbce2fba30e27d8e462b98b468a481012b9d25a4c649f72f382a283680a6786468738f879e1a189b29eba55a8d38d6a27b87d24e249ef1789f4d1a1e34e2d5aaba391a7ae5c19556) (ReplayFast.packedGroup 6 0xd7801e1e7831e45192b2aa1823608397410c7c35e0078bfe0c7855e9eb8e3a2da82da4ea42379a482362eb455f48182da4a8431f0d7801e0c7879e2f3a7f28c382be1578e3a17485f208282164aa45f31e785f2a388e7a92982a68c38bce9fc8612435929e01188da87592a5184c79e8c382262d5a7ae28c8611174c2262068ea624285fa33c8d1a9519b8e06d8192686a8f6718455f0d7801e0c7886a4ae431f1e78212a9a8ee24aca346173a8960c7929e33c8d1a932401f0d78bce1e7a252007421f4c0929654b9311007c21e007835e1578ee20be85d1087c01e1e7835e2f3a7f2089821e47a91ee4ccaa862d5a3722b798d228ba7ae5bd80ca5c9870a997823642f96ce9a494de33d81f63f3470b4268bad087c01e0879162489421f0d78bfe0b6a5b2007835e2ff821e1cb82125bf421f007835e0878ade4ce470703399ea19ec2fa347401f0d7801e1578ee238f8679157c2521e782268d1855d19ecf9a937455f1c185cd007c35e265870a2ff801e1ee8e3e1f69221007c35e265870a1e78bce9fc82262fbaa862d5a7ae8dc8a2e38f801e2a0898a07d820230d861a1e78bbaaa18226412832e3958046634823642f88ee02880aa14a826230a8c3215786ee39b85f25e585a206a8679395d1a67f0911930dd6fa5ca96d2359878a0b7498b9a482362eb911a5b791f1007cbce9eaa65e007898a2ebe58252ea129157ce46577855e503498b080909a186832e54a470b089879e084aa6a3b8a346173a8960c7a876346870a7268989265c35e0878ade1e789964cd8f8e48a4adf21a835d184c2be083a4a60a9861a2e8861121acb56aae801e1e7a4a60a9861a0af820eaa18ba28c3822621a85f2184e9c2a3888d284a985642f861254a486b0898ea617e8f81087c79e9298ba62e88b9a2f38226a9a886a3b88fb63a9a44e2bb8ece400821e13f9049265e4a60a6878a8aa490b08994511c1c3aa1c180ce7c745cf089825a21e41a3a4d85ce06881ba69f47770c294111b1de3a65f83de749435f1e7835e2f5a2521b1835e2f5879e89487751fdc226a5547771dd941626587760be921d1ddc3120c289964ee46c7265a4e90d7c9961e782261b18c3617c85fa0968ee621b87a62068ade2428bae1fda66a92c83120d7877530dc6c61e782263b988792ebd7223d147f787a8bad1b1c9961e782261b1886e1fd8c365c8935d30dc79e08986c6473886d1b1cc36265879e0af822621486c696b821a02090491b1cc3621485fa265879e0af86c609685f208992ae4b791866d481b66774c371e7822649649971e7822626585fa21e8c364db8ee52ebcbae5ed973e59296f6395a82d30dc79ea064997aa1879e089935617c93a63b9886e20691b62b797ee8ff82329c0904a0cba1be13f84e214a82be30d95d608096b283b8a8656d89962da93ae5bb8e3a5ba53af1e296d94e9e7ae4dbd31aa85936b9eb92ad3e0cf8241253571e78226219887a4d587f23b953571e78226219aa869eb925a206a3fea9f904a14a8c2e122aa71496d25a4c6d722968525b21991cf1fd92ad2d3cbda929a7f2a868ba21228d3ea708b4d461c7221bb963d434d42e4fa939e7c89425349cd26122504b54aa1ee41250bf038a3d921ac2263b88869418d5ee5ce8ee633c8da2805aab6808453314c9499396c3b2654455f054855d1f5ddf280583de692468b2f28c110d7c35e85387d6396868a42f455f1f58da21574fab513a65e2d6a6e251191853a9c102219887a3b888192ebcbb22eb8b69262d2fa4c692ea33d9a291d4c75248985d24ed47530c2a8d9174cf9a50b422726285d20898ade1e787523a994de96997313a9c79e0898ade17487528a98faa1d197ee53147530a8a2a60ea87528d397ee3a987a6213800a1e2964a5bd97325cf8bb229597b660545d308985d238fa2a61e78faa1d197ee39094c9174c2260eaa2a61d4a34e5fb95828ff884e21287ee9c085d2787835e92c498b089898a1e782268a98fab973a641262d0628d34227089873e262a4d626282261ce8262473898a089879e1cf8faa496878a98088621cf873a0be80ce179936e04299a53eac5e61e290d2a9aa6023ea884e7cc51cf26282261cfa4e9279d41e0b696ed262c2264738e3e4d5873a87091ce262a602218aa6a0898e3e4d58b421ce873e1b980ce0be942e33c85e6279940668ea341262c2264738e3e26293571ce873e49385e633c8bfe83aa30e4bb810a34680d64e953073919355473d30638f91cd4c1ce3e089873e3fd52333fd91cf0c492313fdd1ce4ca422b0c482fa4974227089930694682264eb930608a8ff6934aa6a4da8f9a50a536b980884e2f5879e4daa51d3fdea6a4cc92225b7933508ac2264c1a4e9089d3ae4c186e608993bea9a8d9628b822a3e7c2fa3e7422b2d18bfe2f592064ae82daa0c92a242fa30e3fd929d089d3ae4efaa6a08a82260be8e3e92f942d08ad3064ee93aea9a930608a8f8ea3453bf50093be505ce3e50753bf0be93bd500c312)) (q (ReplayFast.packedGroup 5 0x36c2fa03642238ee8da21769f99036c30a030801e4c9aa664b840cf2f6a4a60af8b4e2e68b8e2e980860208e5261540c3007a2a603080ce279831208a8ff5033c0c21e782260888a8e0338ee621e85ce17e8cf2346937682b40cf03082222a3801e1e782261fa886624285fa33c8d1a08a810a033873680299ea03695b908ac01e8a9aa664ab9721088c0c2007879e089a2a60888ee61fd887a17387a617285fa33c822a08d8b421cda016a2ca01e39f8d668c093fa0c296f108dc39a44e8b328fc901e893a38646a422ba99972233c8b3229aa3f238e902a2da906a3599341088c01e1e782269c7a2a62fd8e661fa97de21985fa3ea80cea0e822a2f58b4a9fca77a10740cf1e7801e1fa822621980c28a9839a44e8b328fc902a41a8f42359830a48440c31e782260338222033801e1e782268a987ea219890a17e8d1a03082521cd810a1c140c3089801e030a2a608da2d23fd42371e7822600787ea21985ca9298ba63998ede366890a33c82be17ea71e1b5943a2e68bda2e395321468d5a382907240b80ce0308ba28a98b260d7aa8656f8a2e5c8a7561dd40c3033879e08980c2088cee621e85ce17e8cf2346aad1030c0ce1e7a4a62e98b8e2e68bda00782269c78e661fa88662428ede17e8cf254c8d1a157879e0af822600787ea21985ca9298ba63998ede366890a33c85fa9c786d650e8b9a2f68b8e54c851a3568e0a38e907240b80ce34697de2e8a7f2088a2d2085a15e3168c5e9e4a2ae41da6a60308a2e2c6a3f2a1b878a7f84223007a2a62c98236aa195be28ba3f25c840cf007879e089a71e8a980ce0888ee600e887a17385fa0c78ff61cd83124184223033879e0afa4a62e98b8e2e68bda00782269c78e661fa8222219890a3b785ca17e8cf236686d654c943a1468ab6356a7962ca8e0a41c902e0d7855f1cd9ff27f887627aa435f4ca931e29aa4c1033c79e007a2a60338ee61fd85ce1e98cf22ad835e2d0873639fa3020be8b6d0d7c226007879e033a71e8a9803a3b9887a17e8e3a08d831f1e7a4a60a98bda9fc8226aa1823a2d6a65e0a4909e4229529088c23a2d6953a0a440cf1e782be07da4a62e98b8e2e68bda00782269c7a2a639987ea219890a3b785ca17e8cf236686d654c8faa50e851a2ad8d5a38290723cc8e3a08d83121cd80ce088940908dd21a0c29315007c79e0d78bce8948236007a56608d801e3e74237007879e0d782260c7964a45392b6aa18236083a4b10c7c226) (ReplayFast.packedGroup 4 0x3b888521ee9a1a1f795b1087cbce2ffa3462d4a7aa3b88c120878a2e39e835e0b68be649f435f4a395d24c292fa1f7a2e10d6c79e0308bce9fc801e089a71e8a9a78a08ea45a084835a080885200e97de42680aaa3041f703385fa007879e08980c29c78bce8a9a30e9298ba6a1f80da04281f629c86de214a1a907dc1861e29045036c79e030a4a60a9a30e17e801e089835d033c01e1e78226030a71e2ffa2a621987ea03385ce036860a1eeaace15740db08980c2007879e9c7a2a621987ea00e8bce9fca78a036a90a08d40db007aa66030a37228ba78a08081f6089835a08eaa861e7a71e8a988661fa803a1e98bfe0368e4a1748e7e30d8bea430906a955a4920889489174c2da45945cf089879e007a2a6030a71e21987ea033803a2f38bfe9ea81860e6821e15782da4bc927e1e297a1157d28e08892f90e6c79e2f3a7f2089aa869e2a1469978202426a94630e833618b40cf00e8bce9fca30e033a8e20af823638f928e4ba878a05485da2999f3a7078a72061435faa1823a916835aa098852a30431f2f3a7f2033a8e208dcb5642f9099036c01e1e782265388b66a48943a2c840c303680c2007a2a693a822ba99a2a64e240db036830a0309731))) (q (ReplayFast.packedGroup 1 0x1e9922248a920e7c89201033c2fa03341f71fa8fb5033c01e1e78226030a71e2ffa2a603385fa09681f60d6821e346860a0428cf60359a4a) (ReplayFast.packedGroup 0 0x21f1e780c20afa30e089801e9c7a2a607d803a219831e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,7017952859361398823),(2,67205180),(7,50687149),(11,15145170186377),(14,34142510238),(18,14315832778760),(19,16042568011849),(20,55399466),(27,53303347733),(28,15695472822345),(36,30646816933),(47,2273100658525699920039),(48,58819245),(49,16996028190855),(51,25949436447),(54,14113443240601),(55,31321311876),(61,4186424630343977093),(64,115389),(66,26887663753),(67,17620139020808),(68,2678759704513037),(69,18427031603725),(97,27694546063),(98,25809682456),(101,17620140581389),(104,34405948552),(118,28105611337),(122,47802007),(123,14311925769224),(124,12252776573075),(125,17553716244663),(126,12942921240636),(132,66962073),(135,7226082804907032),(136,17078458927),(137,50688685),(138,25952072222),(139,4258306302629927437),(141,2078759987163003431562),(143,41756302),(149,28368253576),(150,25950509608),(152,44101672),(155,8315625535494192),(160,24736245896),(163,25816289325),(165,16999530716318),(167,3320853617833963565),(171,29980974143),(172,8423451100520073),(175,96404),(180,55933061),(182,16265550367),(183,1154870055825410652180),(184,2272956331818531495562),(185,21381065870),(186,25543128214),(187,15210537884811),(188,25543126158),(189,1792762621682010100868),(199,544986496682939517987271317),(202,33734350479),(207,4186670233060135433),(209,14589372738180),(210,6766265723272217),(211,15696548432516),(212,15691170269828),(213,16449640158885),(214,25950509721),(216,1921456566119264700936),(217,496790094862269765913604),(218,34271477401),(219,16249124653733),(220,10351222040579590),(224,6979104057921671),(229,12531015438503),(230,1064417654274344605538969),(231,1967161203803037197),(232,15829951401606),(233,34418817156),(235,9019316205850665),(245,4185826495331062281),(246,4186670920545378345),(250,8989291306385038),(258,1804116892665793037),(263,1163753587530411975191178),(278,63551667),(279,6888268157442359320),(280,4617535984146598408),(282,10492233332577802),(286,23399061130),(287,31452649005),(288,8316445585859081),(289,31452124810),(290,31452649098),(329,25682597543),(330,30645766788),(332,8952248146640959),(333,25278107813),(336,9023241145387685),(338,27564005003),(339,20493313791503),(340,46210184),(341,1783521939829726980239),(342,9023443404102192),(360,4439367835569164935),(375,17480564685887),(383,17626474049199),(390,47802002),(391,63532211),(392,32528492178),(393,63530642),(394,32528492167),(397,17616928852116),(399,13218612853823),(414,13766485398041),(416,4511848055746156715),(417,14592593963657),(418,30255718605),(424,4006810751191577271),(426,4006810751190003367),(427,4186672297880359484),(428,53304491),(433,4618171372372251174),(435,13081444705446),(436,8811239547181722),(438,1163494810061402775557252),(447,5299931857844981254),(448,4620002473168893997),(449,1097437019004304845984281),(451,16452051345033),(453,22588457529),(458,30115183768),(459,7188490017095704),(460,45152300),(468,8952248142475388),(473,13421535871513),(475,17620149510159),(494,4582845711426043928),(497,9024753371012770),(500,16935246172807),(501,4619861459183128617),(505,7470652993064990),(520,62246572),(521,2375007017424824913038),(524,17617467301953),(540,7895343916161055),(545,13420730565185),(546,14940766044831),(548,55662636),(549,1804118820301838858),(550,11406619797654020),(551,34426707155),(555,31854774933),(556,30794951373),(561,15696548434117),(562,14595962014340),(563,17624188952269),(564,15696547383940),(565,4511953607518947994),(572,13766487779977),(578,13288409750056),(580,17077408303),(585,108739),(587,2273154701307704062614),(600,15970888681608),(603,17546997218948),(609,16386830994574),(612,1951464305409727229342733),(614,51726893),(617,16449771231375),(618,4403692131612698),(619,7472851212079128),(620,31863177917),(621,25817591865),(629,31730014916),(632,14937676148390),(634,3176313734648058376),(635,25819430040),(636,17622442811593),(637,14594340323358),(638,16241447165967),(642,6766068979761182),(644,8811238062109839),(646,16383207118022),(647,14321487285390),(648,16385489084046),(649,16383207115918),(650,16383071587470),(653,3877438378762254),(654,8952251367874144),(656,34273574542),(658,7895344325378079),(660,2134605538298953550473),(662,7894516077461544),(664,7261744972210712),(671,1163772196933147022142599),(676,9023586226511952),(678,16455825729186),(683,5569592818958878),(685,55941833),(686,14872049166469),(687,29583815316),(688,29046966420),(689,29583837332),(691,25952075406),(692,196465),(693,14869359047304),(694,25305845898797),(697,2346959127673351001230),(706,3735818307338051204),(718,14248465210507),(719,17626459618958),(728,3447376895155448463),(730,28507678796),(732,2310156558147003964570),(743,33743280836),(751,9018903606090282),(753,13217534901823),(759,24205521631312),(760,6836922118378628),(768,20217631100425),(771,17622442815696),(772,30256771280),(773,34418833609),(774,17615853013037),(776,1163698193149439382459524),(777,7011619336587609122),(785,9023439911311405),(788,4620674488731786919),(791,8812816453143684),(793,30646815381),(795,25680762511),(800,10281332988987913),(811,23801450149),(815,17487962428086),(822,4512023977606610603),(830,25854794568233),(836,16245360515237),(837,8247255840151188),(838,61182120),(841,4006951485453448330),(845,4511883240118260915),(848,16455554414771),(849,7258858741051407),(851,13766481482372),(852,27291900075),(860,51035544109),(866,16317982808109),(867,62232748),(868,22591899693),(869,59091664),(871,17623907649581),(874,6062590094759960),(875,15414402007070),(877,4620673727438872226),(885,34154060974),(886,32123737738),(897,8213794832883405),(899,2347103807877535061658),(900,6414430065945625),(903,9436912354597380),(906,16243075666989),(918,4617465608959970824),(922,617697087122630746658653334),(925,14595954629204),(930,617715976588561605152034466),(933,6626779709117485),(935,4294053211561031725),(936,8174891275718697),(938,9024754859204267),(939,34279874207),(947,17626477227246),(948,17626477227198),(949,17626477223102),(950,17626476174526),(951,17557085609150),(957,17693042376895),(959,62215845),(960,7081983121665035268),(961,6168419049741956),(962,63820456),(963,203559),(964,6697699686039186),(965,4258729338926561325),(966,4405204094321200),(967,5857215542374697988),(970,207629),(971,31856085641),(973,4511953608862424235),(974,49559149121),(975,7190827280662558),(979,201509),(980,203557),(981,4185967782859405353),(982,2678969353654309),(983,31871062732),(985,32139233448),(987,62232261),(988,4185966545633048617),(990,7259959078181903),(991,1903209356957479146116),(993,13081308385945),(994,211767),(996,1700095637231528856072),(997,8315765906498093),(998,33320473),(1000,115348),(1003,9024754713187978),(1004,30120714958),(1006,17280458128049),(1008,201541),(1009,203589),(1010,23799861805),(1012,215881),(1013,8811378329081483),(1014,53835935),(1015,16243074091053),(1016,67469501),(1017,23125317656),(1018,211791),(1019,3483512071372435504),(1020,55939780),(1022,25809678889),(1023,213885),(1024,8988468420640427),(1025,17208511928986),(1026,28368268966),(1027,7083676930625537058),(1028,208745),(1029,215929),(1030,64858772),(1036,22279762250253),(1037,22279223282185),(1038,4620674970290837675),(1039,4258024964297357369),(1041,25270227004),(1044,3429357877514492453),(1046,917894696594267584400516),(1047,1211282291259095947226760),(1050,217969),(1051,8811238468959898),(1053,6838365632402564),(1054,8177095001846408),(1055,34418830032),(1056,8670640303837831),(1057,4511953608862423211),(1059,4511425704490522266),(1060,4294757303936393264),(1062,6836921314907270),(1064,9021518451875901),(1066,28504847017),(1067,14318390255628),(1068,4277625690750802074),(1069,13217537490993),(1073,62232621),(1074,59063956),(1076,4582706074254081054),(1079,15419375140929),(1080,62740111),(1081,16383070518923),(1082,16042288302741),(1083,3753621669412905005),(1088,32140284461),(1090,31730014908),(1091,9023445011570733),(1096,23130362021),(1098,54616073),(1099,32530589343),(1100,32140282028),(1101,25546276491),(1102,15420583092760),(1103,12668313282572),(1109,7895063665613336),(1112,41497118),(1123,4257884089356409380),(1124,17621231967432),(1125,2143142813759340562441),(1126,54595599),(1128,31327609481),(1131,34418831565),(1134,14938614345877),(1135,34550939801),(1136,27824829063),(1137,14316505420809),(1138,1804118820301854221),(1140,4295601049061874729),(1144,30659676804),(1149,59091652),(1151,3699578474288730266),(1163,13766476485160),(1164,30106267772),(1172,12662652035592),(1173,15829280312975),(1175,15421658415134),(1176,3772235647776021156),(1178,17622441763021),(1179,45150764),(1180,27971127451),(1182,104124),(1184,17617733619774),(1185,31863172275),(1186,3393192273727485993),(1195,55655521),(1199,9020279890672701),(1207,7893829688016959),(1217,7470652994113566),(1222,58828896),(1224,21246310497),(1227,31852922925),(1231,17622424167556),(1233,4582424186944781864),(1235,17548210688159),(1236,3716887942216306718),(1241,8948396628966440),(1242,41497185),(1244,14589775330328),(1245,30118350929),(1246,16042564098757),(1248,8316179056717869),(1249,17281662946454),(1250,55655454),(1252,8953282428491947),(1253,30106239006),(1260,12528182657599),(1288,2180108993246312558637),(1292,2180108992963918451237),(1293,4257883250225338893),(1296,31327604873),(1298,30253619865),(1299,17549418646681),(1301,17623904444973),(1303,27954536969),(1306,24474638507),(1307,16241730312204),(1308,13216728019513),(1313,25547575358),(1316,8811378329097355),(1321,8354806125139116),(1323,17620149538896),(1324,23129574025),(1328,31317905061),(1331,6697699017522224),(1332,25281507977),(1334,17617734106167),(1338,6768549334430350),(1339,16243075663917),(1340,3699591022661129),(1341,16453532212395),(1342,16317838357169),(1343,30782871723),(1344,61164169),(1345,16241463478317),(1346,9020126581249573),(1348,4204722223965350021),(1351,8811376984816277),(1352,25814925356),(1353,34273574554),(1354,25281258660),(1355,16797964847),(1356,4512023977606601899),(1359,15420588350048),(1360,31859234459),(1362,32128194186),(1363,26349670917),(1364,32530854579),(1368,9020133161851429),(1369,34408056980),(1371,25412063397),(1372,55663662),(1373,6766965559427112),(1375,22279225379337),(1377,14179598614031),(1378,12529940123279),(1382,6908251443847180),(1384,4582424594966674975),(1385,4457805617201508002),(1386,2001149307240846345),(1387,4620498492505021598),(1392,3681703573478998040),(1393,17209721459866),(1395,49367685),(1397,34154072750),(1398,16451518946475),(1400,8318033647131149),(1404,3391499492874540552),(1406,8316179863597101),(1407,13012051252901),(1414,17617465198637),(1416,7261198185168911),(1421,24742268984),(1422,8316454741559341),(1425,4258022064104166920),(1428,7261750340919872),(1436,108211),(1450,4258024410770856456),(1451,13286660960873),(1463,17078447647),(1464,8282440212766381),(1465,10463783487561),(1477,13288138432165),(1485,31730014875),(1489,55672990),(1493,1967268544432590345),(1494,108220),(1499,55915156),(1505,1921998196476869644842),(1508,55672896),(1510,15421658409025),(1519,4259256279864985613),(1520,14523743367716),(1522,7436844632406061),(1523,62246604),(1524,2143576213353649967630),(1526,17486887375534),(1527,25549696675),(1535,8604455579728),(1536,8602976819772),(1537,9020281235002428),(1538,16380783058595),(1539,32530067620),(1542,3807524119237384717),(1543,4259256831234300429),(1549,8390129547567212),(1557,31729223868),(1561,33750620868),(1569,27966640188),(1570,30119663689),(1576,16386429344305),(1578,9020142183335981),(1588,1995749638349062213764),(1607,3429362083093313581),(1610,108180),(1613,3392699551301261832),(1615,10280714513697284),(1616,14311925762056),(1619,59091651),(1622,16455824940206),(1623,4185614698131509797),(1625,31859231381),(1627,2310120247737570400922),(1628,55937177),(1630,59080857),(1639,12666569828485),(1647,14591647328300),(1651,1792816911374168958090),(1652,13218611277881),(1663,4185966820502566957),(1667,14321217271956),(1673,2365496931657792978082),(1676,2143575159334322085929),(1677,3753615057549023787),(1696,4257601787595597836),(1697,3176525666048037908),(1698,8315626316912148),(1701,12668319115306),(1704,14593398482057),(1710,32528492181),(1724,6486180192350256),(1729,17617463566893),(1735,25538662462),(1736,34414334032),(1740,9024754719489166),(1755,30645766793),(1779,8385989842329612),(1781,1737062170678562921485),(1792,16383190031369),(1797,55672863),(1798,16042560676517),(1808,22588494409),(1814,2143215012097314281997),(1818,1097400197501862840130572),(1828,7329638468569097),(1829,55408788),(1830,13764327920137),(1833,1644936745538219693069),(1834,23129311881),(1835,1700313220341987813389),(1840,2180036724958357906477),(1842,16246439517901),(1843,31871047845),(1848,23399061157),(1858,62766766),(1862,61723304),(1866,2142818482716334627848),(1867,8315766739854381),(1873,6486041952282157),(1876,4257672983122303524),(1878,6274935719748653),(1881,6697974697589820),(1882,34408064164),(1883,3908425483557385),(1885,8140671258537106),(1889,31870261420),(1892,24070146709),(1894,32676090024),(1901,21246308417),(1915,4295746327951757392),(1919,10492576661261834),(1924,28642200197),(1925,11566118371880),(1929,31333140553),(1932,4185825808144715817),(1935,30253596302),(1937,30253612191),(1946,4257883673281452552),(1947,21246310465),(1948,8319480007544877),(1949,1792636978496113550468),(1951,7331017715130416),(1952,4258023996990183977),(1956,12668320696368),(1970,14039202945560),(1973,8316593793225836),(1975,13219016288905),(1976,9023443406199352),(1986,12255704145932),(1990,1737314440083822105125),(1992,8743633058863),(1993,8389301825016974),(1994,17485003858112),(2007,34406418956),(2019,6202218537557001),(2020,17620149541900),(2027,4258025376601632813),(2028,8811378329097375),(2031,12956178769547824),(2034,17620150077520),(2042,29583837337),(2047,8989224867032751),(2049,3393192548585467949),(2054,4295746324730533944),(2059,9776440566280),(2065,7469964983304734),(2068,8390129546786876),(2080,4295746327955415102),(2081,8812479994763946),(2083,4205392174315573398),(2093,26745981390345),(2098,17624191783473),(2099,8670639898856598),(2100,31586339477),(2102,49888918),(2103,30115183736),(2105,4186954117812408985),(2106,3680506888759590936),(2107,1912738515754624294532),(2108,25543124622),(2109,65889938),(2110,32677665966),(2111,8988677133917858),(2112,34418825929),(2113,8388202044153503),(2115,6697699686036104),(2116,4185544952321740935),(2117,41757838),(2118,8988951876567230),(2119,27827715723),(2120,9020142183282733),(2121,13837351070856),(2122,13353362459780),(2123,51730597),(2124,7084723748284552),(2125,6697699689193129),(2126,16454879108267),(2127,22860613667),(2128,16383207117454),(2132,16935246204054),(2133,31859236011),(2134,61695643),(2135,63530651),(2136,31734472397),(2138,14663336150150),(2139,24474638501),(2140,6625265192346756),(2141,6062173482932255),(2142,56732308),(2143,5569593228688920),(2144,8668436978553479),(2145,53303467),(2147,20433661983),(2148,586580704477760980259844),(2149,4367838968524921506),(2150,199467),(2151,31317905573),(2152,28506688165),(2154,67224272),(2155,30646815364),(2156,16317841236647),(2157,24607800986),(2158,8388202045202079),(2159,51728549),(2162,4277449768890357914),(2163,4277449768890374298),(2164,8953284719385262),(2166,6489412817049899047),(2167,199463),(2168,61723336),(2169,7259958248484879),(2171,47802005),(2172,8670640303840903),(2173,31319215759),(2174,2189638751209005598858),(2175,16037320680103),(2176,17626477198519),(2177,31870771879),(2178,63822508),(2179,4511425704497862283),(2180,14311925774856),(2181,27952979976),(2182,31871060013),(2183,31870799016),(2184,31870767271),(2185,4277238524682803354),(2187,28642218644),(2189,17626477220583),(2190,8988469485985442),(2191,27952976409),(2192,1116511458084391635200650),(2193,3140074925541047320),(2195,211839),(2196,57768095),(2198,25952075418),(2199,9020279614897165),(2200,14179607572495),(2201,16317849112744),(2203,29584632516),(2204,31871062700),(2205,66971314),(2206,8989294401258658),(2207,4620673727434933407),(2211,34409112740),(2212,30254913701),(2213,100204087),(2217,50687647),(2221,16452052925583),(2222,8989020060222626),(2224,13150294198927),(2225,34552771249),(2226,8743634637360),(2232,2292126543288753678),(2234,4617465615406617124),(2235,615265124373372361290634406),(2236,34418833624),(2239,8670640300698771),(2241,34157225131),(2243,59087561),(2245,51035544124),(2248,66940575),(2250,16247379041997),(2251,28494080647),(2252,16034633436815),(2253,24607800974),(2254,14177456163973),(2255,7259546768711305),(2258,1995748863672387177604),(2259,49888921),(2260,63530635),(2261,24070674603),(2262,10351428197436934),(2263,2208537054542600690842),(2264,23932512403),(2265,55915673),(2266,55918228),(2267,10281058111080964),(2268,59089049),(2269,16383207119558),(2271,25305573530160),(2274,6836922120737924),(2278,27971127435),(2279,14321487286926),(2284,26267918594639),(2286,100204079),(2289,59089097),(2291,59078810),(2295,2273262788112292355734),(2297,4187236625059776648),(2298,23801714319),(2300,24206058500176),(2301,33200091784),(2303,41759374),(2304,28507736741),(2305,16383072373902),(2308,53821076),(2315,16454879106703),(2316,11840182573087),(2318,16383207118025),(2320,17626474049183),(2321,16247378249867),(2322,34402759180),(2323,67224280),(2325,27824827531),(2327,9020691933342256),(2328,15829951401605),(2332,3320853823866605703),(2333,4367733621030212258),(2334,4185826977996690084),(2339,3500820990655270020),(2340,25305840394287),(2343,128660),(2344,4186426006747558548),(2345,53835930),(2347,28494066200),(2349,22962928639502),(2350,28494065688),(2360,33199580821),(2362,30106267768),(2365,14592593963652),(2366,31870799048),(2367,21319294414361),(2368,29980716206),(2373,6414017212214303),(2381,15696548432533),(2382,28494080651),(2385,12530340134463),(2386,12942928594989),(2398,32123213455),(2401,47802011),(2403,16454074603663),(2405,12527378392600),(2406,4257600674257446925),(2411,49888915),(2414,27563996308),(2415,60124339),(2421,17626461465779),(2423,56732356),(2425,16454885153966),(2429,3735817413582200452),(2431,4620674419198098594),(2432,67224277),(2433,31854776485),(2437,15417621921843),(2438,12528182650398),(2444,32124524715),(2445,9023440716585508),(2446,3429221896999694384),(2447,3320915998990948907),(2448,28502748312),(2449,4620002472362014765),(2450,3753621668585568301),(2453,17556679805063),(2454,8316593791073325),(2455,27026076295),(2456,7331291516149805),(2457,8176613294420616),(2459,31863166629),(2460,31326309001),(2464,24206058496073),(2465,31328406153),(2466,32140282060),(2470,31855302282),(2471,10280714513697293),(2472,31856088719),(2476,6486037373407781),(2479,15415752863784),(2480,14177456166025),(2483,10351839440555529),(2486,20218434833935),(2490,4581579062337359902),(2491,29980982966),(2494,16383072362119),(2496,12530342776463),(2497,15418974074944),(2500,15829951401609),(2503,6803527818895021),(2505,67485376),(2507,31317904009),(2509,29970737288),(2510,11567326368388),(2511,7258854982958095),(2512,7894514733742144),(2514,17557083483823),(2516,30254925972),(2517,47270111824),(2518,4367733418495402661),(2522,53839532),(2523,16243077761132),(2524,51035544129),(2525,8740416822858),(2526,56732355),(2528,26267917808190),(2530,15487834337940),(2533,32140284584),(2534,7048439722725912),(2535,48062111),(2536,32002907853),(2538,30256766665),(2539,109209),(2546,30106253377),(2547,12531010440324),(2548,13081981837377),(2550,16929735394966),(2551,27827707019),(2555,11842744554628),(2556,57768075),(2559,7507624615810182),(2563,17623379173487),(2564,28641938068),(2565,96277),(2566,55933081),(2568,8389301556581518),(2570,16315023723157),(2577,16383071558791),(2579,31854774916),(2582,2272956331817464852147),(2583,63822540),(2584,9023585677041720),(2586,4006810751191576243),(2589,14595962014396),(2592,11565310743172),(2593,14937676148402),(2596,31869474987),(2608,6697699686034578),(2609,4185791312452470920),(2611,7472853358531156),(2615,9023170122391625),(2616,25279158947),(2617,31854777994),(2620,23399061135),(2624,8668436978551961),(2625,34544640660),(2630,49888910),(2631,61165731),(2632,63530645),(2633,66713317),(2649,31869458595),(2656,15829951401615),(2657,30230747679),(2660,23129574037),(2663,60122757),(2665,16315023723140),(2666,3321100183997335688),(2667,49901215),(2669,57775764),(2670,31998188233),(2676,16383207119502),(2678,9023439911279140),(2679,1182624660796196881248904),(2681,4617890158425954829),(2682,14110350187659),(2683,25809973824),(2684,9020274225192461),(2686,16383072345223),(2687,14252499100335),(2688,7330463102278665),(2691,31317904021),(2692,33733826186),(2696,557127691723195423238468246),(2698,15420056707648),(2701,31854512772),(2703,13012050987653),(2705,7332601479902350),(2707,17557083487415),(2708,33734351019),(2709,24467505721),(2711,16655527532197),(2714,34284612289),(2715,49361541),(2716,6626779441744516),(2717,31452649103),(2718,3898195765886259332),(2722,14867881603720),(2724,8178677567555720),(2728,25684174482),(2729,13150835797144),(2730,55918233),(2734,30255718093),(2736,12736898866825),(2737,25413634697),(2741,31319218341)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31047,get4 s31047 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31047 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278a67213681e601d8f86977a8c294e9075136c65e19b88da1369a91236c65e19b9cdd224c01e1f8a355212cb762e382c1185d51e5ef9769090c70a130801e22294fe51a89b2084810217c8892217885a3b9918e2128032090861639a8479212cbf6007a18659ca0f654786622129c8d224c01e22289b217c8d9e6b3a3ea0649be5222c9b2221c01e17c9506217a9da00785f254188561979381220c3027b241ff00785f27b281fe39d487ba089f261e7910d212c01e17c881f72784ce6a044c300789b217c881e20684c2212486b5ee95e25d9484b26c801e17c885a98d483b35b93f5130c01e17c89b220784c212f84da1929f0d130d46e19284c26c4481f215885e75a481b7a48f9673094361929aad1fdd966667a84d1fae63e7bf47cf7519d591ebdce217d91211e7ca4e2978a6a5b5422f08b9af91e4deb280784b66da47778618c6ea84906d144c51217c42130a7821245d829e0848e3e46042130c682121dd91dd084c79204082121e7829e0cb833a54a874e0c182128c8830e433479f0a7916a1e4821243682fa08481020a7832e006833a00a910628295261d395291e4c29e1fa87ae1e4879e17e910617287ce45691760be90da2d5a372aae8a7a457a2ca45447eb1e485fa0c1911638f911d1e7c29e1e485fa449830646247930a7916a47987b647987ae172829e45a879e477879239e883a3e9a24e9e091d51ebc29e1eb916a3bc85ea0cb833a1f7dd721929f111f6c64e1929ca11f3c2da45d47af040850d1e7c71a47546333bb9d69143c3360cba8e295285f1124c50e58e85f10a7c29e18c832e00785f20cd833a1839d590a7c4921e7883e18c801e17c83360cb801a0ce9d5a18e829d1e7c79e4528e3e450479f12481025f7873e8a9879e1eb91dd1e7c77638f90f20c091151ddce3e47546330cb8492215833a3158c3a00785f20cd8d8674b863a4e0449300785f20cd833a1248786315832e30e86321dd879e75e84aa3619ed5124c63200785f2214878612447af43e8302447463300785f231583360cb8c3a3619639124c01e17c83360cb833a7709fb67b398aa18c84922128fed1e7c77600785f21e1832e1dc9d66218a0351ddc01e17c87860cd832e0ce9e8e74d86327a8886260145cf21485cd1d9cc2a97947371c2833692347331349d411c2c70a249888265c994e1cc90de45b470b1cc801e249994e1cda76a1c247331cc8e3e249888265c831243f4733249994e476888265c90f61cc917e1d98737249888a9de4733249888265391da65c88851b5c6d6848472f1e9a20218f470b4768a4a4444703156a45e2da46db23e9a191b5db06a799b35145ce2a14585f1174c5d21c09e8612c9f8518bcba22e18a7a274451b1468fde17c460b1ec87ae4e845f318283123f9862e17c460b49b88921b5870a54886da55a860a499872e4df82a28968f9a546472f1b5860a90c470b1c2926e20786d665ea1751c7c7927fb470b49b937e17e86d51c1e5ae3c1a9191b6c6d61b6952217e82120c38da91b7c1028f346db1b5aa6a22445f39eb85f11b5c73238f955d18bce461cc46135138ee5182c102a0645fb2f3810289445f366f87310cfc5ca0cf8359174c70212584ca7be45cf99185ce77e84b275345cf12884d67be455f69283b6799439b37a8de277a9e5e0ed9a410d8e80e7e2a0c6380a0b90d7c35e7d99f763789f790d7c35e37d8dea7e0435f4249f690d6ddee37c8dfe82f433f37b8e0282c431f0cf9a320d899410bbc97e276425b1379f8508dc4b67a1422b2f490063508dd1089e12e89b421f2f49fe907dcb368fc40db4ca973a3e69641033c2ee9fc4043005804207986d9030e1fa147403b33d96cd007c0ce089801e03081f61e7a71e2f3a2a600e942650b939e39385da36880da4fd821e9ea93ea4349fbe1e99066242901633e421f007a2a600e80ce03082261e7a71e07d80da4fd942e4e78da217694265018186375815a28d96ae70d40db4e7942e8c387ce434403b03682261e780c2007a71e07d80ce8a9803a2ff821e0d682fa1cb421f2ff822607d821e1e78bce9fca71e8a988661e9822a47a95f65bd81528ee8e82297a2e2430971a41a82fa9eaa4921cb96ce9e2823633d94dd08ac79e08988661e98bfe07d821e9c7a2a60b695ca7c896b60be839a83a421f5cf82da5bf40db1e780c28c38226007a71e07d80ce8a9821e17e825a036810a08aa18e0be92ee4a4a17e7c8422b346933a5cf87361c1421f1e780c20afa30e089801e9c781f6033a2a600e88660c787a6087a18e08a82fa4a4422b7c882fa4bb421f0be9339033c21e033822600780c207d879e9c7a2a638f939a1579429087c21e09480ce089801e03081f61e7a71e8a9a30e08a85fa0968d1a042871e1c1422b8c38e3e4e6942a4f985da368878a2999f468749f39087c0ce0878226030801e1e7a71e8a981f608a835d157c2224fc435f48a92120889201087c22600780c207d879e9c7a2a68c3821e036922248a920e2449201) (ReplayFast.packedGroup 6 0x121451f14785f1213cd7e17c450b14285f11e8c48e1e845ef17b85f11d1cc4685e473b1ffa20108ecc2a30c9aba08eaa22184460f65e8ef9174c2122ef452f108843210b83fe123874642a873a84ba16e2a985d2213878614b8bd6894848e8a48dfe1838e0a38f8e129654e0b945a61937fe6161838e3e590452f7c09fa27e999ca7889faa55f852e82d8fbd174c2be12388ae0208bd6174a7ee04b82c9374dfe639ca059001e1de0014b0b0078b0a17c4db73528b752c2c912728470b1c28b0936ac70a97d4da31c28e89363c70a97f4c231c28c212f8c70a2f842f71c282f5361c70a89f4d6f1c29059350c70a8654d371c2a0ed347c70a79d4d131c28db533ec70a5694c631c298d1316c70a8e24c571c2a9dd107c70a1074c471c2a7fd30dc70a41d4beb1c2a1692f9c70a91d4bc71c2a3492efc70a4264bbb1c2a2b92ebc70a89e4b871c2a1292ddc70a31840471c2804512acc46a7684aa2ef4b6f0af88ae34444c31309ece6c384d2753403b00e922d2d9e79a4ba8cf6492403b33c80392d3cc3aa594b431379d9e74783c665243df13583de67b83b265d43df0f783b678d4b2b2ca84d663783de6d84b2b62d9a9e0f19aad2c9d8b60ec98b92c8c01e14d4adf0f29a9d2aac3e20ee9ad12a0ca820f89f192a0dd0e0f29d8d08bc22e3c54a4b0078d8d08bc22e13584de6af47d71f58a4a0f883e667d4a4b8ba9da51d4c8561d44a3f7dd9f3e1379b2928dc1023bc4a331bb87225834a0b13584de6ab45cf195865e76c4493124801e17385f1279cbc656893d926cd6525958a3e59e471751c871651f498b2629875265c9965f1864a611499719797c1262c65e5f949271979de5224cef2211dace77981be65447eb75c865e7cb47cf1d4801e88281fe17c88922f6845a1f3801e88281fe2f6845a224875217c99666a587ea211490b0409319224c01e34f8d8653f8efe1d49e9207088926aa863a6ab4893197864a6ce488b2ea86d22fd8dc920ed7e65e384be61047f7014983e12697891d4c01e208a20a07f885e210888a9818ca265983fa9d687f63ee8d3234e8ed62f6884a0b0883a0a886ce040875238fa4e9222c01e882885e75aa92255948832f48ac51fac66219387e9211dcae44f483b2f687ef59c8d351b1c6c61fb83c639647ef67d83b676947772fc8a861e7989919dd1564bd44db75284d26c244c313084a254244c377084ae6b342430909dc26b384de77e4243090956281a424313584d26f1422f77784d26eb41ff00785f2040877654f81fe8a9883907fc8921dd801e090a12e26c85f213081fea64a81208b8e7507fc77600785f207f883e040953e090a12e42a87469779eca2bc83028368909130c1fe20f801e17c8776040953e0909122136874619d41ff00785f21dd84c2183824285b81fe040953e22489b221d884673887ee20ec30a20e484700785f211dc88257e41ff00785f21dd889209089b221681fe11d9d9257e8846130860e220c88a12784b67c24847007824211d9d921dd85f2211885a040953e1b3a8868a99caa2b58677220883911dc77600785f207f8846216810254f8892090847685ba2a620e83027b2828272a861111dda9612794ce98e87721989cb507fc70a211885a2248776090821200785f244895fe738a136249a81219d8c2e11da1ae00599ce07f46770908926a04801e448885a57f8846738a136224877617c867607fc1fe7b24677090801e121801286b8c9a24985f21dd912221695fe2119ce284d84c2224a12e040a4a219d492700785f21dd8242448885a57f8846738a136130889284b8102834aa0e12186763fca53a03ea66519dd3762a39e7e1339b8a6d686766d0422f249822e2aa9a85249c49e12d95991ebc01e1eb48932248856217801e090877604085f254f8302242a2a685b84c218386f27e7490b1dd801e17c883b35a8839224c77600785f2090884284b810254f9eca65ca34e4ab488b7299ae921ec92657e4777007824226c8776222a01e215887a7e14777216824226c801e224877657f8557155890a1939f951ddc85a217801e26c85f257e8892217801e26c85f21988775242c6621554893217824226c801e17c9d92224890a249c63a7c39b461269e99242c242007aa0e8349d92216885e26c81028619ce21218126242a8227c9879e82c9e7e37ba0a5242c1023b981022fd8dc63ac8a861e798965474893090801ea8382ba8348c66216885e26c85f261b986a57e8682a498eb2806488b198863a73e9d927f4487b0709bc51ddda8a72c4557734863a73741ff00785f213081fe1bc913e1339cb9136c01e0a8a91a8a991361dd82ba15544c335b8d6a5894243130801e222a35600785f2130888a51a8892090a18626c8102136885e8faa63221e44db007946a22484da007946a8a985f20d08102197866e244890a083a6bd244e59a6a0490b007946a861967217ca9220ad82ba3138e262ea848694e873e236d81e5df44db1c2801e08485f21ce837691ea9aa)) (q (ReplayFast.packedGroup 6 0x87874e1d6841a10585b5087c506007828a03d8fe22138d7a023837e0a1863227184f6140827209e821e16b87421a78d0e03b8cc60eb90dd1ddd85e19297e518cccba3818dc916bc0f6007874a106828a3f8884e35e808e0df827a13d850216e85b603b88110dfc2122fd87c687b874a1d3827a09aa23a89d889e2f9a08d0a1c5ae140801e3f88631048c01e3f840f70a2808e16b8506007812228d80f675a41230a2808e21385060078fe208487c687b9d6903dc2b659ca92287b8e260488a3626280f624941230409ffd023c01e3f8808d03dc9ca65b408f0a28d7a21384f614185020848f5e27289ba02387da55980f63108a9e38981229618889048c6921f1868e8bb40f70a28f5e27289c6007850214184f602387da2b19566084810235095523328cd232e8dc233385b20488bfa2a2861e1a582861d6877603d8b162a88f050a1c21219d41231878ac604086960df872a0a1a6c204882c10dfc77609f837d1ddc1021d68b5e253a8c5105c7fa1ca437f1148775023c5061f6828a3d789ba27289c613d8506140801e0df8c422a78e263888ece5598d3a3fc85b616f80b6a60874e105808e9cda7ce2ea4ff32048bfa7ec437f0a284f61418502084801e350956634e95520df85b53d7c5ae1418ab934ec6921a385b50dfc37e1d24927249a00d1a7c69e16f4a8fa3187590a2c01e14185ae41d828a3f89fc927fca367f247773a890dd0a2c77627f828a0408a8e24d8ff227d49ff1dd8f5e34e89fe41d8506040801e2a19f2605c81663f882122ef87d91ddd076141810200787763be9d6a9eb87da09e8272a0aa3e51ddd07614181020078fe243387da0ad87762d28a8d1ddcbd6040877688950cf0a289f700790ce27d93720c590d1437d0de0c194823919475437d3064d850d3040925d433c1020c190ce0c096863919695433d2d639192c942fce661b84e8f141801e21cca3642f47db1f6887127fd0760a2850600790ce27f8fe21f649ff34c97cea1782b64348dca3a38bf227f95c642650cf34c97cea1790ce4348a363728e8e617985a27f951d434c1023718a85433cfe221cc87276250bf1778812774864a7f150774a185ae13d8506140801ea1797cea48a49e41d8fe21ce95661a485b216d8d323728a0e18c50b30fc83d541dc7fe1a38a365594d87774866e73b428b0a2a85e9e7861d18cdbb60709f710a2c01e3f8863216b8506361416b9e7874e75a40ef057816a08482329e78bbe8d8828a0a180ee3c14d8705d81022a19fc918cc01e141a3368ffa91a20181021d386312aedde619b9cf121cc66e73540ef03b874919dc2a241d45af040801e16b8d8629790be2ae879e21c810228ba10605da3fe0c386752aed0be361830616b8a2e040801e2998a4e2ae90b2a6e93e12aec10286e96ba43382122d28aba228a22e8e68206430cf062f850bf0c68d8541de3fe05a815e41d4d87007810216b8883297aa2a29a9666a6e90c116bca6a297801e36185ae28d8a2e140888221c81760719f91220c01e28b85ae04088822b9d69638f9691220c97a22081760a8aa45220c306040939516bcd8616b8d325f38dc916bcd8634c8dca3108e8e3618d3237281020078ef2141888216b8c4242f87fa187a3feaa99d69220cd8634c801e13d85020848ae642f8bfa05a815e0a88a6a4348a9631188d62204d870078fe236150d7040935a0c19479434ca4e433c1025c48e465c050c329a8a4e59e4d873718102361884e1e74d870078dc60848d8642fca6a42cca4e04093fe0c1967921cc10221c93ed427d79a4f2830a5a1509b4ab8909424deaa80484b66d7469f1a785b9423e7ae242508b20485c1421c99a27750772ef82c141ccdfe2774abb0858ab941bceb64235063517aa020639b250d7e9b6277435b31682e50cfc35e0cf8dfa0d6505b3378b75412db4a1939a9940edcc61939f1140bc1761e7448f12395fd2dbc48e44c4b4f1238b4d2cec48e2db45f32ce85f1033c0ce17c4e971238e95030c0c217c4227123822540ad1fe17c501749885f1007c01e17c482312388213fdc48e8904fef12393913f9c48e40e453712385353f7c48e54f4fcf123a2093eec48e8a44d4335085f13edc48e8724fab12394b13e9d6e217c4f9f12394fd3e5c48e7614f8f123aa0d3e1c48e7644f831239ce13d1c48e5304f4312394691a0c48e1a04f3312390853c5c48e89c4ee7123a3e931bc48e31b4ea712394a53a2c48ea394e8312390b139ec48ea644e77123a19d269c48e2694e6f123aad539ac48ea844e5b123aa51395c48ea3c4b632d885f1354c48e35448af12388ad394c48e9fb4e4f123a72d392c48e98c4e2b123a579384c48e9814e0b123a355319c48e3194dff123a18535ecd7a17c450714185f113fc4fe17c4d7f123a1ad140c50217c44fb13e85f113dc4f617c44f313c85f113bc4ee17c44e313885f113ac4ea17c447311c85f1139c4e617c446f11b85f1024c48e0244353123835111ec48e11e46031238601121c48e) (ReplayFast.packedGroup 6 0x2d98b4230285f68c3aaba346826217285f63b88c1e0078d3633b94a2523a3b22b48ad934dc01e2179e71307d49e52f94de8b294e52d9c01e8f18d1a8148b422f28c122d58b661358d6a00e9dd92d9cd1a19ea0a52d0cb420984a0b217801e08b801e02f886221785f62b383de15b8a0a79c43df51083dd282ca822828b070f283e27478dde7484acf217851925be05a68283f67f940bf02f885e158971614648f312b9ee902fc85e0cc80be02a801e43182f30afa4a601d8b8502fc85e02f857641142571c882bd03cdbd630740bf02f825617d801e1e6803902fc25633882f217d88620078b5a03c907a99980be2718f9503cc2f203c88629978332217801e43182932f68995095c2f20a482f215885f6218885e007a1b209582821cc872332880820d442938818b5a158885e007825600785f6218882202f42573cb873102fc2560a4a3f62b58b0602f42f315d857a15885f6214886221785ca007896e36d8822431a2228c3a7a223c867a34d82f22b38722726999212b98d92b3cb6609842f32b382f209183a12d9d3662d9923e8b292392d9c25e0be9352691467b2d98fda19e4db70078d8615d8852a46496f17d88620078ee22088d860cc896e4d3a461361c78e48c4d473519b021379ef1351c4b212b9bb934ddeaa7f884ae6d74b4300781022d08d3635188624318b71351c01e0408a4a0904b732829fad1ccd9fe1cc84ae2dc4d3b74c9aee1349ea12d0cb4234dc01e04090c61474ccf6b183b26b74b432f38b4217d801e431810214682ca0aa84867468e7279c4c532f381022fb8c521464ccb6f0a0661349df5318c25e6824c530b28b9a2c0447f11f85192d0c01e2d0847a04b86dd2d0c01e4318b41307da5a69484a26994b731289ac12d0c1021464a0b2829b621349d9d2cadaee1289aad2c0cd52396a20e11e48f304280aa23ca78a0e84ac78c390c50f7c3de4a247331cc9b01096df4a0969b350f7cb2a0f78b412adc01e2a3c8ae0af4a6330da2fe01140f712980f5102c4a6102404300c8041294ea7226e467728b867506cc1a606c452f14b801d1bfc3ca1bf4887221851928ec7a20234a37007a6ed27fce268c146330cd8631123c48e13b45f305985f127dd50614449cb121801d26ee54a14249b31a6a4e1265cb860b2494f3a28ff5249dd0a2dc489f3b9801d0e1c386294451f53b851d222c3ba65a487321c8f79220c51622ba54921cd5869cf4837351a1e648047eb50887ea74c84d67ab47eb12884b276747c702887351a7c0ee012869e06c98f5048c0ee88581b219d98f503bc12203b471715b94f51a7c67651780491a5d77a606986919dd45e80b449f6f1849e6c3463332e8db516bc42e3ea432b0ad824a9e782e61ac832a54745ab3fe8715141cdda3eb450309281e913dcbae3b743d33d2a69d087c3d266d41b306c819a6304123069906103bea020759f8d023c01e3f88506023821e1f6408f08780ee0238506140801e59c812213d85aa1a39552203a5023108e22389a85e2dc8ecd16ac4f636185aa8d3874e1a582e916ac4f618f869a16a82c113dcba60a982a2961aaa21a684f516acb8213dced213d8d8620a89e50abc2ae62445a777c866e73d45a3554912d0e5c6920e544f775c866e73144173308d41087c21e00783af5e4831a242428b06d99c10a1d672616864a5f8421f03b801e083874e0408efa0818216023850614082120a1a322092a0da8458d361a38dd63ec89fe220879e2ad821e17a8a3a7e2428700789ed09ecbfa2fd82ae205989109ac3d642c83e6755422b59c8995087c31629841170828bbe1688c6103bc08e1418502007811603b416b388a92103bc01e0408efa023850614080ee1fa41170408efa04595660ad9d6a1fa898aa488e265718c42a17822a40189ba93e8926a18883626c41172f581023be81161169d69045cab6a1740f7018811503bd7921759571023c212040801e02380f603b807609c82b605a874e347872905ac01e3f8808e03d80ee09c8506079801e05a820627d40ef0a2828627183ae65c80f602383ae09e826a087828a0a189ba27289c613d8506084810200780ee080820a19daa8a1058d422a785a62a289662c0951e3a18871169c20a080a6fa1c2a7de2ef44170848102aa48a8a23a870a90140ef14084f609a80f634e801e0eb808e1a7827a03b90990ebc0f6007874e08780f614185020078a8d09ac0f600783ae1d6821e0eb80f6023826a09e801e0a2884e35e82861058a3627182121d285a63508dca2a78e5e10645a7370aa92464441b2fca3dd105c9ba0848bf683f8dbe2eb8a9e54743af087828603d808e0a28d7a21385061408212040801ea3184521698cd216a8d422a783ae09e826a3be82f23149a262fc8a062c58e223a343af03d801e1d3437f0018f49045c11a0458f263c88f52866993e3078469087c28a007884e35e808e03d8fe20df828613d850218c821e34ea1ed087c28a2138d7a0a1801e02380f63f8837e18c810213d8502))) (q (q (ReplayFast.packedGroup 6 0x5e9467f5d8864e5dd44075ec864e61443af5eb864e612421b2b88af625980fa00785f62a78aa21898b7a2e682ce040821a0eb85aa1d697aa1939845086cafe10c840684c900a3be89b661c40fb0cb8b962e48a962a88af62de8ae2020821a03e89660378c550ebc60e5e2983e06e975d03ecaa22a580820868b9a2de80fa39e82ca0078a960eb467b0c6979117dcb9a2de85f6ab182c917dc5f60208af62b8896610aaa7917dcaf62b885f62598e6e13e9c9517dcb9a2deaac60b3453f14f853229e8b922bd8b7a2b889de4cb88ae384807a2598e6e5449c961f385f5195c05219597821259771195c4ae126982517dcefe3be87f514fc32e2e68b922de89de02384f235e84fe96e80822e6a5ba2a78a962a88af62b8902a0868be683945332e48b7a27440bf02f84ae34e44a31289765136c53274e84d2136453364784ae136d91e6bd84a26ad447f7ce84d2758447b7af9a367ce43df3a784da12b84a26b24227990a2a608943430fd89e90c0c8860a7c85a1f342274e2890a0c0a4ae92e405b7039c0a37a9c0500ec03a217805a218801e3f3980d02fcb2a6d3403b007803a016885e1468d5202f8226314820a3959f2508eddce6e484d280c4227217801e016851a352803a11f40bf007803a217805a1468d5208b80be38a8fee3b8820a4dda39e1e740bf016885e00e80bd080cdf637a8cc902fc01e08b851a314820a22780bd016c01e217829e0f7842621482260168202665998613798bd080c01e109964600784b21d89a1d016c85e21888520a783de080822611e83fa10983aa007853217d84b212b9ade00784ae12c898e0268342016853e53c9ba1016c23a016a07917dc5322178862089801e17d86137f984b66d345f7089801e217829e14c88520f7820211e83fa109842a0ea85f679084b66b545f7097898e007809a016899a007a04280984b614f9c6914cc85e21888520a783de080898e089847a0fe801e14c9ea27819eb602686fe3d8899a3f090367ae453300782260a788621959eae1379aed016c90240d805a3c7447b10a801e11e8d467b0447b007847a81684b66de447b351801d0d0c99a007420308082272178ab5080c3de0fe842610a829e2148862217801e08082260d084b21379aee09798bd0d0c3427f5825e67e43430d09e2a7f899da7a8853e5d5899a7f6434309795f266142270898c627f9423b7fd825e687422700786567ab84ae6d84203a4183de0fe84262148862007808208086ce27881e62b5899a9778219080c01e080829e214885e87b82263b88fde7b54227214829e007803a080885e089a65a17e8531089c01e0f78082080822635f803a4b7a546109832e218885ea498bce1ee927a2d58c55089c8520a7801e217a659080cbfe0a7832e214885e00795ce080a5aea46a34e36a8a6a7b28a866eb88f281342032ff801e080a7ae2f5913a7b293220898b1a5ff4203007885e0af88520a795ce2ff83de0fe803a2188202079a1ee0868c662788239080c47a080834111edeca7b543434da82190a7c03a3e0801d095db5e3779b65082e4a60aa847902fca2e1e7a1424dd403b082885200e80be217a91a3f6902d082c0be00e8a2e2149e4502fc03a28b80be3658a5e299820a095a30e2f28c122d5829e0be89ad0a7d3de38e93e5095cd962da825638e93f1095c2fa2f3a3723048b524b6420b02f803a2998a5e28b820a8f196b5082e30e2f293ea30482fa2d592ed02fc03a17d886221780be9af829e08282562998b05082ca6a29794a902fc94e082803a02f8852218885e007867a184867e3788d6a1f983421bb87ea15b9da119fc79a7679dce747870619f87e729a96411e6d4321348cce2dc47071e69db919ed23235a9e81082cace0824257a9b8ad9082c01e431820a2b780be17d8852218885e007a9fe4408f1634f85c68cf8c1d082c0be218885e0078d863d5403b082801e21785f60958b662b480be21890c63f6803a48ca6be1e68f5500ec03a217820a00790c63f685f60958b662b480be2188aaa22c810a1c1867a78c470709887064908e3a49347070be87e500ec01e21785f608282562d98ad202f88522188ac636d8b4e4318b6e1c18bda171a8821cca6623078a8200e89c63028aaa098a26e38ea8cd36dc01e0828d3734fa2192b1c01e21785f608282562b480be21882be01d8ac6307d0c63f6a6be48c878e4a24b6708285f600788228874b4334f8f152b7c5f600788228994ad30828acf007886217d8ace21782be2b180be3f386126ae95292b1c862217801e1b78fce85795292aacac60074a832a08aaa13484ae34e83ca7404aab2ca8aaa2b74acf3cb87220a0420b2538209282dfe60f29e4100ed2328c38039253c5f60f7c85e2c8420b2828ace15a856e02f85f62148862217801e2b483de0cd8bdaa46a4a60afa6be04b820a0838ada2534b07525830a4d24adb99782910f7c22e2dc8b060f79e712b4ca0a2b3885e15a856e007822e49e9f25282cace15b85f62178a0a) (ReplayFast.packedGroup 6 0xc98259219dace06d9951216c102435831a296481f6f18dfa6ef47f369a81c270846db1b69a1681c890281f46db1b69a12241a0751b6c8fe1b6452f1328eed04ccc2e272812e04c801e2c08baa1fca925132c4ca0a7803a2078b2214744cb14b829e207803a132842e14744cf60d98a260c8dde60e44cb0a7803a219890a252859a165852e24b801e393881e1328a3e2168dde1339f45216c9fa70c44cf1379bcd132c85a13384ca37e9b79216c94e1318859253dbc237b9bb9252c01e2428f8224bc29e00e881e147452f0a7881e00e851e14b801e39e829e0af452f0a7852e00e8552007890a0a7803a31b8865244cec2375490b00e829e2078515216df428168dee819481f00e829e292801e0afa4a62f68b9a2e38ba63cc8881185de7a12b9b25123e4028c3a1a1107e15e0b2430300782ba41c429f2078fe2216803a007848e0ae829e26699660208f861078e5291181fd0a7cfe20078302216803a206829e3f843033f8885a00e801e0c08dfe1f38615207cfe221687ce07f801e2428fe2216803a207801d242c99a0d748f3040a7420c18aae507467f59c867d236e24648248b30c4831a48d48af2bd8a9e416489308490c1024de320f8809121edbae6ea8dde6ec485f9eb885d21bce3e5a246bf67aa6b264c46878568489107c41e21e44771088e79107c47618e80150f2c43a0a3436f0db8df637a9df50dbddde3779de10a0cdfe0f2412b04a848e75a412b22b848e26282829eb82ba0ad9672a488e262ea8c4230c816a87b801e08481021ca85020b9812a1078d090a0c8aea488e2659c816a87b82ba0ad848e2628baa0a084e61ac8132045a9aa3c24117084868609d81150a0c8ae123898a59ca92205a808e14482821108686099886d0a0c8aea48848e2628e263108c3205aa1ee00781020a08ed20db849e242428322ba9220238512123898a3898c4230c967205a81e687b82ba0ad801e04088da1af88f212782820b9a79e2848b162428b5e46e894a22c865e224490b59c892e3424283127801e04088161ca85ee0a048f30408f12a4087291afe1ee040a1fe1af841283682829af48db22ba9220ea8f0922cdda67ac9b6a7b88c8a10248af1239565227cdaa2f8488b040836e1d3448f3f8848e007885a00e829e206829e222801d123cfe2007885a00e829e227848e37f861759c881ea488e26547861619788d9207c6b646386622079c8d227cfe20a7803a00789f6222cf8e26681fe0d7cbda0d7486f24b9d990a0e1260a09d9aa4848633a1a922927485f7059161214c12a02e8c5d1fdcb860b046b719b8911155cbba3b7453b28482e5127c6b607a449b0198c7e268a1910ffc5560ff84ce2149af10ffc7f644f43572f689dd0c9d4560c9849e6f1886e1329bca6e18e2a0d59a7e6e6899a218885e14e9ba635f8c32326aa5e6ef9b4a18e9b6a16b83fe63997566b8432713384c6126a06a7be888a020aa3e0c9488b13384c681a849a7be8d7e30caa5e7f4863a80785ae06d9a4d21bcde66f1485f020885d218cd9239e885fa8f9049214c66218e9cb51fdc6621939b391fbc1023bc87d91faceaa3b347e730d90bd185c86a18547c33f190311eed95e64b81b66aa43a704083a51e6c7a6a93863d142c50a3cd851d1e4c6661909d7d136c4da647437f0df8c8119fc9fe2ea44d719f84d51c4db966e38dde6e4447f11f9b251c2c70aa1180450a4ea6e0a4470730b84851bfc2a234746f70f39d011bbcbba3b3469763184ae66046831a09e0a0ed99911a0c3e60ee995519fc67e79283b6686467f0f98889135c4d677246130c1831a4d644d774483ce64e423b08e861213784d66ad46134149da912ccdfe38340bf02fa005119c4661c4871a1ba9461119ca3251f86f651643f777c9d260f399510f2c7ee1a043277f4864e73e421b8d3857e8ff40930f283f664840174e0909257e83260059e6aab180926bb84b26d3409312d84de7a840170c995fa4e0821a00584b678083fa0248c2a495818e6ff40176b483fa39e80923649a9230c801619386266ce421b0c9821a5d5852257e879200e8601086d5fa4e0846612d84de7a9821a7a8446757e93826d59aee08684b2184432757e93827ab9b6212b9fe6ab19e6a12b9fe6086a00231c832639e8092364a99e1554327240887e0c983aa0fe9e3632c867e33f8e4238c957e3efa1de3098466300467f4108fc2051903517dd3b24f487c2583453f4cf82a61b744070078e4a3b687f23f943af21b803a219436f8c887290b3cb9a4208b85086c99a13e40fb03e821a266808e0db84fa00781023be98a662b8dfa60f421b03e8a969008b9a92940fb17d80fa086807a0b3932e16b86961bf86ee19897610b3c0fa23d8a9e2a882ce02384ee01486260eb867e1018c7e26891c904dc13601142cf03e9c95086cae22bd8966326895e03e85f614f8b9a2bf8b7a0b3821a35f8e763d1951284c81fe1c1869640289b51c1c1fe99b8fe21fd46ff1a586625ec46ef35684ce1a58662)) (q (ReplayFast.packedGroup 6 0x900827e168870230c81fd09fc27a1e884fa0a7904a070903909ec10209e802e0a7827e1d3868e219864a7d781b6675427f9eb867a423427b836a34e092874d040c27a040a0dd09ece3e21788f109dc47604542732929e1242a422b00b80da0a7999a12d9a4d00bc02e0a7822aab1807a5409b3608d808e207422b00b822a0a782679129b6908ac27200b829e08a826609d818a86f8c32412875a09f85a22b0974509dc02e09c829e6a6866e6b3412b036829e04a4267036829e0994273036829e09c822a1d68267007885616b8c1908ac0da0a7843a10b812b30682b900bc0da09e808e08a8512007812a0a7802e10e9ede1d2875a16987da1a3a34e040885a33ca0dd00bc27a08a829e262956675a807600b827609982b60838286a48a1ee05a8e262c5951e21482e6426402f07980760078212040872a93d82b62f5a92287b816a140802e38986fe14ea0cd04ac22a036829e04a8c1a12a844253e87ce0a3412b0a7808e036822a1448442510801e04a9ede0718ab909ec22a036829e306827a12a42bb023851109ec75228e422b01eaac608d808e0a7830209e811a08aa1be01eaac608d808e0a78d2a070855a7d8806612682ba38743030709f8509ec07aab182360239502036829e09e42bb3c98e461f0422bab1807a08d808e54080da0a7822a09edef67be8dfa7a1422bab1807a08a82374cb811508ac402ab1829e0709e1e5409f7e32c811a0ea81020239f860b08c6a0e78df670e9f72283a58e2a2898e23d893a2259f61089c29e6a686626da41ff0a781c26da81ce639818b10b9b6d045c0da0a783267e182366cd40db045818a036a34e08a81fe139801e0a7822508ac116a6b80db062831a06283060408dae0364227a95874e7cb882a7fe40db062830607f801e04080da50783162179225036c22606281160a781028d3822a036964297587aa536422b06283160628226045a34e07f801e0a792b61ba87aa1d39ff9089c22a040a7ca062c11607f801e040818a0899612a6ba705089c27a089818a07f801e1de8e3e58382ba59a98022cda7ae4b442bb2ed81fe023801e0a782ba619835625c86b225e873a59fa7765a842bb07f801e02382ba45e917213b84e60a7888e228965a9a08b2e40997fe3f48d623578e369eb92d20c08dfa3398cf66cd9d7230983d10c0c0d224542bb28b8a56291966a732967d09ec1fe007979108ac116a6b422707f801e0408ae5062c18a1bc825219c81fe13b808e139801e0a7874e04a8491062c1fe007822606281fe007a7ae21b968d089c1fe0078aa65e4411708a81fe13b84e60a7828609e83020ad82ba0ca898a75a82261ae846e1658116154432b07f84ee007822a09e83020a782861a387760ca97450c0c29e559868e1f6427b08a81fe00784ee139829e1fe827a1f6861a554852600c8c323138e26388954a12287ea165841e422427b07f801e13b87fa990829e0a182b60aea1ee1dd827a53a8126349427b09c81fe139829e16581a108ac1fe13b84e6007829e09e859a08a85fe0c0820e1d389b604a853d0c0c1fe00784ee0a7901a3b38e86187976e1d3863508ac1fe007827a13983a616584ee04a8552111822909ecbd62a581fe13b801e0a0827a20388160a8832a08987ed09ecbd62a5900209e81fe02384e60a782c30eba0c68308de67df42832fe8bf6205427b07f801e0a7827a07f84ee04a8a96007822a191868e0a088160ca87ed0a0c1fe13b812a00786461d0888908ae7ae1d6412f04b8685089c6b219f8d262ea8e868d441ff08981fe1d487a107fc7a208a82261e888423b98e4a37f82120a784063b58d8e6cc8aee2e08e6a07fa44627688a6464422b08988561eb822a0a782c226281fe2f689fe0a042c308988561eb829e75a42271e8822629295422f68e8a00c81260c082c20d79aa2154435f0d782265508a4a2f68e8a004aa360a78a9620e8fce12c435f0898e8a0c0a15620f829e0848d123e78012a8d87de0d781c26b3435f0a784be7d743031f38227089883e0d787e23d0881a0ff899a0c081fd0d7ce0a3e08819089c2260ae835e23081fd0d7c29e36742270a78876089899a55b835ea0490a9089c84a927829e2c286b6193886a7548f420a0873e2f58225230cdfe42147fb0a79d6a87b9565191cbd61d3820e2af453f023829e124df2e8058dfa80743a7084859611b83a6085820e2f889ed0e9c08e166859613b8bd61078812124868e0a783a60eb9fce1919df1124c29e91e8abe16aa861107c29e8ff87faaa995650ebe0ca7e18dde37e9f89037c08203743a773e9cfe3779cf504cc1021478fba04c810265e8bce57383470af83460b2413304c801e04083a631982bd0e9c4ca040a28e040801e0e98a4a3f38bca10743a704084ca090801d04cc4ca04c8fa2020853d04cc3a604c8a4a30c8bca040841d0e9c4ca040a28d04cc4ca0e98bce040975a04c8ca90e9e6022f38c16040a87623083a504cc4ca9808c160408bee34690aa0eb8132124425b) (ReplayFast.packedGroup 6 0x214c31a5b2800a214965621583064f84857aaa8e425af485300296560c392e51a4ce3e4f9466f0028efa0af44bb19b84b918ac66614543a31a4862a0e84843002957520fc46e0c546bf1af81160c5483b0a882f519ac59227d4517145866a728483300299d11d2c00a1d2482b5198e3e518481f00295ee65e9291206c77628a47ff2e08ba60b2472b00287291abc00a9c1451f84e84e50e1c0060e18dde147402f00b86ad1fec02e683434700b834514dc02e14d42d300b82d11fbc02e5aa40f300b80f10f7c02e0f7471f00b871d142c02e14247eb00b8f7102fc02e02f447b00b8479195c02e19547e700b89951f8c02e71a473300b87310bcc02e0bc47df00b94d11c5c02e1c544c300b84c108ec02e08e420300b82011f6c02e64d47cf00b8881082c02e08247c300ba2511ebc02e2a347a300b8b39033c02e033477b00ba7f108bc02e08b45cf00b85cd143c02e143477700b92791d4c02e3a5474300b980d030c02e030473f00b9015136c02e136473b00b9c591c3c02e576470300b988507ec02e07e46ff00b90451bcc02e34546d700b86d51bac02e79c46e700b8fa51afc02e29446bb00b98051adc02e43b468f00b98551a1c02e2d8467f00ba7d119ec02e998466300b8be9196c02e8a3464f00ba171191c02e6b5463b00b9d0d18dc02e6de461f00b9b7117fc02e71245af00b9fd9169c02e7ae45a300b9f35156c02e80e454b00b9c4d14fc02e7d1453b00ba05d149c02e6e0451f00ba06d146c02e75e451700b9dc1144c02e74d450300b9ab113ec02e76b44ef00b9da9139c02e14644cb00b987912fc02e80a44bb00b9ce912dc02e7e844b300b986112ac02e60842cb00b82c9128c02e812449300b9f3d120c02e7f8447f00b9f3911dc02e6dd442f00b98c9107c02e76c440700b9a010ffc02e6fb43f300b9fdd0fbc02e6c643d300b99a50f3c02e71443cb00b9a650f1c02e7af43c300b9e050efc02e63f43af00b9b4d0e9c02e676439f00b98290e6c02e6e1439700ba0550e1c02e818401f00b8385002c02e007878613280090e1c54a3a2435f5e19ee50cac98252443274d187b29ba431700b89b90c0c02e01497ca12b84a10b1c02e92942bf00b80090aec2aaa7a42b3084829300b829109dd1d20e6831d098c582244423f08f857e96b425b31d83ba87641f300b9619079c02e09641071ff87e501acbbe07c40633b0803b1328ee9001c02e0189f4201a802e00e80627d0800681981061c38482682410700b8062145406b06a9c55018c02e01a9a0a00b80627158006819803a1c382b2109851900ec02e00e406300b806101bc02e145400700b800600ee04e0719b7d001c02e6df800600b81c27d0400700b81e600b80061099b7e01e803a0af81927158d4eab08952374826100ec02e00e9c56018c1926df403b00b83aa00e9a0a0189f4209d8515018c02e001803a6828062326a1f679083c67f990ea024406300b803a68280060eaa05a25b83ce790857632ba2c20e59ed500ec02e6df803a071a04d00ec02e6df83aa001807aa2080a20418b5a61f9882254892a816803a7d085160fb83c27f99e421aa958900ec02e0ea800661f988200e828e1389ec6046806215d92560e1a701018c02e00183aa00e828e1389ec6028807a041893a810895281688f67908a0a77faac23dd806e739400700b806200183aa0b1851d001c02e001851d0adc5fa061400700b8006079da0a01ac02e06d9b7d001c02e01881e600b803a0ad806276eaac210e83ca739806a181857615a9e427b180065108f4a8dba0590adc02e01882b668282ba0a1843a00b82c7146803a15a86050aec02e01882b668281e77f9802e0289dba40f865a7398076079873614642b700b81d2813406300b9c566df82b601881b6682406300b851e468802e146851e76ea05a01883aa0ee82ba790406300b9b7e018818e682406300b851a147806210382bb158803a181406300b9dba8169b7e018851e790a6da3d88f4e8db803a0f2a76d00ec02e00e42b700b9c56813819a6df403b00ea0690a7c02ea05428b23d8d190a1c02e147427f00ba05109ec02e3f6427700b83be0fc9e428cca05909cc02e992802e11f84ba1319abd09ac2122dd42672be88ad090c02e09042371328ef908ac02e20c422700b952907fc02e0b1412b00b9109045c02e573409300b82bd023c092023410309a86bd036e0f235b408f78c808e3e49931023c3e6465402f036808e040808e007811604a802e023801e06d822904ac7ce023402f04a808e007802e045c856045823609c8e1100bc29e04a808e0079b6a089863a00b412b023829e04a9ace215865e6da4103221875204a408f1e8808d00bc02e0a78f8667581b66d2408f023802e0a7810267d98e6197995213e81c26704103023829e04084fa06d8265040c1b60a781ce6cd408f09e808e6598276040808e09e996603784fa0a7881e6cd410309e84fa00b829e0708289023c27a1b9829e1e8808e13e81028daa412)))) (q (q (q (ReplayFast.packedGroup 6 0x145862a12e43af6759f1206e9b490d0c312294432308d821f1db9c7d040c1020d083d60879945097c6da22041f307c89e5096c2a2024807619341f31ed8609077c3d200141471628da104edc4667b818e6d841330cb8bda04587e503cc776274409b7d589027d940172098809002c1f2124800a1f6809a005818e03c409b00281f21f686be00581329a8825a1488576167857e0f784da0a3814602684a60f085a653c873a10f865e02f409b0ea813a84f954e13e851218e887e34b809a32da6ce3d88f0207787721468c864038e1a189425b1808131002c1321b883ca0028576180400b04c86e20f286be187801614087da19183b6097863624086020028522149a6ce3d88f6a3f0901255f8e42096425f005850204c828e10f865e0eb41f30058732139401704c801607c87da1fb86460c886be187887e328828e18083aa10a852218d87e2300890232c8c722638f623da8d8a3f09012348957e33f8e2e40341f306d87d9005c7da1fb86be07c8132001801609783ce187425f180856e09785263778635097c60215a8522097818e5d583fd0f3c602063856a17f425f180818e15a83cd07cce6e04c401704c8e6e04c80061f686be005868e09781f27b2401700585351fbc1320fe85351f6c7321f687ae1fb46e305386fd1afc6be1b8873304c860215a86fd1b8c99a139440710186e2152470702180911afc6be43188be327853a1c18d7e1f647071af90c622882fe22f89ce2718c9e3db882214e81321cc9c1a1c1473335f867a24187311afcc9e1afa1a223189c627389be34d87051d2ca6610186e229985491c1c2fe19e87da2418ea687887310f0c3c2129864518bc9c618b46e3069818e11d46d72e58b8a2e98fb51afc62e0afa30e08d462fa0a809114fc9660bf41f318382bd04cc1f204c84921eb831514ecc9e34d449300790c50f4c49214f8dfa14e43530d483d211f81be0fb43d307581ba11d43530f48406072842d005c4e61088015089c1a606f83c9042c226024810a08d822a0d4820e2b7435308985aa7cb81c26da422708987de1d64227089874a1af862e15480920d4a9ad18bc10a024862e0838b2a39086d51a1cede1b885dd18bc75a089452b154850e119cf061ca4227089855202486be0d4cc6e1a1422758d855208980b6119a10e16a422715486be049963614380922ef85a9042c6de14a82860898bce2cb809201d835204287062d7410b2cb89c618b81090d4cc122d48109089c6de14a82aa17e83520898316154817e438a7a22d7422714a809230ca9222cb82251fcc58e15442271d682250d4cbce14a82862cb800e0d4870732787050d4c6de0d482a6003852a2e68bce2e980924cf83162fb850a1548596438828634f86ce3b780391c8c4721b3e65600e467f0a5867e1b38b0a18f87f114ac11614a81162cb8bce329870747d83450d4c2aa024875204587220d4870601b436732c83ba0d94a5b2ee852d278c9e235989d922cc8b22b4830e49146131848a5916bde16210448316b83f223e8481124cde6377849100bc96200b82fd123cd9612344cb24082fd014c05262387621324b5f0a1a8920c540eb03a82fd2d6c4fe27548df23782fd1e5cd6a1e54b572d482fd27cc9f20bf459f16785860c54b3b17ea16206149a780283b2793400b00289a50a0c00a0a048db00288d922cc00a22c4b3700290b5119c00a119479b002879917dc00a17d4a5b0028a592cbc00a65e45ab00285a90abc00a0ab460f002860d2cac00a42749e700289e51cbc00a1cb45df00285dd0c9c00a0c9434b002834926dc00a26d445f002845d2c8c00a5704b1b0028f3d2c2c00a5884b07002a1192c0c00a7ca4aef0028ef518fc00a18f4ae700295ad0a5c00a0a54ae300291bd2b7c00a5e44adb002a9ed2b5c00a9c94ad300294792b3c00a45a428f002828d181c00a181460300286012b1c00a4364ac300296112afc00a5984abb00293c12adc00a59a4aaf00296652aac00a59f4aa700296752a3c00a5a04a83002958d294c00a4b14a4b00293c5291c00a5814a3f002967928ec00a4b24a330029685284c00a5a24a0b002969527fc00a5a349fb002969d27bc00a59b49eb0029481278c00a4b049df00292d1276c00a4b549cb00292cd26ec00a4a649af00292351d6c00a1d649a300296a5205c00a205480f002880d265c00a567498b0029591260c00a5654973002927525bc00a4f4495300293cd253c00a4f2494b002938d24bc00a4f5491300292091d5c00a1d5480b0028809204c00a204490b002969123cc00a5a648af00296091d3c00a1d348971dd89d9222dc3a0669f7103eca9603ea1a1221c7820af47971e58005220c9620bf46d7002a0dd07cc00a3be81e71b581e63bf81f121de30e0bf486f25ea43a0bf486b1019a161d781ed217ca66a37485b01b9cce0c548530028ef20af469335980050bfc85e002885265e885a0bf83061a442ff21692ee0bf93e9217c5fa214c852216c00a5968e3e59748571e38005) (ReplayFast.packedGroup 6 0x109840206280a20b3806e05a83d68bcaaba1c8867d0f5cb8e1ff827a0cb887ea7e870e88e8cda1c883d624c421f112808a04c8026193a32e1dc8ab2329832e123973613f8d7a299912a01280a20b38a5a08744df14a818512be0da068855e14b449f12b81b1126d4ae17d85ea2b7444b2cba7ae90083a709e866e1e283c9097c90e2b28915052c4e243882c1050c186149405f2ee8039000c3a609784de07a84fe13899ee66098c631e8e9234a811a12699e219099c6052800201781426468d76413a1be87783aa10a83fa67a99628d6867287b414b137825e07a98c613f99ee138998234a83a63a4811a12699e2329808a31e814a35d898e2678072679879a67a8dde67c844a67d414b0e9825e13781ea13f99ee3a484e266098c634a811a12699e20228ca65d3974a4158f2a0528762263899e677a40201c99e6a0486161af849e05a8b1507ac1ea0e944df0e984de1779931137c6960e98efe67b84de63145df13498c5112c25e5d383a65d287621da99de67182622bb8ec2160880e2818c0aa1a426b27682fa24b425f49499a1091cb2e16b41eb1999931078c0760b3401300485fa836824609281e2a46873607a8082096c236196401317e825a004a0da0928b122c38af208481ea8478c5a021808201d831613988b611285ee09a853e097827a622426b32484ba34c8cba5f6a27609a444b1818eae14b425b836824a07a818324a86b9004e0da09181e28d382a2096a91a0608012193425b09e85fa2a1879e096a0da091a34e24d85fa08d9b21096c25a0c5808283681e28d385dd096e0da091824a078a34ea4681261cd825a06080821cb856a042874e112493701d80fe10985ee431822d24ce25e6e648e321a8406145876247144fb2938a6a58a425f220825e00b87621d784fa7a546b31ac88e1118c462220492b24c92bd0cec33a0cd86ba24a89331d8875e7a7492b0ce83364af86b9246ca5e29a919d19ddffa1d89eb117ddb3606f99c10ebd2821d783ad0d7c35e00b442f10b8bd2246454733b85f510bcbd203c44132d58b461fb41b371e9c723779c7506bca8e8a58a45043cc0e2d580d204340f717a85da2a0405b06b8a2e10481b229780f669e81ca70d860618084260ea84426f89c8637d8c76722840a13a805903dc41206c8df23788dea03d9c8270c840f110860503dcdea37c8a2e299841206c8a5e03d86060719a5d03dc3aa03d9c2e18a843618e9c260c59bd234d8f5903dc3aa180840e10984ea110805a6f79a7203d9bf5104ca2e08981be06980ee70086061808de237a9a7669c84fe10f9a521949a6106cc3be10b8de237a841206681b263798da181860213f843e62d8652631441337a8de219d8a5e63d98b2643990a181860213a84fe10483aa24898ea63b80f715180f510bd8e206699110efc42e06683bd248d8be06698f107bc40607b97521da8baa1ac998d207dc02034891e1e0930e369881d247ca523698971246cb2e0248d96146c0860d145171468515149c3d22b985250d7c8820978a661d8835d241c7ee17fc5fe0bf44632998461240c77e1e289d923fcca2271a689186d67200980ba02c861a131a8c11f8caf22c387e123ec2fe2208452185a40123dccba01348f31df878a27a48e72f38b5630448e34388a190e8cc3230a83a1234cb7ea6d48cb14d89f1231cb5614d8c1122fce662fd8a61228c97a22841472ee814522dc78600248af2378a2522ac8de0bf45d347085d1229d08203f48a32378a1d157c80615742cf2e382cd1fcd7d2220406b0a980691a5c696002472f15887f11b5cb821b5432b2f68329010c72e07c403f00f80410abc5ea2cd42830a082ad21fc8f62a2482723d88c51fbc8f623447e723d88c90bfc96a0bf47e325682fd1f6c95e0bf47b729b82fd1e6c9360bf479324e82fd1dcc8a20bf476f22a82fd1cec93e0bf473324a82fd1b8c9220bf46db24782fd1afc91a0bf465f34082fd192c8a60bf464722d82fd18ecd060bf463725582fd18ac9460bf462724c82fd187c9420bf40e703982fd185cb4a0bf460b23982fd17fc8e20bf45df0a8864d169cbd60b2455f2fd906d136dd0a8d740c31d480c1051c33205144631369a3d0fdc3f615783e611842e736a82e5147d95a147453729e82fd149db9aa7c9c65146c51a633819a640451b06981be69a45177179b8a0639a15144c3060be8b210dbc36e0ee9e523779e55131c69aa1644972699dd911ec47a18584c61259afd13ed78623e8906662409b25882fe13e851202699b1144c8fa24199ad13ec96213e82fd005c016204450323e890288544fb7d999b623f9f5913bc9c6a6944a325884a20bf40e30388291136e0ae240a09d12bc18e21e44a300284a212d84ae5e144a313684a1132c4ca12844db6ea84ae7b944cb77684d26ea44bb2c1852d12ddb9e6359baa25884c9129e1020bf449329d82fd0ffc79213b864a12d43df11c83150f5c7a607c85de84d83250f4c79a07c43cf23c89ca3e688ad0f2e7ca1ab43c3)) (q (ReplayFast.packedGroup 6 0x588c3a0a890e60d6416330e8c322838daa05882c2308860605a83c26ae865905ac25611586ca1b08169095c69a1a9816b004a36104ee536024409708d8095031c21205a8661025c62e031809604b86be27185a62e8842228a40c7031805604b809618184ea2a587920af8bf2271879a1af8626008a58e051845607785a60aa813a0a9817a24aa1f238884c618841df2f587c1051c0b60cc8661031c9c632780222d740972718a85015c12e1e68792008805602580c61638269031c0560cd846e04b879200880961e681de844847211482560518646327858a20e862607e8bc603141470cd8145095c09604b879209541df00880960d9812e0dd873e0e184ee1e683a223c81dd0e8c12e00880961cf8376015838611b833616683a10e1c6462d740970d9805604b86be15a856e0e186461db80960f543870dd85ee015856a159846e0cd83a10d9c0560dd812e1e686be1e480221dc83662a1838615a88190e1c12e1e680221e483760e18452060438704b8792015858e08d81a10d9c56e16484522a18dc623c8851015c0220d980560c585820e143a320e86110e1c0220e8a58e04b87926c74367008837611285ee0d983fa184436704b86be00883a21128a8628a837617b836606080950d9c366171812e008844a0dd85ee1e68c9e119838614b880618443870e18e921999df9119d4d60c689e90d9c12e11280561e685720d98c9e116c236824a09a377a0950d9c12e1af80220e8844a2a18a2a2e8837617b80968d988b1025cba22dfa53607f405700883a201583de27d8c9e36040570dd805600883a217b8a862148eae184405700883a2116805610889f5015c45a1d880220e8852204b879a1e4858615e8a86371852e753999a7bd9c1278380560258365116c44a08480220e884e63278a8617b837604b86be0088d8232787a626182360fe8d120c9444b0088315108cc9e9a243ff1a099261bd9d410ddc37602443fb15a81760e88a850f5ca2a2a143770dd83aa04b879a1e4802208d875a1f543a327184e50e0c6aa1d54377021820e13b83760ea80220e0873e1398562181438308383760ea812e1e68792008a53608d87d60e886590ddc12e1e68792008826f08d83f509ac45204242632a5a53664a425714b81a1073cba20a98709060e7ae22c413b2e982a22b9412f04b802221f988a27189c21cf84e60cd813a15a856ea7e82ca1c18b8504ec60609e813905bd78a5d7818e5e7413b00884e605b813a008852e2148666219416f0cd807e03896e6028870ea7e413b00884e61de823604e414b1de848904bc12e32789c601c82d2209412f2f38b2e04b813504ec3363768506122880a30b8d8d04dc51a024412f03e80222d1a17a021813622e812e04e85ee0a2413b181843e4de8c421d0412f13985fa0848b462f38b2e0b187fe1c5a60204e8b3a181812e0f4814a1ff8212022816e3af82ce1e286fd05bc7126c7aa4e064843a26d9c3d052c8160ff413b13985ee158856615a8472710805e6c78ede0c98cf60359d2a06498d904dcb4685e808601c8c2e03e81da08182122f38022139877a1dd87161c2848903ec0220a140c748c80c606a81ce3a4990d031c26e3a4808b79b8269008cca6022800201ca402478844a0cb817200884fe03180fa1e686da99ca68a3db8a1a087a81103ec0c600884fe000a66e0cb808a32991e2900817201c844a86f80fa9a28f6e04e813618280ea28a8a861a741372e1813504ec13aa178662185860a03a80b20bf82ca1168b8e0a88a7e0a58236060413b05c84669a285ba16f837a0dd8b8628da1cd04cc60a03a837a23e40c7000a402329808a01c85fa2fb802213fa66e18591e286f80fa0cb8662123a2f203a849223f855206180b687c85b63af8039008c13a0cb808a32991e2000a40205c8072185a1be03e802213885ee10a83fa05b8132095a7de23780460e080c63088149095c32e2a1879e0bf85fe012860a2e184da127413304c87c2061413305c86162fc88de36a82fe8ad8a0219887fe355813105bc0020228ca6478832e86fa40201c813a00885ee10a81721de816d05cc02608187f505bc5fa185804618282fe124818605ac382052c80a18f9b1d008c13a329808a478844a03e832e01b816a00885fa1548bee000a402329808a01c861603e832e87c816e06184720178542052416f182849205c86b1008c026095872a0088c5a0a8816e12b4257024821f19385520a884dd05ac002900832e198413b000a402329808a01ca1be0cb80ea1984003000809104cc0b687c8296296861a060400304c8ca602291e2112a1be03ea32e2ac877208789c6009864e2e387fe09e832e0f58526138842217b842a0fe816a031852a8bcaaba00082626c7a18218f40031bf855e04e800206d8255157c82e24082fa0d2452b21f823623b80420e0880a6c7416b8ada1f22cea08605a82962968181149cb8e1ff827a009806e15490e287c852614a82960f49485149e2f21c88b390f5c27a0ea832e) (ReplayFast.packedGroup 6 0xc802209d80720278a4e29a94b5027c03202a40731c1803228988aea7485f22ba88ee1f9807230e8745023c032288803278f816e025800e00c802202385c613a809e04080da88581060ed9c91041dbf20639ad9040c36e71c819221e40db04aa671027c09602385c600384ea11b816e1c185ee00c8b2e02780da82085167108629036c3361ea832620a8106218a749027c00e17b8841023c00e17b8246023800e05b85ee00c80220409bda0529dda33c896e0558aa9023c00e159816e02585ee148803200880da0409de26f69d1674f8cb6027854e3dd8f0e0dc86721be808e765414b0a2862a466410305b809600385ee00c81020a2862a88583b64669bf1040c02200c800e17b809605b85662fb831e0528cf60f883ba2d586e25fc9e5a78b860e040414b025803205b800e17b852282a9e4e71c89a67b98cb6027854e3dd8f0e0dc8672023414371c81926ea40db00385ee091409700385ee00c857615c809629988ae0368182050a7122cb8149050c182003857600c809629988ae15883321c1838a05c8b2e1e782ba2ef8141060c00e15d80320258a6622b870605c816e1e78772478834505cc00e15d80320258a6622b8a4e2978c9e325864a09f877e2af416f299816300c88e5052ca6a2938a3e13e87aa14540db003857600c809629988ae15885720cc870617b8392335838e036a73a0528b5612e875620c86760af40db0588232036416329a8a4e2cb813728f83064ff413332784e502ad19a06c4097008800e15884e6327857215d870617b803202580aa0d388e2083a73902ac032238833202a82929ce4097003857600c856215c88e21c1802200385621398c9e0cc80aa050408f2cb8755010cbba337808d003c09604c85b600c800e010980a170810a008844e11487de01f87c6478817204d414347887f5003c162025813216d846e170980a00c80220f7800e060803218a83521b6804205b80220a181b6a0aa37605f80b205093863b7803200e849906dc0320d4804205b884a64a88d2286817e87c81432ee8cfa32f803a050400f058809604c85b611b85c200c804206d800e3309e2506dc032025813217085b611b980a060cbd636582d20b280929eb866205c81ce028821d05bcaea1ce800e2ac8091003c8261fba376003817d058c1320048091050ce220eb4133025813200883de05080220c5833600c804201fa6861fb834e099861e239833e01f80420d8805e14b82ce2fd8eb62354133050807e2f5802220f803201083de143831605c8596011816299c807204c8109058c50e00c8042058907e05ac05e1f4416300c87722998321050c0220c580321658121025c02200c8142025414b33185fd050c07e04bc3161638121025c33200c804200891e20c5858e02587f602a8121025c02200c8042478883e0cc810a0de8c462ef8135023cbba13d40433278c960cf403300881420a1809617b80320528c06023877a01085ae432823e0218891023c142025812e1e68792008808e05a8ea2160816105ac57a19a41633a887ea135856e1d883fd040c6a21d5408f008812e1e4879a0408ea2025808e135856605084e5023c032052810230187a60238afe2be8a9e2e58b9a0ba81fea488685023c12e1e4879a00c802204080421af86261fa808e0ea8bee1d7875613187b9040c3aa00c8142010812e2fb879a1af8792189802205884ce0e08101058c142025802215884e5052c12e00c86269134143008812e1e4879a00c804202585fa04e84ea1cb826904ec31617b875a16a81ea06d85ae6d783e66ab40c70558949025c09617e8031025c0c604e812e00c8bce010849214d80220a18096061808a05082fa87989e22479c89031c0322f3877a008a69a0318315051c24e2c58e6600e41432528aba54b8a49031c12e00c853612486be1e4860617e809206180c6a0a413b04b8032124879217e81861df86fd02dc7821a440971c584e5015cc7610240432cb80330dd8032060802204b87921af879a015809600c87722f58a961398a86010845605185a62fc8ba22e9953228a404300ca7ae00c812e1dc8a862fc802202584e60a18bd62a580561e686be189874e1a881de1ff87160f4845900cc12e01080321ed813900cca8627080322e382c900cc0422a189c204b80560258032008816e13987920b28ba654c823605040430108056008809630b814a139404304b864a2a1805600880960a1860613980321af87922de8b7e2e0809202d8a2a57581626c7823601041630088032015812e1e686be1e4862605a40b704b864a2a18bf200c80561e687921898022049817a02da1f211589b2058416f1e482621ed8236061816d05acbf20a5880a3b083ea05b841a1a8905d058c022096403300c827a2a1403304b87b604e82a204b8c3a19180322bf8aa20b9403308d812e1918c3a30c87920a88096015879a1af8626008816205a95d62cf825600c862219642573088eca0bd416b008812e18987921af879a015809608d8646))) (q (q (ReplayFast.packedGroup 6 0x2c00a0038103006a1a9003c00e002801a143806e03094ae02882f1030c5ea17685e629a81d60728df22608ad26399bca10d859d01bc01a7dc81c66cd400f002801a7e4888a0068195002c00a01b800e2f682360308a6623140c32d085e200686b670a8e4e0678049002cad601b800e2d0865601b8c9200386d62db8bda0068e820ca82a2002886e2998101002c17e0288156002400f006800e0c58002036400f2f6801a1dd89d2054800e01c90e2048400f054801a2f68776274806e14b80c2003812232e8dc690b40c313c8bda1de80c1054c01a2f68776274806e13c862a04eca6601e406f006806e03e4113006842a0a38105042c01a00884f2275407b006807a17383f101ec01a01e8666765407b00685cd00acbca78988c5009c60a14f401f00a805e420401b00780320e985362cb8026006810a01e8d7a25f8355042c01e00c884e1a3401b00a801a5b9407b04e83a614d8a7217e8b2e009810a71083aa0078032054807a1098166263815a69f9c6e0449be5056c0b2064839901ec13a009807a05683a62cb8bda2d18345056c3a605491ad01ec07601e86f20c5415300983a6302805e0b181e2024413b0e985362cb8026710801e00c85ee14386e604e8c0a0b1868e024884e01781e104ec01e0e985362cb802671085ee29c85fa042813a70e81926cd413b07081aa69f410b028a33a5b940bb47e830626b402700980ba0e98b2e17e853600780321a3810a0a284ea04e8605044c112704412705f86ce0b840b320d88721e080b20be894902cc15a0548a49009c0ba0e98b2e17e8a7214d801e05c82860c5818221381860498596163817e91ca11200980b21d39d76789417317b818605c86fd060c1fa05cc0c60be8901045c77e1e289f902ec32e0e98b2e00780320b1868e02481160a98b862138d7a13f855202c80ba4cfa32e017a15105ac0ea0bc41672f6801e00c868e1dea699058c27a06140e703982b102bccea102401f02b801e01bc28601b8bda230401f02b87ae0078315055c78e05240af02b8fca02fc00a1e382c60a8814902bc15602b823613040af05584c22cb816217e8bee05583022d3828e302814a1e3800a10e82f202b80be05189b5058c156139415f35a8855055c01e0558ad6050856615b815e08d8bda050853617e87fe9d28ede2be8e623f5848630b9e2608e85461ba415f00e81570078241052c3ca2cb8089050c602024820a1f341370b182aa1e8875104cc7ca1ec8971047c07e046c412304410f27584161f641070088b5903dc76683e8cba18c995a03d89d5040c2723bf847903ec0fa27540f700884e5036cbda03c40c71df878a24b40a71db8881025d7da32e8eb23b1833a2eb407321d85fa2cb804200c8a66025814ea7488360348072884874901cc8762cb807e5b9803201085fa025814ea7480720328bda0298c9e22540a700a807e05a87ed01cc0722cb88362998bda898810e217840e7dc409721d8a6617e8b2e2ff804200c802202980da025907e23387ee061807e0318549036c02a0cc8036006833605e96e67019a6e6f69c7a6fc9d6e64140a73278c962ce81b1025c87629985fa2fb80320328042025806b2f6a9d28dd897a2bd80ba23a817a2dd81260aa832a3898e8601a81f202940cb2f68d7a0bb409717e8042061803221d8a661528b2e2ff809601f80c72079905025c42e1fb407317680f617a80c501acbaa3ad8815010c00e1c1806a15a804201c809621d40a77ee84be1da9ed1025c02202381321fb408f00c8d9501cc0421c1803201c8d961f94073058804301a80722998a5e29a8042192879e2ab81760c193ed010c07201a8706010879e246834e05981ce1694043023803200380722998a4e29a806a15a857e025870617b80221398d7a21b94b646c80a6010852e04083f64ff815e3df40a700886e209b408f0038072299862a01a856a15f82360af81d26668762688407308d800e01a856a15f8032428839501ac08e041806a00c852e71f81926ed406b003808e02985ee1848032003808e029810601c85ee01a9c4218a814233ca4e901ac032003810601c80ca02585ca008888e01a8cf60978fd24198e1635687de036849501ac07218786e203982120338706198829201188be0d3a5be01a4107029808e00c8a662938a6a22b8135040ca6a293830628f40a700385ee1c1807284580a608c80fd01cc09600c8022040810688580720679bf26f69c7a71d9c060ed837d01cc0320418072325808e003833611c85661ff9b22155852d041c10202380322998a5e2938a6a22b812a5b54103023809600385ee00c80220408a662938a6a22b94b6041811a06f9a520ed9a55046d91663a98ee8b183b263e410706681a62c981ea8b198e5040c09600384ea01c85ee00c80228859c02471810604683b60529bd901cc08e025800e17b8032008807213a8102885831e70091c6041811b56a811e0469a6d040ca662938a6a22b94b628f87ea027c7825c44073023809600385ee) (ReplayFast.packedGroup 6 0xc01a0e9944a0038002006802a00881060058a66007804a02681ba12d401f005802a0e9801a00380221fe8082275884e14c80ca5b980522d1a32d005c02a09e83a6006800e00887fa02089d62138b9e2f2853249c86d28e6810a041832e0328bee00d80021298b5622087e2017801e049805a062840200f801616c402b01e800e0e9804601f801a00d802a010856e03e884e1048689014c3a62fb801a0079269011c02a00d800e000801a0118042275888213a8a66027809a04b83da17a845226b404700d801a167856e048402b00d800e000801a139831621380522998062220805600a8516028876201140630e98a662d5803600385ee05b805b016801a00383a60328bee01a405300380360c585ee01684e6213801a0e980ca2fb80627108b56014806b14c81121fe40530e99c422d5805a006800e0328bee015807e03f80520074063003831600d80020068062220805600a88e1018c01a00da216003831617b827a02780d602e405b0e98bca000801a2328a66710809e88580d62179249015c00e00d804200885821668315011d1c62484037006806200d8a66016886e058403700680360ab86066c980460649c29011c036181801a00082ae0189f6ea03982e00380fa35e884e143816209e806900dc062006800e2f6807200d403f00fa7da011403701883aa00d816201682360038002006898e0d88a926eda0ae04184ea77980567bb4037006800e0328bda0ea80622fca9d221ba3768ca827a29988ee213817a00d806a299800e000801a26383622a49bb682b810613a8cea779840a7bb4063018823601b80620068086025850e7dc85da17a82ae260827a0388009025c01a021839601b800e041860610e9de6194a00d021c06e01880022998a6a0719bbe0e68e026cd860610e80ea6da882e2b382f101bc06e018800e000801a008810a1188aee0d7406f018801a08d866e1998845018dd0a0068bca01b876602a80ae0188086299811a02f408701880ae000801a2208772025406302b800200680a602b80aa01b8bca742800e29980be0088086147800e7428bca02a80ae29980be008800230f8cd202c806217284520ab406329980ae02a801a01880ee66c40b31bc84e5018ca6602a801a02b80a201b800e13a8b2e17e88e202c806271f40bf000801a2e789d21fc84b62e8818e07b40af00680ae01f815102bc01a02b8bca03c40af01b87662f2801a04640ab01b82b5025c06e1d9800e008851e000801a104890501bcbca003801a25ea162274884e047801a2f2806e36e8b0101bc06e006806286a406f17e8b2e742800e8588d7a373806e18183aa13a80aa299801a025886a034813223640ab000801a2d588a9025c00e0068bca25e89d2008800214580962858b560bf4097000801a2638a6681f9b8a7b480ae771406f003801a2f2897a2748022858884e1438d422eb8a9e142402b1618041003c00e04d828e02f802a2d3816900ac1360a380be1098142000801a08b86ea139856e080400f04d81420a380020068a66003842600a856a15b8efe02a402b04d828e00384262998002006899a128400f299800200684ca04d828e006800e140843a2238a66000802a173848100ac1360a3801a003850210e8a6600690ae13485ce765400f299800e00a8136050856e000801a156853a09f402b299800e006802a14e822d00ac01a77584d26e7400f0068679002c30a0c48911000c0020068129000c00e00e810200a8002003800a00e801a0328c9201b843e181807a0108cba37288f616788a101bc00a01e806e111862a1f79c4101bc01a06894ae030806d01ec01a0364003002801a00080de1fe402b003800a2088b4200a852e01e828e079407b10f8432306402b0038c922f6803a78988c9003cc92003823601e882200a407b01e800e08d8bda006807301c80f101ec00e08d8c9232e8029003cbf63248bda002800e32e807a1438a9a2eb809610c83163aa8f35025e796003407b32e8079003c00a0038c4a143807b10fa21d003c00e2e982c5003cc92002a2361bb8d7a343843e079400b006800a01e8ad602580ca003844203d810e18a80e614c89d61fe8c92044c07600780fd043c4420a240f718d8ae2710400f006800e1c040a310182260ef400f025807a002800e18180a200682363c2a91e2d5810e3258f6601040a3003801a299a21603588f1003c00a003811204e400f002809617b807a006865e08d85fa00380a206180f601640a301e82362d5803a2b58bda006897a21b88a28ca89d23ae8eb21db82122a68159027c01a88f4097002828e11088b501ec07a1e182bd01ec00e2938a6a04082be01e809e28f407b002811200680ca01e81020038a6a2938a6687d80a21b1815617baa76139828218e865e2f6897a21b89d20258dce1db873a0848a9a2ee815b249a1f22e14157006860652d858621b40a30068442028862a03980fe054c0761fe407b0038a662938a6a040801a2288a3e2219711003c00a0448079)) (q (ReplayFast.packedGroup 5 0x3ab89961efa4fe2b689d9007c00e3ab8a5e91088022908db22838021002c5fa24b8e3e25b4007003800a00e801e00d8bfe00f804a01a892e38e894e0018b2e24480c6025834a12c89a9001cbce2fb829a01880c6001404b003804a007c00a2cb89de00e801d00dc00a2d1803a00d800e012e986002403f00382da292403b17e800b0038002282800e29780022ec803a002831200f89da27ea3fe0da8bde05389964078fea92d403f003800200489a1002c00a0c2896e9eb803500ec03a0c28a4900ecaaa0d0aaaa3908aa5004c04a00e801228e8e46276401300e804a004806e00e804a00485fa27240130048092081821600e804a2b1830a00f8912294824a915889d004c03a01289ba014800e00e804a3a6845e42e8ffe02482060858ac6004880e3c190c20338d722764053012803a24496de022404b9eb804a014800e2cb800228240530038a5e0c2803e9d58b1e407a24e8ee8052015806a5ff892d015ce9a0a8a3fe86d817606b40530038b2e0008995012c00e2cb8a320c2803e2538aa68ff8176262822227f403f0038bb225da77500ec03e17e803900fc00e00e803e012a79e0888312260404b3a682520c483cd00fc312282403b0038e9a007803a00f804700086ad00fc2fa980803724b8e3a253401f0be896d006c00e00089f9005c492239400f0038046003801a0c68015006c00e2cb830e00f400f006830e003401b007803601585fa00640379eb8e46014401f0c6800d006c00e0c18035003ce3e0124003021800208d8d66003801a2428a5e01c801e8074073006890a01c801f007aaaa1c989c901cc07208da00e00c8082242801f38e8a31003c00200382361c6871d003c236000822a021800e506830e4c9821a57a952e5c3801e024400f0c1800d021c30a29580862cc8d665ff4087021831a295808e07da756277aaaa284408f4088ffe045a315021c31a25b40030238002025802a0218235000c096023831a183803a1d3a3220009389025c08e08d8096021807205740972cb8bfe023874e00ea322391805228482da253408397791f60208615023c78a0af408702391f5000c0021444083000988901fc002076407b000885901cc002431406f0008b2101ac0022c64063000a225017c0025f3405b000a689015c0024bd40530008b69012c0022ad404700089ed00fc0024bf4037000921100ac0024318795008c396a9d90a1007c23291585d1006c952003c0020038aad005c0025bb400f0b68909) (ReplayFast.packedGroup 4 0x175800a0c18f1a0c392160058cee76d40130038a5e001800e02d80061e080060068036001800e004801a008847600c855a00a84ea04f801e00940230018032017800200a803a17b8b2e710802200b403b001803717a847d009c01a00983c500cc00600a80423278059009c006003802a11aa7723488d2e429807a41a85ca8df401f001806600a8f763f185ea11f84fe1078c8e3918899006c012007800e001800217a8b56124801a00a80321e08f1a33880261cc86de001800e9dc909639f87820008bce8bc802a1de8b2e17a8bee0028bc20a68b9a024807600d84ea17ba73a22980fe3df85c63af8146204403700385a212a839e26483ed009c0022f3877a2d5800a009817e1bf401f007807d008cc92013401f001800e004801a00a8032359801e00887820a782dd008c0022cb800a0018306811401f001802a17c80022f38bee2d1a75208582120738061006c00e0018d9a17a8f3a8df401300180022cb800a0c38306480400b17e8003000800d001c00e0028006a61800e00480060b5800248c401300380060b58b2e011400b0068bfe00182d62cb82fa01b4007002801a003800a000892e0038002001823600489a20078ac22978a0a2ec8bde4078f8a))))) (ReplayFast.packedGroup 1 0x617e8001001c2360af877e0014003052800e00180022cb801254b8a5e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3115:=zu 60 0 [61,44,28] (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3708:=zb 41 1 (by decide)
  intro h8 h16 h26 h29 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u122 := (R u58 (m.sepC 57 (by decide)) 58)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31047 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 2 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1018,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1018,Z1018⟩,⟨Z1617,(zp false [20,29] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2456 u64 64),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z189 u72 72),(zp true [11,62] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1136,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1136,Z1136⟩,⟨Z1853,(zp false [3,6,30] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2664,(zp false [17,18,20] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,14,22] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1251 u72 72) u120 120),(zp true [26,31,37] [] 0 0 (by decide)),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2026,(zp false [3,29,39] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2859 56),(zp false [18,20,27] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,37,62] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1420,(zp true [38,41,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3319,(zp false [23,24,29] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 51 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1034,(zp true [19,22,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1653,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z1653,Z1653⟩,⟨bk113.1.1.2.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z260 8),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1160,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z1878,(zp false [3,17,39] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,19,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u58 (R u26 Z1314 26) 58),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨(R u8 Z2056 8),(zp false [3,51,53] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u58 (R u26 Z2962 26) 58),(zp false [18,29,53] [] 0 0 (by decide)),(R u58 (R u26 Z2962 26) 58),(R u58 (R u26 Z2962 26) 58)⟩⟩,⟨⟨(R u26 Z894 26),(zp true [14,19,26] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1447,(zp false [3,20] [40] 1 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3465,(zp false [23,29,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1091,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1091,Z1091⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [29,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z349 u72 72),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1183,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1183,Z1183⟩,⟨bk109.1.1.2.1.2,(zp false [3,20,27] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [11,22,38] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1371,(zp true [31,38,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R (R Z2098 u72 72) u120 120),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),(zp false [20,23,53] [] 0 0 (by decide)),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z970,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z970,Z970⟩,⟨(R u29 Z1523 29),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3540,(zp false [23,53,54] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 3 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.2⟩,⟨Z1108,(zp true [19,41,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1776,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1776,Z1776⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1199,(zp true [22,37,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1980,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z1980,Z1980⟩,⟨Z2832,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2832,Z2832⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [11,31,37] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1401,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1401,Z1401⟩,⟨(R Z2205 u122 122),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3246,(zp false [20,29,51] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z996,(zp true [14,31,37] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u29 Z1584 29),(zp false [17,24] [40] 1 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3633,(zp false [24,30,53] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 44 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1022,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1022,Z1022⟩,⟨(R Z1621 u93 93),(zp false [20,54] [40] 1 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2483 u80 80),(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z194,(zp true [14,47] [32] 0 1 (by decide)),Z194,Z194⟩,⟨(R Z1144 u70 70),(zp true [21,26,37] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1862,(zp false [3,6,54] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2677 u120 120),(zp false [17,18,30] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z500,(zp true [11,14,37] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u29 (R u26 Z1261 26) 29),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2035,(zp false [3,30,33] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R (R u56 Z2865 56) u64 64),(zp false [18,23,27] [] 0 0 (by decide)),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [11,38,62] [] 0 0 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u26 Z1424 26),(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3335,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 2 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1038,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1038,Z1038⟩,⟨Z1660,(zp false [24,53] [40] 1 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z308 8),(zp true [31,35] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1166,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1166,Z1166⟩,⟨Z1882,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z565,(zp true [11,19,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u26 Z1318 26),(zp true [31,35,38] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u56 Z2061 56),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,39,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z932,(zp true [14,19,38] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3491,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,(m.conC 1 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z88⟩,⟨Z1096,(zp true [19,35,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1742,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1742,Z1742⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1187,(zp true [22,31,41] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1950,(zp false [3,20,51] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2785 u126 126),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1388,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u58 Z3176 58),(zp false [20,24,30] [] 0 0 (by decide)),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z981,(zp true [14,22,37] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R u26 Z1532 26),(zp false [6,23] [40] 1 0 (by decide)),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3575,(zp false [24,27,30] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [11,26] [16] 1 0 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1112,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z1781,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u56 Z1208 56),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1991 u70 70),(zp false [3,24,51] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2836 u120 120),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1408,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3260,(zp false [20,30,39] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z1000,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1000,Z1000⟩,⟨(R u29 Z1588 29),(zp false [17,51] [40] 1 0 (by decide)),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨bk109.2.1.2.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3654,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 1 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.1⟩,⟨Z1026,(zp true [14,47,62] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨(R u16 Z1628 16),(zp false [23,29] [40] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1148,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z1867,(zp false [3,17,18] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2681,(zp false [17,18,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1304 u90 90),(zp true [26,37,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,41,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1428 26),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3372,(zp false [23,27,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 1 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨(R u29 Z1044 29),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1669,(zp false [27,29] [40] 0 0 (by decide)),Z1669,Z1669⟩,⟨(R u113 Z2521 113),(zp false [6,30,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,(zp true [31,41] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1175,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1175,Z1175⟩,⟨Z1886,(zp false [3,18,27] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2745 56),(zp false [17,23,39] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z589,(zp true [11,21,37] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R u58 (R u26 Z1323 26) 58),(zp true [31,37,38] [] 0 0 (by decide)),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨(R u56 Z2066 56),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z957,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z957,Z957⟩,⟨(R u29 Z1468 29),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3500,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 2 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.2⟩,⟨Z1100,(zp true [19,35,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1768,(zp false [51,54] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u8 Z359 8),(zp true [37,47] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1191,(zp true [22,31,62] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1962,(zp false [3,23,27] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2796 56),(zp false [17,27,54] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,26,37] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1392,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3234 u64 64),(zp false [20,27,29] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z986,(zp true [14,22,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(zp false [9,20] [40] 1 0 (by decide)),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3613,(zp false [24,29,30] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z175,(zp true [11,35] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1122,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1122,Z1122⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2628,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z1995 u70 70),(zp false [3,27,33] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2843 56),(zp false [17,39,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z764,(zp true [11,35,41] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1412,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3300,(zp false [20,33,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z1004,(zp true [14,35,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1603,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,17,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3675,(zp false [27,29,51] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 10 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1030,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨(R u16 Z1639 16),(zp false [23,51] [40] 1 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1154,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨Z1874,(zp false [3,17,27] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,19,26] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1309 26),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2051,(zp false [3,39,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u58 (R u26 Z2950 26) 58),(zp false [18,27,51] [] 0 0 (by decide)),(R u58 (R u26 Z2950 26) 58),(R u58 (R u26 Z2950 26) 58)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1432,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1432,Z1432⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3437,(zp false [23,29,30] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 4 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1072,(zp true [19,31,37] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R Z1675 u80 80),(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z345,(R (zp true [31,59] [16] 0 0 (by decide)) u124 124),Z345,Z345⟩,⟨Z1179,(zp true [22,26,31] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1890,(zp false [3,18,51] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2754,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2754,Z2754⟩⟩,⟨⟨Z605,(zp true [11,22,26] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1360,(zp true [31,37,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2077,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨(R u58 Z3067 58),(zp false [20,23,29] [] 0 0 (by decide)),(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨Z962,(zp true [14,21,37] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u29 Z1477 29),(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3519,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1104,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨Z1772,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1772,Z1772⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z363 8),(zp true [38,47] [16] 1 0 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1195,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1195,Z1195⟩,⟨Z1969,(zp false [3,23,39] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2827,(zp false [17,29,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1397,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1397,Z1397⟩,⟨Z2196,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2196,Z2196⟩,⟨Z3239,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z991,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z991,Z991⟩,⟨(R u29 Z1575 29),(zp false [9,53] [40] 1 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3618,(zp false [24,29,54] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z182,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z182,Z182⟩,⟨Z1128,(zp true [21,22,37] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1833,(zp false [3,6,20] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2646 56),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z455,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z455,Z455⟩,⟨Z1229,(zp true [22,47,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2020,(zp false [3,27,54] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2850 56),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,37,38] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1416 26),(zp true [37,47,62] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [20,51,53] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z1008,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1008,Z1008⟩,⟨Z1607,(zp false [18,39] [40] 1 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3684,(zp false [27,30,51] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 3 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.1⟩,⟨Z1019,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨Z1618,(zp false [20,33] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨Z2475,(zp false [6,20,39] [] 0 0 (by decide)),Z2475,Z2475⟩⟩,⟨⟨(R Z190 u72 72),(zp true [14,31] [16] 1 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1139,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1139,Z1139⟩,⟨Z1856,(zp false [3,6,39] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2670,(zp false [17,18,23] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,14,26] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [26,31,38] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2028,(zp false [3,29,51] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R (R u56 Z2861 56) u64 64),(zp false [18,20,29] [] 0 0 (by decide)),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [11,38,41] [] 0 0 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1421,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3320,(zp false [23,24,30] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 4 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R u65 Z34 65)⟩,⟨Z1035,(zp true [19,22,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1655,(zp false [24,27] [40] 1 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z263 8),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1161,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨Z1879,(zp false [3,17,51] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,19,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1315 26),(zp true [26,47,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u56 Z2057 56),(zp false [3,51,54] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u58 (R u26 Z2965 26) 58),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),(R u58 (R u26 Z2965 26) 58),(R u58 (R u26 Z2965 26) 58)⟩⟩,⟨⟨Z906,(zp true [14,19,31] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1456,(zp false [3,23] [40] 1 0 (by decide)),Z1456,Z1456⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3467,(zp false [23,29,54] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 3 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z1093 u93 93),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u58 bk49.1.2.2.2.2.2 58),(zp false [6,51,54] [] 0 0 (by decide)),(R u58 bk49.1.2.2.2.2.2 58),(R u58 bk49.1.2.2.2.2.2 58)⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1184,(zp true [22,26,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [17,24,54] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,22,41] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1383,(zp true [31,41,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R (R Z2099 u72 72) u120 120),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z971,(zp true [14,21,62] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R u29 (R u26 Z1524 26) 29),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3543,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,(zb 62 4 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z139⟩,⟨Z1109,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨Z1778,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1200,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1200,Z1200⟩,⟨Z1981,(zp false [3,24,27] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2833,(zp false [17,30,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [11,31,38] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1403,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1403,Z1403⟩,⟨(R Z2206 u122 122),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3252,(zp false [20,29,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z997,(zp true [14,31,38] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R u29 Z1585 29),(zp false [17,27] [40] 1 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3635,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 44 4 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.1⟩,⟨Z1023,(zp true [14,41,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨(R Z1622 u93 93),(zp false [23,24] [40] 1 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R Z2484 u80 80),(zp false [6,23,24] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1145 u70 70),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1863,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z1863,Z1863⟩,⟨(R Z2678 u124 124),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [11,14,38] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1296,(zp true [26,31,62] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2041,(zp false [3,30,39] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),(zp false [18,23,39] [] 0 0 (by decide)),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,41,47] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u26 Z1425 26),(zp true [38,47,62] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2241 107),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3337,(zp false [23,27,29] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 53 4 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨Z1039,(zp true [19,22,62] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1662,(zp false [24,54] [40] 1 0 (by decide)),Z1662,Z1662⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zp true [31,35] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1167,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z1883,(zp false [3,18,20] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2731,(zp false [17,23,27] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,21,22] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u58 (R u26 Z1320 26) 58),(zp true [31,35,47] [] 0 0 (by decide)),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R u56 Z2063 56),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z933 u90 90),(zp true [14,19,41] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1464 u124 124),(zp false [3,39] [46] 0 1 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3495,(zp false [23,33,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 0 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.2⟩,⟨Z1097,(zp true [19,35,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1754,(zp false [39,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u8 Z356 8),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1188,(zp true [22,31,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1955,(zp false [3,20,53] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [17,27,39] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,22,62] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1389,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3182 u64 64),(zp false [20,24,51] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z983,(zp true [14,22,47] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1534,(zp false [6,27] [40] 1 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3578,(zp false [24,27,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zp true [11,26] [32] 0 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1113,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z1782,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u56 Z1210 56),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1992 u70 70),(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2837 u120 120),(zp false [17,33,39] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z724,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z724,Z724⟩,⟨Z1409,(zp true [37,38,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3261,(zp false [20,30,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z1001,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1590,(zp false [17,53] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,17,29] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3656,(zp false [27,29,30] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 2 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1027,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1027,Z1027⟩,⟨(R u16 Z1631 16),(zp false [23,29] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(zp false [6,23,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,62] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1149,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1149,Z1149⟩,⟨Z1869,(zp false [3,17,20] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1305 u90 90) u93 93),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2047,(zp false [3,33,39] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1429 26),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3375,(zp false [23,27,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 55 2 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1046,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1046,Z1046⟩,⟨(R Z1672 u80 80),(zp false [27,30] [40] 1 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2522,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩⟩,⟨⟨Z342,(zp true [31,41] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1176,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1176,Z1176⟩,⟨Z1887,(zp false [3,18,29] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2748 56),(zp false [17,23,51] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z593,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z593,Z593⟩,⟨(R u58 (R u26 Z1325 26) 58),(zp true [31,37,47] [] 0 0 (by decide)),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R u56 (R u8 Z2068 8) 56),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z958,(zp true [14,19,62] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u29 Z1469 29),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3501,(zp false [23,39,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1101,(zp true [19,37,41] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1769,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z1769,Z1769⟩,⟨bk113.1.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1192,(zp true [22,35,37] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1964,(zp false [3,23,29] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2797 56),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,26,38] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1393,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨Z2155,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨(R Z3235 u64 64),(zp false [20,27,33] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z988,(zp true [14,26,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1572,(zp false [9,23] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3614,(zp false [24,29,33] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z176,(zp true [11,38] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1123,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1123,Z1123⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2634 56),(zp false [9,29,53] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [47,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 (R u8 Z1220 8) 56),(zp true [22,41,62] [] 0 0 (by decide)),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1996,(zp false [3,27,39] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2844 56),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,35,47] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1413,(zp true [37,41,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [20,39,51] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1005,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1604,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1604,Z1604⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3677,(zp false [27,29,53] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 48 0 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.1⟩,⟨Z1031,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1031,Z1031⟩,⟨(R u16 Z1642 16),(zp false [23,53] [40] 1 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,23,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z244 u70 70),(zp true [22,31] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1155,(zp true [21,35,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1875,(zp false [3,17,29] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,19,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1310 26),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u56 Z2052 56),(zp false [3,39,53] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u58 (R u26 Z2953 26) 58),(zp false [18,27,53] [] 0 0 (by decide)),(R u58 (R u26 Z2953 26) 58),(R u58 (R u26 Z2953 26) 58)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1433,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3460,(zp false [23,29,33] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1084,(zp true [19,31,41] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨(R Z1676 u80 80),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.1.2.1.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z346,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z346,Z346⟩,⟨Z1180,(zp true [22,26,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨bk45.1.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2759,(zp false [17,24,27] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z606,(zp true [11,22,31] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1361,(zp true [31,38,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2080,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨(R Z3077 u64 64),(zp false [20,23,33] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z967,(zp true [14,21,38] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u29 Z1489 29),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3521,(zp false [23,51,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 6 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.2⟩,⟨Z1105,(zp true [19,38,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1773,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1773,Z1773⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1196,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1196,Z1196⟩,⟨Z1970,(zp false [3,23,51] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2828,(zp false [17,29,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1398,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1398,Z1398⟩,⟨(R Z2202 u122 122),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z3241,(zp false [20,29,30] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z992,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z992,Z992⟩,⟨(R u29 Z1576 29),(zp false [17,20] [40] 1 0 (by decide)),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3619,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z183,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z183,Z183⟩,⟨Z1130,(zp true [21,22,38] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1837,(zp false [3,6,23] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2647 56),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z459,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z459,Z459⟩,⟨Z1232,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1232,Z1232⟩,⟨Z2021,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2021,Z2021⟩,⟨(R u56 Z2852 56),(zp false [17,53,54] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z776,(zp true [11,37,47] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u26 Z1417 26),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z1009,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1009,Z1009⟩,⟨Z1608,(zp false [20,23] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3686,(zp false [27,30,53] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 42 2 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1020,(zp true [14,41,47] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨(R Z1619 u93 93),(zp false [20,51] [40] 1 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2478,(zp false [6,20,51] [] 0 0 (by decide)),Z2478,Z2478⟩⟩,⟨⟨(R Z192 u72 72),(zp true [14,31] [32] 0 1 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1142 u70 70),(zp true [21,22,62] [] 0 0 (by decide)),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1858,(zp false [3,6,51] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [11,14,31] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [26,31,47] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2029,(zp false [3,29,53] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R (R u56 Z2862 56) u64 64),(zp false [18,20,51] [] 0 0 (by decide)),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1422,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3321,(zp false [23,24,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,(zb 51 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z35⟩,⟨Z1036,(zp true [19,22,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1656,(zp false [24,33] [40] 1 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.1.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1163,(zp true [21,37,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1880,(zp false [3,17,53] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R u8 Z2058 8),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2999,(zp false [18,30,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z930 u90 90),(zp true [14,19,35] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp false [3,27] [40] 1 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3488,(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 4 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.1⟩,⟨(R Z1094 u93 93),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u58 bk49.1.2.2.2.2.1 58),(zp false [6,53,54] [] 0 0 (by decide)),(R u58 bk49.1.2.2.2.2.1 58),(R u58 bk49.1.2.2.2.2.1 58)⟩⟩,⟨⟨(R Z351 u72 72),(zp true [31,62] [16] 1 0 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1185,(zp true [22,31,37] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2783 u120 120),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,22,47] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1385,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1385,Z1385⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,24,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z979,(zp true [14,22,26] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R u29 (R u26 Z1526 26) 29),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R u29 (R u26 Z1526 26) 29),(R u29 (R u26 Z1526 26) 29)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3572,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,(zb 62 5 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z141⟩,⟨Z1110,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1110,Z1110⟩,⟨Z1779,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z369 8),(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1201,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z1983,(zp false [3,24,29] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R Z2834 u120 120),(zp false [17,30,51] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [11,31,41] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1404,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1404,Z1404⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3255,(zp false [20,29,54] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z998,(zp true [14,31,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u29 Z1586 29),(zp false [17,29] [40] 1 0 (by decide)),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3641,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 4 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1024,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1024,Z1024⟩,⟨(R Z1624 u93 93),(zp false [23,27] [40] 1 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R Z2485 u80 80),(zp false [6,23,27] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1146 u70 70),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1864,(zp false [3,9,27] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [11,14,41] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1301 u90 90) u93 93),(zp true [26,35,41] [] 0 0 (by decide)),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2043,(zp false [3,30,51] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2893,(zp false [18,23,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u26 Z1426 26),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2242,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z3357,(zp false [23,27,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 5 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1040,(zp true [19,26,31] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1664,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1664,Z1664⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z310 8),(zp true [31,37] [16] 1 0 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1172,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1172,Z1172⟩,⟨Z1884,(zp false [3,18,23] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2734,(zp false [17,23,29] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z579,(zp true [11,21,26] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R u26 Z1321 26),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2064 8),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z934 u90 90),(zp true [14,19,47] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [3,51] [40] 1 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3496,(zp false [23,33,51] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 1 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.1⟩,⟨Z1098,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1098,Z1098⟩,⟨Z1755,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z357 8),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1189,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1189,Z1189⟩,⟨Z1956,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z1956,Z1956⟩,⟨Z2787,(zp false [17,27,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z618,(zp true [11,26,31] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1390,(zp true [31,47,62] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3211,(zp false [20,24,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z984,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z984,Z984⟩,⟨(R u26 Z1537 26),(zp false [6,27] [46] 0 1 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3591,(zp false [24,27,54] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,(zp true [11,31] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1114,(zp true [19,47,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,27,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),(zp true [22,41,47] [] 0 0 (by decide)),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z1993 u70 70),(zp false [3,27,29] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2838 u120 120),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,35,37] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1410,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1410,Z1410⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3262,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z1002,(zp true [14,31,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1591,(zp false [17,53] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,17,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3671,(zp false [27,29,33] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 47 3 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1028,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨(R u16 Z1633 16),(zp false [23,29] [46] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1150,(zp true [21,35,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1870,(zp false [3,17,23] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,14,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1306 u93 93),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2048,(zp false [3,33,51] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2942 u122 122),(zp false [18,27,29] [] 0 0 (by decide)),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1430,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3378,(zp false [23,27,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 3 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.2⟩,⟨Z1065,(zp true [19,26,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1673,(zp false [27,53] [40] 1 0 (by decide)),Z1673,Z1673⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z343,(zp true [31,47] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1177,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨Z1888,(zp false [3,18,30] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2749 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z594,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z594,Z594⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z959,(zp true [14,21,22] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u29 Z1471 29),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3506,(zp false [23,39,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1102,(zp true [19,37,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1770,(zp false [53,54] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨(R Z2574 u122 122),(zp false [9,20,24] [] 0 0 (by decide)),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1193,(zp true [22,35,38] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1966,(zp false [3,23,30] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2807,(zp false [17,29,30] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,26,41] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,(zp true [35,37,38] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R u58 Z2175 58),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u58 Z2175 58),(R u58 Z2175 58)⟩,⟨(R Z3236 u64 64),(zp false [20,27,51] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z989,(zp true [14,26,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u29 Z1573 29),(zp false [9,27] [40] 1 0 (by decide)),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2328 109),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3615,(zp false [24,29,51] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z177,(zp true [11,41] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1125,(zp true [21,22,26] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2640 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2017,(zp false [3,27,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2846 56),(zp false [17,51,53] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1414 26),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [20,39,53] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1006,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1006,Z1006⟩,⟨Z1605,(zp false [18,20] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3680,(zp false [27,29,54] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1032,(zp true [19,22,26] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R Z1647 u64 64),(zp false [23,54] [40] 1 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z250 8),(zp true [26,31] [32] 0 1 (by decide)),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1156,(zp true [21,37,38] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1876,(zp false [3,17,30] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,19,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u58 (R u26 Z1311 26) 58),(zp true [26,41,62] [] 0 0 (by decide)),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨(R u8 Z2053 8),(zp false [3,39,54] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u58 Z2958 58),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1444,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1444,Z1444⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3462,(zp false [23,29,39] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 0 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z1089 u93 93),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R Z1677 u80 80),(zp false [29,39] [40] 1 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u58 bk49.1.2.2.2.1 58),(zp false [6,39,54] [] 0 0 (by decide)),(R u58 bk49.1.2.2.2.1 58),(R u58 bk49.1.2.2.2.1 58)⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [31,59] [32] 0 0 (by decide)) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1181,(zp true [22,26,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk109.1.1.2.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2770,(zp false [17,24,29] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z607,(zp true [11,22,35] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1362,(zp true [31,38,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2086,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,23,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z968,(zp true [14,21,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1519,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3524,(zp false [23,51,54] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 1 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.2.1⟩,⟨Z1106,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨Z1774,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,23,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z365 8),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1197,(zp true [22,35,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1972,(zp false [3,23,53] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2830,(zp false [17,29,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z716 78),(zp true [11,26,62] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1399,(zp true [35,38,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2203,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨Z3242,(zp false [20,29,33] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z993,(zp true [14,26,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1581,(zp false [17,23] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3620,(zp false [24,30,39] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z187,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z187,Z187⟩,⟨Z1132,(zp true [21,22,41] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1849,(zp false [3,6,27] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2648,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u26 Z469 26),(zp true [11,14,19] [] 0 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1238,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1238,Z1238⟩,⟨Z2023,(zp false [3,29,30] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R u56 Z2853 56),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1418,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1418,Z1418⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1016,(zp true [14,37,62] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1615,(zp false [20,24] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,20,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3688,(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 44 0 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.1⟩,⟨Z1021,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1021,Z1021⟩,⟨(R Z1620 u93 93),(zp false [20,53] [40] 1 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨Z2482,(zp false [6,20,54] [] 0 0 (by decide)),Z2482,Z2482⟩⟩,⟨⟨(R Z193 u72 72),(zp true [14,35] [32] 0 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1143,(zp true [21,26,35] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1860,(zp false [3,6,53] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [11,14,35] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2032,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2032,Z2032⟩,⟨(R (R u56 Z2864 56) u64 64),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1423,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3322,(zp false [23,24,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 53 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1037,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨Z1658,(zp false [24,51] [40] 1 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.2.1.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z300,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z300,Z300⟩,⟨Z1164,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨Z1881,(zp false [3,17,54] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z931 u90 90),(zp true [14,19,37] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp false [3,27] [46] 0 1 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3489,(zp false [23,30,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(m.conC 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1095,(zp true [19,35,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1731,(zp false [30,39] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z354 8),(zp true [31,62] [32] 0 1 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1186,(zp true [22,31,38] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1943,(zp false [3,20,39] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [17,27,29] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z615,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z615,Z615⟩,⟨Z1387,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1387,Z1387⟩,⟨(R (R Z2101 u72 72) u120 120),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [20,24,29] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z980,(zp true [14,22,31] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R u29 Z1528 29),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R u29 Z1528 29),(R u29 Z1528 29)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3574,(zp false [24,27,29] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zp true [11,14] [16] 1 0 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1111,(zp true [19,41,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1780,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z1780,Z1780⟩,⟨bk113.2.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1204 8),(zp true [22,38,47] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1986,(zp false [3,24,39] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2835 u120 120),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [11,31,47] [] 0 0 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1407,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1407,Z1407⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3258,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z999,(zp true [14,31,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u29 Z1587 29),(zp false [17,30] [40] 1 0 (by decide)),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,9,23] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3653,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 0 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.2⟩,⟨Z1025,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨Z1625,(zp false [23,27] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk49.1.1.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1147 u70 70),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1866,(zp false [3,9,39] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,18,53] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z512,(zp true [11,14,47] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2044,(zp false [3,30,53] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u58 bk49.2.2.2.1.1 58),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R u58 bk49.2.2.2.1.1 58),(R u58 bk49.2.2.2.1.1 58)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1427 26),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3359,(zp false [23,27,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 55 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1041,(zp true [19,26,47] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1666,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1666,Z1666⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,30,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z340,(zp true [31,38] [16] 1 0 (by decide)),Z340,Z340⟩,⟨Z1173,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1173,Z1173⟩,⟨Z1885,(zp false [3,18,24] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2736 56),(zp false [17,23,30] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,21,35] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u58 (R u26 Z1322 26) 58),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z941,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z941,Z941⟩,⟨(R u29 Z1467 29),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R Z2294 u124 124),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3498,(zp false [23,33,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 7 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.2.1.2⟩,⟨Z1099,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1099,Z1099⟩,⟨Z1756,(zp false [51,53] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [37,47] [16] 1 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1190,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1190,Z1190⟩,⟨Z1959,(zp false [3,23,24] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u56 Z2795 56),(zp false [17,27,53] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(zp true [11,26,35] [] 0 0 (by decide)),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1391,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3232 u64 64),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z985,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z985,Z985⟩,⟨(R u78 Z1559 78),(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3596,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z165,(zp true [11,31] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1115,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1115,Z1115⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2626,(zp false [9,27,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z406,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z406,Z406⟩,⟨(R u56 Z1214 56),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z1994 u70 70),(zp false [3,27,30] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2841 56),(zp false [17,39,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z750,(zp true [11,35,38] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1411,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3263,(zp false [20,33,39] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z1003,(zp true [14,35,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1592,(zp false [17,54] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3672,(zp false [27,29,39] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 4 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1029,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1029,Z1029⟩,⟨(R u16 Z1637 16),(zp false [23,39] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [19,31] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1153,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1873,(zp false [3,17,24] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,19,22] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1308 26),(zp true [26,41,47] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2049,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2049,Z2049⟩,⟨(R u58 Z2949 58),(zp false [18,27,39] [] 0 0 (by decide)),(R u58 Z2949 58),(R u58 Z2949 58)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,47,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1431,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1431,Z1431⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3380,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 9 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.2.1.1⟩,⟨Z1071,(zp true [19,31,35] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R Z1674 u80 80),(zp false [27,53] [46] 0 1 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u58 bk49.1.2.2.1.1 58),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),(R u58 bk49.1.2.2.1.1 58),(R u58 bk49.1.2.2.1.1 58)⟩⟩,⟨⟨Z344,(zp true [31,47] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1178,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1178,Z1178⟩,⟨Z1889,(zp false [3,18,39] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2750 56),(zp false [17,23,54] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z599,(zp true [11,21,62] [] 0 0 (by decide)),Z599,Z599⟩,⟨(R u58 (R u26 Z1327 26) 58),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨Z2076,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨(R Z3047 u124 124),(zp false [20,23,27] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z960,(zp true [14,21,35] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u29 Z1472 29),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3517,(zp false [23,39,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 61 5 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.1⟩,⟨Z1103,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1103,Z1103⟩,⟨Z1771,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z1771,Z1771⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1194,(zp true [22,35,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1967,(zp false [3,23,33] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2813,(zp false [17,29,33] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,26,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1395,(zp true [35,37,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2177,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,⟨Z3238,(zp false [20,27,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z990,(zp true [14,26,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u29 Z1574 29),(zp false [9,33] [40] 1 0 (by decide)),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3616,(zp false [24,29,53] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z181,(zp true [11,47] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1126,(zp true [21,22,35] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2645 56),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1228,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1228,Z1228⟩,⟨Z2018,(zp false [3,27,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2847 56),(zp false [17,51,54] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1415 26),(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1007,(zp true [14,37,47] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1606,(zp false [18,23] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3683,(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1033,(zp true [19,22,31] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1652,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z1652,Z1652⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,27,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z251 8),(zp true [26,41] [32] 0 1 (by decide)),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1159,(zp true [21,37,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1877,(zp false [3,17,33] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,19,38] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1312 26),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u56 Z2055 56),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u58 (R u26 Z2959 26) 58),(zp false [18,29,51] [] 0 0 (by decide)),(R u58 (R u26 Z2959 26) 58),(R u58 (R u26 Z2959 26) 58)⟩⟩,⟨⟨Z883,(zp true [14,19,22] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1445,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1445,Z1445⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3464,(zp false [23,29,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z1090 u93 93),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [29,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1182,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1182,Z1182⟩,⟨bk109.1.1.2.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2779,(zp false [17,24,30] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z611,(zp true [11,22,37] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1365,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1365,Z1365⟩,⟨(R Z2096 u120 120),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),(zp false [20,23,51] [] 0 0 (by decide)),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z969,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z969,Z969⟩,⟨(R u29 (R u26 Z1520 26) 29),(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3525,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1107,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1107,Z1107⟩,⟨Z1775,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1775,Z1775⟩,⟨bk113.2.1.2.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z366 8),(zp true [41,47] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1198,(zp true [22,37,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1975,(zp false [3,23,54] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2831,(zp false [17,29,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [11,31,35] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1400,(zp true [35,41,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R Z2204 u122 122),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3244,(zp false [20,29,39] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z995,(zp true [14,31,35] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u29 Z1583 29),(zp false [17,23] [46] 0 1 (by decide)),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3632,(zp false [24,30,51] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1134,(zp true [21,22,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1850,(zp false [3,6,29] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2652,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u26 Z475 26),(zp true [11,14,21] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2025,(zp false [3,29,33] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2856 56),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1419,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1419,Z1419⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3318,(zp false [23,24,27] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1017,(zp true [14,38,47] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1616,(zp false [20,27] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨Z2435,(zp false [6,20,27] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3708,(zp false [27,33,51] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
