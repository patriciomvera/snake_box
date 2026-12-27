import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s32977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 2080595987) (lf 954857689203769368) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 122605076414478) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 8781695095570539806740) (lf 2056403) (lf 2056403))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 13422362652) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1099000917376532542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 9002866882067200196644) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301854223) (lf 100066497314844) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 14228488276) (lf 7449436199) (lf 7449436199)) (node (lf 8707854107422429315212) (lf 801715504221143048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1071961172301299768) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508531) (lf 8265060184905422045248) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632900) (lf 8781713105571002810380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023655))) (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 7600923333064909127704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 116010289201200) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1071950180540858410) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 11879620745) (lf 1008900885134966814) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443769540) (lf 720652915320127496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 8707908129171172032550) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 878304192522305566) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460909) (lf 109963242962996) (lf 12953460909) (lf 12953460909)) (node (lf 8191291231262545068174) (lf 8707800026287440527368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976937) (lf 8781587032269226901566) (lf 7449976937) (lf 7449976937))) (node (node (lf 954846693886673028) (lf 864785696119324688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 116561923440716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 8707610878401625505806) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846250171))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 88521357598865) (lf 954849988058529820) (lf 88521357598865) (lf 88521357598865)) (node (lf 46734412161093) (lf 122606552809508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 114359947362360) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 837764100167843978) (lf 7600923336363444011038) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 7674485120582419595272) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047258185) (lf 801737494453698608) (lf 7047258185) (lf 7047258185))) (node (node (lf 97316511015053) (lf 900827140072210486) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 7822284278442500816950) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 747685508469276684) (lf 5436448841) (lf 5436448841)) (lf 8255332403)) (node (node (lf 12282175639) (lf 105562780467216) (lf 12282175639) (lf 12282175639)) (node (lf 8254873643) (lf 74772361183240) (lf 8254873643) (lf 8254873643)) (node (lf 6510288981) (lf 9002866869972572291086) (lf 6510288981) (lf 6510288981)) (lf 1843393))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 918834384642424860) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1004407182319927344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1062977066146562152) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 954863188104085558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 6272640657369000624136) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 8781532981377116962864) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844690577) (lf 1135014321366990912) (lf 114910844690577) (lf 114910844690577)) (node (lf 7852204085) (lf 8265006138411358617658) (lf 7852204085) (lf 7852204085)) (node (lf 114912724066449) (lf 7674638245168773726220) (lf 114912724066449) (lf 114912724066449)) (lf 139104664576213)) (node (node (lf 88520954929289) (lf 810731499300290584) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857181) (lf 1004393985764278284) (lf 3959857181) (lf 3959857181)) (node (lf 761931) (lf 6567779561946705330196) (lf 761931) (lf 761931)) (lf 3211529)))) (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 10671579275) (lf 7084360455804573614104) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 1062972117136277518) (lf 4228341791) (lf 4228341791)) (node (lf 2056347) (lf 90170691354660) (lf 2056347) (lf 2056347))) (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 10847144912192639614982) (lf 954876376337989660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877768) (lf 1071971067906121808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 9002947946860493013028) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431687) (lf 105564055535644) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228177935) (lf 7822239241346715402292) (lf 4228177935) (lf 4228177935)) (node (lf 100948774286038799349235726) (lf 936823494652919816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 1044949469739221048) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 113262583201856) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 792721504877281294) (lf 134704738771093) (lf 134704738771093)) (lf 2023669))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 88521357615247) (lf 7600959361861928157208) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543153) (lf 14966587448) (lf 4362543153) (lf 4362543153)) (node (lf 16980353237) (lf 882802294725836848) (lf 16980353237) (lf 16980353237))) (node (node (lf 5033271307) (lf 3514795) (lf 5033271307) (lf 5033271307)) (node (lf 96768164659336) (lf 7084360459103108497438) (lf 96768164659336) (lf 96768164659336)) (node (lf 8560262142083443769480) (lf 630578718380752904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 7674638261661448142890) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 13087522846) (lf 44533509398543) (lf 44533509398543)) (node (lf 105564995944592) (lf 8265096207105371308084) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 8781713103371979554824) (lf 1712209) (lf 1712209)) (node (lf 7449944113) (lf 9003083069142965534782) (lf 7449944113) (lf 7449944113))) (node (node (lf 954862087250813060) (lf 1135001673762045968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558553) (lf 116562057658446) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023641) (lf 8781415869095107444750) (lf 2023641) (lf 2023641)) (lf 8389615725))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954577) (lf 112161729380380) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 1004399485067329574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101304993) (lf 134151156957240) (lf 15101304993) (lf 15101304993))) (node (node (lf 15944059559941) (lf 3408241) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292645) (lf 9298059819944828796958) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 6493920521460625080328) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 936845484885475376) (lf 15638241481) (lf 15638241481))) (node (node (lf 97317584773263) (lf 13087719478) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 936836692819181580) (lf 5436448785) (lf 5436448785)) (lf 16577880243)) (node (node (lf 12282224791) (lf 109960827043856) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 1004407179635572744) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 8707800029585975410702) (lf 6510288921) (lf 6510288921)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 1400995) (lf 12214255644) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 1062972119417978928) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 7674638258362913259556) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686631) (lf 1135009372222488634) (lf 3288686631) (lf 3288686631)) (node (lf 130306155323589) (lf 6494019600652427411464) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 9002947953457562779696) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850316) (lf 13087801408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852171301) (lf 112162668904506) (lf 7852171301) (lf 7852171301)) (node (lf 941365585509941392) (lf 9002803818478277361676) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980549845)) (node (node (lf 119307817394313) (lf 918817891967795224) (lf 119307817394313) (lf 119307817394313)) (node (lf 8389140533) (lf 950363984375562252) (lf 8389140533) (lf 8389140533)) (node (lf 614427) (lf 6567833605142233874452) (lf 614427) (lf 614427)) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 837756402512576650) (lf 98966247473176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372703) (lf 122606285127700) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 765703206855852070) (lf 8389402717) (lf 8389402717))) (node (node (lf 10268778629) (lf 3359063) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298439) (lf 1135023662652096540) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013061) (lf 1062977070374420584) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906709733) (lf 8707655927592038826022) (lf 15906709733) (lf 15906709733))) (node (node (lf 711647915559436422) (lf 123156241842204) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142112670088564097038) (lf 9297996781644673400884) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912858300559) (lf 1098953083654176776) (lf 114912858300559) (lf 114912858300559)) (node (lf 909415) (lf 1062977062656868408) (lf 909415) (lf 909415))) (node (node (lf 99516071190675) (lf 918813493921284112) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322675) (lf 123158187999296) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470204565) (lf 1062937482520002574) (lf 134704470204565) (lf 134704470204565)) (lf 1908953))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 105014166282383) (lf 113259898847256) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575585) (lf 127557510103144) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 1071953479075741744) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 127555161342088) (lf 7084369466302363254814) (lf 127555161342088) (lf 127555161342088)) (node (lf 13893214411) (lf 8707493781512778776584) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 8781505956480817807402) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 864790095440904244) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 123157382692916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523155985) (lf 6493893502061884063756) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315529777) (lf 8781695128555888640080) (lf 7315529777) (lf 7315529777))) (node (node (lf 1677910023) (lf 7084369458605781860368) (lf 1677910023) (lf 1677910023)) (node (lf 11511056563710617616408) (lf 123159530176596) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728663) (lf 7674638246268285353998) (lf 1728663) (lf 1728663)) (lf 16980599029))) (node (node (node (lf 13221666949) (lf 3277117) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 837768490630152220) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 122606955462698) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 1062953976402378814) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 9298113863140357341214) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 87970057486344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1098975073886732336) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 1135009371618508858) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639475) (lf 116560447045686) (lf 3825639475) (lf 3825639475)) (node (lf 6510223377) (lf 6493992581253686394892) (lf 6510223377) (lf 6510223377)) (lf 64329148440629)) (node (node (lf 31337759285257) (lf 112159850332176) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1004417075240370184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777877) (lf 8781695092272004923406) (lf 1777877) (lf 1777877)) (lf 3260675))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 1315106069256880132) (lf 1135009369000722460) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503777927) (lf 130856849883192) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 9002812838871671652388) (lf 1990891) (lf 1990891))) (node (node (lf 1140973579) (lf 89620398440472) (lf 1140973579) (lf 1140973579)) (node (lf 4228259879) (lf 1008916279237279816) (lf 4228259879) (lf 4228259879)) (node (lf 130306960629957) (lf 8781415865796572561416) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 9003083061446384140336) (lf 8389501005) (lf 8389501005))) (node (node (lf 82814444134824463330082835) (lf 13691805772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 9298167921729048674362) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 7674701295563557027852) (lf 696403) (lf 696403)) (lf 16443416757)) (node (node (lf 972861642219094152) (lf 10200776728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1423205656265441332) (lf 1071979316256817164) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 1810643) (lf 8707655917696434176020) (lf 1810643) (lf 1810643)) (lf 3375377)))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1138823) (lf 1138823)) (node (lf 10478164980977407000588) (lf 7822257240352062128152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144299327646) (lf 122606553661476) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820701) (lf 792727003643379754) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187435657) (lf 3440987) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733541) (lf 16912449564) (lf 15637733541) (lf 15637733541)) (node (lf 119310502109321) (lf 1071986468652433516) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 8781505954281794551846) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764486) (lf 286748) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477585) (lf 7822284277342989189172) (lf 4362477585) (lf 4362477585)) (node (lf 113813078204559) (lf 8707718961494147710984) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 7674728344649111994430) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108257235077) (lf 7084261372214724771856) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 8781388847497343172622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599027))) (node (node (node (lf 4630618117) (lf 3522863) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 1004393987374891044) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 936846589766008882) (lf 1826975) (lf 1826975))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 7822257243650597011486) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 6272532570977943535624) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 9002947950159027896362) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816485367955) (lf 102266795671606) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223439) (lf 8707502790911056789516) (lf 6510223439) (lf 6510223439)) (lf 1657385142991847472)) (node (node (lf 3691241495) (lf 7379562399781945344016) (lf 3691241495) (lf 3691241495)) (node (lf 4228341803) (lf 116009215262728) (lf 4228341803) (lf 4228341803)) (node (lf 2023623) (lf 1071934784022183950) (lf 2023623) (lf 2023623)) (lf 16980484317))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 1008911880453079184) (lf 1135006070465789980) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 1071979318270083114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 1044949473497514064) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3228021) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577741) (lf 918833291573428276) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1071944681372106760) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 8781505959779352690736) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 12482797626) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187605) (lf 7379562422871689527354) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573321) (lf 7674611223571009454092) (lf 123709085573321) (lf 123709085573321)) (lf 13724936101521842143284)) (node (node (lf 10330573028832560988168) (lf 123154966773776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126002723126591642) (lf 1004384090159480844) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 87970862792724) (lf 15101272217) (lf 15101272217)) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185285) (lf 1008911876090232860) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 1004417078864248894) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1071946878650089508) (lf 1990819) (lf 1990819))) (node (node (lf 5301739535) (lf 864780748853870616) (lf 5301739535) (lf 5301739535)) (node (lf 7449600049) (lf 1008919577772163150) (lf 7449600049) (lf 7449600049)) (node (lf 8707854109071898132676) (lf 7674638242969750470664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 8707908135768241799218) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751380) (lf 7600959383852160712768) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990867) (lf 8707800028486463782924) (lf 1990867) (lf 1990867)) (lf 134705544077493)) (node (node (lf 2080612379) (lf 7084261376612771282968) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244535) (lf 1004392886386851854) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 936830091722686484) (lf 1827019) (lf 1827019)) (lf 3490065))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 2080595979) (lf 1008900884732313624) (lf 2080595979) (lf 2080595979)) (node (lf 4362592287) (lf 1004407180038225934) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 8781713109969049321492) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3490127) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229502117) (lf 927853678659469340) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 950373883738456132) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 7674728330355460833316) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365067) (lf 107214597963804) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 1135030262943416416) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898083468) (lf 7674647250169005228040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 1098982770468175928) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190542357) (lf 16912449571) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638441930791) (lf 9298077853035035983936) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 738678309348737038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023607))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777367054) (lf 7822284261949826400280) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592313) (lf 122607358967856) (lf 4362592313) (lf 4362592313)) (node (lf 15101305037) (lf 801737501433020464) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 15637815461) (lf 1135001674701570078) (lf 15637815461) (lf 15637815461)) (node (lf 7969930299079227113608) (lf 6124949611188743929864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 8781695105466144456742) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 112162266251316) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 8781587002582412951560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976913) (lf 9002947961154144174142) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087250813074) (lf 900814493138354192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220062870) (lf 9298167931624653324364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777875) (lf 6494019603950962294798) (lf 1777875) (lf 1777875)) (lf 1135045111048913082))) (node (node (node (lf 10000343173) (lf 3178809) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910169) (lf 1008893184392282140) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412128261) (lf 1004407181514620964) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 127554087092280) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578930204834) (lf 7822284265248361283614) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551710733) (lf 8559928836122088685576) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059760200) (lf 8560090987698906873904) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697059469) (lf 954870335600754742) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213598867) (lf 8265006136212335362102) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535388905489) (lf 792721504743063564) (lf 44535388905489) (lf 44535388905489)) (lf 16577896691)) (node (node (lf 10671546515) (lf 7527172381168909221904) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 116007603994632) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 7674728318260832927758) (lf 5973385289) (lf 5973385289)) (lf 16913268928))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 927841584031383580) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 950373882396278832) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1071984265401319528) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 12215222326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 747672308692598792) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8560226095687728234544) (lf 16040943819) (lf 16040943819))) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339638464533) (lf 9298023806540972556346) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 8560081960708442816524) (lf 123709085556881) (lf 123709085556881)) (lf 139104664576181)) (node (node (lf 88520954912905) (lf 819738698689249304) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389091381) (lf 1004396184787566604) (lf 8389091381) (lf 8389091381)) (node (lf 1007709) (lf 738671706507608084) (lf 1007709) (lf 1007709)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3473689) (lf 155659) (lf 155659)) (node (lf 12550660251) (lf 7822230218754297856024) (lf 12550660251) (lf 12550660251)) (node (lf 4228309023) (lf 1071972719321268238) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 855774099891798052) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282290311) (lf 1008919572671741980) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614661) (lf 1071972723750453328) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 9003074047650059616292) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 109964249595932) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600039) (lf 100067638165556) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465358) (lf 1044909887320424456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 1062963868517138488) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 83417800140907063963435012) (lf 684626310076760080) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 9298113881832055013440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 855771899660582926) (lf 134705007206597) (lf 134705007206597)) (lf 2023657))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 8265042148516679974936) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441187619047669808) (lf 122608298491966) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 936845490254381104) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (node (lf 127555161342116) (lf 7822230222052832739358) (lf 127555161342116) (lf 127555161342116)) (node (lf 8560262142083443753096) (lf 7010393326728413020168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 8560081977201117233194) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 123156846370912) (lf 26939175837705) (lf 26939175837705)) (node (lf 92484965266054652776169490) (lf 9298113875234985246772) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523156041) (lf 720654015100207116) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449747505) (lf 8707800059272789360708) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 11543904272) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 123159127523406) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777815) (lf 792711603501269006) (lf 1777815) (lf 1777815)) (lf 8389566573))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 106113677861009) (lf 123156845821980) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 1004407181648838694) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 882809991307231294) (lf 15101272273) (lf 15101272273))) (node (node (lf 42332338626565) (lf 3441009) (lf 42332338626565) (lf 42332338626565)) (node (lf 97318390292621) (lf 109961766567966) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625468997) (lf 666607515399782408) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908965) (lf 1044931877552980016) (lf 1908965) (lf 1908965))) (node (node (lf 114909770817679) (lf 864793393975787578) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061900174174208146) (lf 112162400469046) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223433) (lf 1044923083876270092) (lf 6510223433) (lf 6510223433)) (lf 16846315699)) (node (node (lf 12282159239) (lf 7600977371862391160848) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610987) (lf 936823494854443016) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 8781587005880947834894) (lf 5973286937) (lf 5973286937)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 864793387331960860) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 1071972721602969648) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 8781442902787499622436) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259883) (lf 12483657786) (lf 4228259883) (lf 4228259883)) (node (lf 114912724033677) (lf 765686707202113544) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 8707908134668730171440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252833928) (lf 954873085252239432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852171285) (lf 113262180548666) (lf 7852171285) (lf 7852171285)) (node (lf 1008921229322190992) (lf 882782497342423052) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980549813)) (node (node (lf 720660063086346376) (lf 927825091356753944) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389140509) (lf 1004407179904008204) (lf 8389140509) (lf 8389140509)) (node (lf 1007643) (lf 792714902036152340) (lf 1007643) (lf 1007643)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 1946378253) (lf 7084369463003828371480) (lf 1946378253) (lf 1946378253)) (node (lf 105015911309471) (lf 950349691261059092) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 792724804620124198) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 14227767324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1071984268823871592) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 8781442903887011250214) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600770206283894702214) (lf 123158389325852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142328850567661961230) (lf 102266661453876) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405666967751) (lf 7231979435594699227144) (lf 131405666967751) (lf 131405666967751)) (node (lf 909391) (lf 1071984262045827128) (lf 909391) (lf 909391))) (node (node (lf 117108257235091) (lf 927820693310242832) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 1071944681774759950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135256306680024))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 105014032031887) (lf 9298113859841822457880) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953460897) (lf 129756533358700) (lf 12953460897) (lf 12953460897)) (node (lf 778271) (lf 1098975076840013872) (lf 778271) (lf 778271))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 127555161325704) (lf 100066161770526) (lf 127555161325704) (lf 127555161325704)) (node (lf 15772262603) (lf 8781280757807751200776) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8560226092389193351210) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 12080021539) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816619602099) (lf 138550545711156) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412361) (lf 7010402336126691033100) (lf 53331750412361) (lf 53331750412361)) (node (lf 7047094321) (lf 8781713142954398154832) (lf 7047094321) (lf 7047094321))) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937314840) (lf 138552693194836) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827015) (lf 8560081961807954444302) (lf 1827015) (lf 1827015)) (lf 16980599021))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 864779649745617040) (lf 864790088797028380) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111478853765) (lf 1004407181917274154) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 1071961175657136190) (lf 876645) (lf 876645))) (node (node (lf 9887797105876965343236) (lf 3539313) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739125901) (lf 116558836432926) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 855771899257929736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 7674701315354766327856) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 1135014320964337722) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 9298167919530025418806) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858317001) (lf 7674593209172499939340) (lf 114912858317001) (lf 114912858317001)) (lf 68727329169461)) (node (node (lf 10330428896601853558792) (lf 8265069165716397735952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078634) (lf 1062972116733624328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 8781713106670514438158) (lf 14564368537) (lf 14564368537)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348927598900822020) (lf 12482723868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 134155384815672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 855774093315080228) (lf 1925315) (lf 1925315))) (node (node (lf 1140973575) (lf 107212584484888) (lf 1140973575) (lf 1140973575)) (node (lf 3288653839) (lf 1135017068803883080) (lf 3288653839) (lf 3288653839)) (node (lf 121509793800333) (lf 792708304966385672) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590604) (lf 1071954575231483954) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10134659219) (lf 13825064995) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 123157785346106) (lf 134702322458773) (lf 134702322458773)) (node (lf 679955) (lf 8707718963693170966540) (lf 679955) (lf 679955)) (lf 139104664461525)) (node (node (lf 972865490711134344) (lf 774706007527112728) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1423205655862738972) (lf 1099000914021089292) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 1810635) (lf 8781442893991406600212) (lf 1810635) (lf 1810635)) (lf 3408145)))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 9297996766251510611992) (lf 1302559) (lf 1302559)) (node (lf 105565935583390) (lf 116009618112550) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389369933) (lf 801734202898137130) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490069641) (lf 3473755) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 810742501530304542) (lf 11879637129) (lf 11879637129)) (node (lf 128106595131529) (lf 1099008066416705644) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 8707800042780114944038) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394254614662) (lf 1335324) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 532529) (lf 8265006135112823734324) (lf 532529) (lf 532529)) (node (lf 131405532717199) (lf 7674728314962298044424) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040935630) (lf 8560172060188781084734) (lf 16040935630) (lf 16040935630))) (node (node (lf 117110136316053) (lf 9297870661063897497616) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 138551887888456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729159) (lf 6494001589552452780046) (lf 729159) (lf 729159)) (lf 16980599019))) (node (node (node (lf 2483200005) (lf 3162419) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 138548666662936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 1004396186398179364) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1098976176351641650) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 8264979101420431556638) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 6493893499862860808200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 8707908131370195288106) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 878304194132918326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213615283) (lf 7379562420672666271798) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 8781289767206029213708) (lf 53331750412305) (lf 53331750412305)) (lf 1657384043480219696)) (node (node (lf 10268893331) (lf 7527136352371890192400) (lf 10268893331) (lf 10268893331)) (node (lf 8254906427) (lf 1004393985495842824) (lf 8254906427) (lf 8254906427)) (node (lf 1630359) (lf 7674701296663068655630) (lf 1630359) (lf 1630359)) (lf 1139548161054703836))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 1008911880453030032) (lf 12080021532) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7822338331541218279556) (lf 1004400585250062384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 1062963872007028816) (lf 942147) (lf 942147))) (node (node (lf 112711552835723) (lf 3277173) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 1008905284121002036) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1098966279136378888) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 7674728336952530599984) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773257) (lf 13087752250) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852171315) (lf 7527136375461634375738) (lf 7852171315) (lf 7852171315)) (node (lf 114912858284177) (lf 8560054939110678544396) (lf 114912858284177) (lf 114912858284177)) (lf 16980549875)) (node (node (lf 10330573028832560971784) (lf 138548129792016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362559541) (lf 116009215295500) (lf 4362559541) (lf 4362559541)) (node (lf 1777865) (lf 855771900063236116) (lf 1777865) (lf 1777865)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369347237) (lf 1135012667535654940) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 1044957721847988286) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1098968476816965668) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497675) (lf 10939990040) (lf 2080497675) (lf 2080497675)) (node (lf 7449485327) (lf 13825835086) (lf 7449485327) (lf 7449485327)) (node (lf 8117504253868195217548) (lf 8560081958509419560968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 8781695112063214223410) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 134152566636692) (lf 7822320312737077985344) (lf 134152566636692) (lf 134152566636692)) (node (lf 1728659) (lf 8781587004781436207116) (lf 1728659) (lf 1728659)) (lf 9298262528114529304756)) (node (node (lf 1946378259) (lf 86871619387416) (lf 1946378259) (lf 1946378259)) (node (lf 4362592315) (lf 1004393985898496014) (lf 4362592315) (lf 4362592315)) (node (lf 2056415) (lf 1098959680723943444) (lf 2056415) (lf 2056415)) (lf 3522833))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 3959676955) (lf 11543969816) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 936826793389326350) (lf 4228341815) (lf 4228341815)) (node (lf 2056395) (lf 792723705108496420) (lf 2056395) (lf 2056395))) (node (node (lf 9731907719) (lf 3539279) (lf 9731907719) (lf 9731907719)) (node (lf 8412526040113556504708) (lf 1008918473160097820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 1062972120760156228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 8707800041680603316260) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431691) (lf 102265520603164) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600043) (lf 15033794656) (lf 7449600043) (lf 7449600043)) (node (lf 1695823) (lf 855758700152291336) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598572) (lf 936856480001851448) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170178103) (lf 112163071557696) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632852) (lf 747685508603494414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 9298023787849274884120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592305) (lf 122607493185586) (lf 4362592305) (lf 4362592305)) (node (lf 16980386013) (lf 96767761121328) (lf 16980386013) (lf 16980386013))) (node (node (lf 1812045835) (lf 3473761) (lf 1812045835) (lf 1812045835)) (node (lf 15637717129) (lf 11544018974) (lf 15637717129) (lf 15637717129)) (node (lf 8560226109437932765320) (lf 6272523563778688778248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 8781713119864653971494) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854089) (lf 954870333990141982) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7822347327737772490804) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 9002947931467330224136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976881) (lf 8781695118660283990078) (lf 7449976881) (lf 7449976881))) (node (node (lf 7822230218758660702340) (lf 927836090902626320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827033) (lf 7674611224670521081870) (lf 1827033) (lf 1827033)) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3211577) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 10603446300) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 1071979317867429924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 129753110380600) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1053936882281627786) (lf 8265006123018195828766) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 8707502788712033533960) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 8707664940288851722288) (lf 15638257865) (lf 15638257865))) (node (node (lf 88520417992841) (lf 12214255651) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 9298023804341949300790) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510223437) (lf 87970325921804) (lf 6510223437) (lf 6510223437)) (lf 16846332147)) (node (node (lf 12282159251) (lf 8265042144118633463824) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 74773166489608) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 8781532962685419290638) (lf 5973385241) (lf 5973385241)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 954863182198259740) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 1044951123838697520) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 1071986464424575084) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 900822191598796858) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 7674593206973476683784) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 8707800048277673082928) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 105565599039546) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085524113) (lf 8707655913298387664908) (lf 123709085524113) (lf 123709085524113)) (lf 134706483601589)) (node (node (lf 119307817394325) (lf 837753097467166744) (lf 119307817394325) (lf 119307817394325)) (node (lf 8389091357) (lf 1004399483322499084) (lf 8389091357) (lf 8389091357)) (node (lf 761883) (lf 7674584206371291693076) (lf 761883) (lf 761883)) (lf 3326217)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 8264952076524132401176) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 1071979316391034894) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 936838893184614436) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731907717) (lf 3473749) (lf 9731907717) (lf 9731907717)) (node (lf 15503646887) (lf 13825064988) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 1071979320820219984) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 6494019617145101828134) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955787) (lf 116559171977244) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449403407) (lf 7084387492795500675124) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929432590) (lf 1062924286098341896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1071971067906097208) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 83572547584016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841255) (lf 116561118134336) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 936836692953399310) (lf 121510330671253) (lf 121510330671253)) (lf 2007273))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 109961363914776) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691323553) (lf 116012436684880) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135030266232471756) (lf 1044931881311469616) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 2885902347) (lf 3162467) (lf 2885902347) (lf 2885902347)) (node (lf 1044931881714614408) (lf 9297969747952281223198) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 7674476113383164837896) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8781442906086034505770) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 138550008840227) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406334308386) (lf 116560312827956) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412365) (lf 6124958620587021942796) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 8781587035567761784900) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677910035) (lf 7084360451406527102992) (lf 1677910035) (lf 1677910035)) (node (lf 11511056563710617616408) (lf 138552290541646) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728711) (lf 7010555459613533536270) (lf 1728711) (lf 1728711)) (lf 8389501021))) (node (node (node (lf 13221601413) (lf 3195197) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 1409052) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840344261) (lf 950373881725190182) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272225) (lf 936853186835775550) (lf 15101272225) (lf 15101272225))) (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 112160789856286) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 7674512142180183867400) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 1062946276330897456) (lf 15638241481) (lf 15638241481))) (node (node (lf 114910844559503) (lf 900827140340645946) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273685835922) (lf 113261912113206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 1062937482385784844) (lf 53331750363153) (lf 53331750363153)) (lf 9224480056519836713138)) (node (node (lf 6715326495144419672198) (lf 8265060158517142978576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 950373879711924232) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 9002947934765865107470) (lf 15101272277) (lf 15101272277)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3408201) (lf 13355835527) (lf 13355835527)) (node (lf 1315079680977813508) (lf 927843783054671900) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15503843527) (lf 1071979318672736304) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 801730897383931940) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401540) (lf 878304191582781456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288686607) (lf 12886310976) (lf 3288686607) (lf 3288686607)) (node (lf 121510062301325) (lf 7231889363602151653384) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 8265096210403906191418) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322158224) (lf 936825693676175372) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16443547861)) (node (node (lf 7969714099905612644488) (lf 954846689523630104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389042205) (lf 1004410478438940684) (lf 8389042205) (lf 8389042205)) (node (lf 104576584825608356753915930) (lf 7674638249566820237332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 1946329101) (lf 100065759117336) (lf 1946329101) (lf 1946329101)) (node (lf 864796144299327646) (lf 950357387842568212) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 936839992696242214) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004101) (lf 3359067) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 1135030259721961500) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 1071984269629177960) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 936839987327336486) (lf 15638241477) (lf 15638241477))) (node (node (lf 927820697673220230) (lf 138549404860444) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142328850567661928462) (lf 7527136372163099492404) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912858267791) (lf 7674701293364533772296) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407344877774) (lf 1071986461069115448) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283283) (lf 1008885487810871312) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 8265060189303468556360) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 6493992582353198022670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056315))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 116558433779736) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624206496) (lf 130856044986478) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843423) (lf 97867272749106) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 7084387480700872769566) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 720654014831771656) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 8707800044979138199594) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429028706310520840) (lf 12080930868) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 100617462112403) (lf 7084387493895012302902) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465225) (lf 7674485122781442850828) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479568) (lf 9003083079038570184784) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2080563219) (lf 7379535378184181071888) (lf 2080563219) (lf 2080563219)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 8707655914397899292686) (lf 2023647) (lf 2023647)) (lf 16980549869))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008894837821472912) (lf 918833285130780700) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 1044957720505810986) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 936856485370658884) (lf 942181) (lf 942181))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 936836692550746120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 8560145030894435418160) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773261) (lf 12482723875) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339638579221) (lf 123157516910646) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573325) (lf 8560036924712169029644) (lf 123709085573325) (lf 123709085573325)) (lf 13724936101522781798452)) (node (node (lf 10330573011789929414664) (lf 9298113855443775946768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078618) (lf 1071979315988381704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 738678309751390228) (lf 15101272265) (lf 15101272265)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 927847081589604380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 936853181668393022) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 936838887815708708) (lf 1925283) (lf 1925283))) (node (node (lf 2080514063) (lf 878288798956634136) (lf 2080514063) (lf 2080514063)) (node (lf 7449485351) (lf 13423181896) (lf 7449485351) (lf 7449485351)) (node (lf 130305886822541) (lf 7010555456314998652936) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1098976173398360114) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 138550948364346) (lf 99517749035156) (lf 99517749035156)) (node (lf 1745107) (lf 7674728317161321299980) (lf 1745107) (lf 1745107)) (lf 139104664461493)) (node (node (lf 972865490711117960) (lf 6641539518842936737816) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1423205656265392156) (lf 116009215311886) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 2056413) (lf 801722101290909716) (lf 2056413) (lf 2056413)) (lf 3440913)))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 102264782405656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935550622) (lf 122606687879206) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 855777398426681386) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490135177) (lf 3318163) (lf 13490135177) (lf 13490135177)) (node (lf 15637815463) (lf 837764099294576670) (lf 15637815463) (lf 15637815463)) (node (lf 128107668971721) (lf 1099009165928333422) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 8781587019075087368230) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 548892) (lf 1187857) (lf 1187857)) (node (lf 401425) (lf 9298023803242437673012) (lf 401425) (lf 401425)) (node (lf 131405532684431) (lf 8781532959386884407304) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040902862) (lf 8560226103384309628990) (lf 16040902862) (lf 16040902862))) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 8265069198701746569292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729111) (lf 7674593210272011567118) (lf 729111) (lf 729111)) (lf 16980598971))) (node (node (node (lf 4630683653) (lf 3195187) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 864777994168942620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 1004399484933111844) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 104464342564920) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 129204227498123) (lf 9297996769550045495326) (lf 129204227498123) (lf 129204227498123)) (node (lf 1679437) (lf 639585917635510280) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 8781695107665167712298) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 864791188308672547) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602810945683) (lf 7527136373262611120182) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436465169) (lf 6493920523659648335884) (lf 5436465169) (lf 5436465169)) (lf 1990771)) (node (node (lf 10671562903) (lf 7600923328666862616592) (lf 10671562903) (lf 10671562903)) (node (lf 3959840811) (lf 1004396184519131144) (lf 3959840811) (lf 3959840811)) (node (lf 2023575) (lf 8707718964792682594318) (lf 2023575) (lf 2023575)) (lf 2072801))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 837769590141796380) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 116010288349232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942115) (lf 1071971071261786192) (lf 942115) (lf 942115))) (node (node (lf 95117487743109) (lf 3342709) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 1135006073687605300) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323595) (lf 738665109437841416) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 8560172052492199690288) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817673) (lf 1008911880586788928) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825639461) (lf 7600923351756606799930) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573265) (lf 8781415867995595816972) (lf 123709085573265) (lf 123709085573265)) (lf 16443662549)) (node (node (lf 88520954929301) (lf 711652306021744664) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362559517) (lf 122606285062156) (lf 4362559517) (lf 4362559517)) (node (lf 14564270233) (lf 936836693356052500) (lf 14564270233) (lf 14564270233)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 12885426204) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 1062972120357503038) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 7674701308757696561188) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080497671) (lf 13087473688) (lf 2080497671) (lf 2080497671)) (node (lf 4228210727) (lf 1008922876307046484) (lf 4228210727) (lf 4228210727)) (node (lf 8707800064226900869260) (lf 8707655911099364409352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 8781713126461723738162) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8707908114877520871436) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 1946378251) (lf 810742501127651352) (lf 1946378251) (lf 1946378251)) (node (lf 35738356244511) (lf 1004396184921784334) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 8781587009179482718228) (lf 1826971) (lf 1826971)) (lf 3358995))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 10671579283) (lf 6862999526919656341528) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 1004417075643023374) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 801730904363253796) (lf 1663131) (lf 1663131))) (node (node (lf 10268778631) (lf 3375445) (lf 10268778631) (lf 10268778631)) (node (lf 1368103) (lf 13690830876) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 1062972121565462608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 8781587017975575740452) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 107214866432028) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449436175) (lf 16912842876) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465414) (lf 882780298319167496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 1062957271447273528) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509573) (lf 16912449603) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772698647) (lf 8265069192104676802624) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 765699907113009166) (lf 134704738771141) (lf 134704738771141)) (lf 16577781943))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 88521357615255) (lf 105563317338136) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356228145) (lf 14161281080) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 855780696961564720) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 15637815433) (lf 6862999530218191224862) (lf 15637815433) (lf 15637815433)) (node (lf 8560262138234951729288) (lf 6493884492663606050824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 7010555475006696325162) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 1008895937332641822) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 113261777895476) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092016033906830) (lf 8781695088973470040072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449944145) (lf 8781713133058793504830) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087049461892) (lf 1008900884195442704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813337) (lf 138552156323916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777863) (lf 8560054940210190172174) (lf 1777863) (lf 1777863)) (lf 8389615733))) (node (node (node (lf 13221568645) (lf 3227961) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910161) (lf 105564659515420) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 1004396186532397094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 130852622024760) (lf 15101305041) (lf 15101305041))) (node (node (lf 15944059559947) (lf 3375473) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944578863022218) (lf 105563719991326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 8781289765007005958152) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 8781451916583824146480) (lf 1908967) (lf 1908967))) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273753084066) (lf 105565330604086) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395921) (lf 855771899526365196) (lf 53331750395921) (lf 53331750395921)) (lf 16443662515)) (node (node (lf 10671546503) (lf 9298059812248247402512) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610995) (lf 122604673761288) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288969) (lf 8560226076996030562318) (lf 6510288969) (lf 6510288969)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 1008906378532012060) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 1062965522348212272) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 792723698129174564) (lf 1876131) (lf 1876131))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 1008908582655885370) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 8781397851398063046664) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 8781587024572645507120) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3557072917) (lf 109963645616186) (lf 3557072917) (lf 3557072917)) (node (lf 1008921229322191048) (lf 8781442889593360089100) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980549861)) (node (node (lf 119307280490633) (lf 864774695634042904) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362510365) (lf 122604942196748) (lf 4362510365) (lf 4362510365)) (node (lf 1007691) (lf 9002749779680795328532) (lf 1007691) (lf 1007691)) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 12550627467) (lf 9297969744653746339864) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 116009215361044) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 1098968479770247204) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 15503515783) (lf 1008922871206674460) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 1062977069569114216) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 7674638259462424887334) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955783) (lf 116561319460892) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600015) (lf 8264979113515059462196) (lf 7449600015) (lf 7449600015)) (node (lf 131405666967755) (lf 1071931485487300616) (lf 131405666967755) (lf 131405666967755)) (node (lf 909419) (lf 1098992666072973368) (lf 909419) (lf 909419))) (node (node (lf 83418980840616371656237060) (lf 810727101253779472) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015642841239) (lf 9298167925027583557696) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 1044923084010487822) (lf 134705007206549) (lf 134705007206549)) (lf 2007257))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 105014166282391) (lf 112160387203096) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575601) (lf 122609506451536) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 1062946279820984368) (lf 794719) (lf 794719))) (node (node (lf 5033517067) (lf 3309923) (lf 5033517067) (lf 5033517067)) (node (lf 127554490237064) (lf 98966650126366) (lf 127554490237064) (lf 127554490237064)) (node (lf 5302231115) (lf 8559919828922833928200) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 7674701312056231444522) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 1597612) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 9298167918430513791028) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465229) (lf 6272532573176966791180) (lf 5436465229) (lf 5436465229)) (node (lf 7315726385) (lf 8707908152260916215888) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080579607) (lf 98965710602256) (lf 2080579607) (lf 2080579607)) (node (lf 1405158271937331252) (lf 9298167936022699835476) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2023635) (lf 7231916388498450808846) (lf 2023635) (lf 2023635)) (lf 14020088513050675347548))) (node (node (node (lf 11074183301) (lf 3244349) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454617) (lf 819754091852234780) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 1004399485335765034) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101206689) (lf 1044939577892864062) (lf 15101206689) (lf 15101206689))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 113260301500446) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468941) (lf 792721504474628104) (lf 59929625468941) (lf 59929625468941)) (node (lf 1908937) (lf 1071953475719856176) (lf 1908937) (lf 1908937))) (node (node (lf 88520417976457) (lf 954870335869190202) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 9298113876334496874550) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 1071944681640542220) (lf 5436416017) (lf 5436416017)) (lf 2007157)) (node (node (lf 1253401) (lf 9298077826646756917264) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 936823495659749384) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 8707908115977032499214) (lf 14564368585) (lf 14564368585)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 1315106070263537698) (lf 1008908577555300380) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 13893165191) (lf 122608297689144) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 8781451909986754379812) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (node (lf 7449485355) (lf 927851485944463432) (lf 7449485355) (lf 7449485355)) (node (lf 130306155323533) (lf 7674611221371986198536) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501035) (lf 8781713125362212110384) (lf 8389501035) (lf 8389501035))) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 116560715481146) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 1062926485121597452) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443547829)) (node (node (lf 972865490711134356) (lf 1008889885857382424) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1423172670513905692) (lf 1044957718492545036) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1827037) (lf 8560081965106489327636) (lf 1827037) (lf 1827037)) (lf 3326221)))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 6241361933) (lf 7084387477402337886232) (lf 6241361933) (lf 6241361933)) (node (lf 105565935583414) (lf 1062972117538930708) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389369941) (lf 1071947981517602854) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268844169) (lf 3391835) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 15033171996) (lf 11208532105) (lf 11208532105)) (node (lf 128107668906181) (lf 1071986467847127148) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 7674701309857208188966) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764490) (lf 138551552344092) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450033) (lf 7600923348458071916596) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8560145008904202862600) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040935654) (lf 1099008059235991608) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516071190661) (lf 9663905808) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 7674584203072756809742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8389615675))) (node (node (node (lf 2483134469) (lf 3457327) (lf 2483134469) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 9298167903037351002136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 130856850292846) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 855781796473192498) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 7379535385880762466334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772278987) (lf 6124958618387998687240) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 8781587021274110623786) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 12080144436) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 7822257256844736544822) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523123217) (lf 8559928838321111941132) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385143260282928) (lf 8781713156148537688168) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2080563207) (lf 102264245534736) (lf 2080563207) (lf 2080563207)) (node (lf 4228341811) (lf 1004379691844468744) (lf 4228341811) (lf 4228341811)) (node (lf 1826967) (lf 8781442890692871716878) (lf 1826967) (lf 1826967)) (lf 16980549853))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 1008911880453079192) (lf 1008905279020367900) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289221) (lf 1062972119015325738) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 1071964474192019524) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3195253) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 138549069316126) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1062937482117349384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 8707718983484380266544) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817677) (lf 12483584058) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557187621) (lf 138550679928886) (lf 3557187621) (lf 3557187621)) (node (lf 114912858316945) (lf 8781397853597086302220) (lf 114912858316945) (lf 114912858316945)) (lf 112434676543674628493180980)) (node (node (lf 10330573028832560988180) (lf 116557896908816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998013082) (lf 1004380791624548364) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843417) (lf 801728704534691860) (lf 1843417) (lf 1843417)) (lf 3326211))) (node (node (node (lf 40133315338247) (lf 3391821) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148121765) (lf 954868679756480540) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 950373883335802942) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1062939679261130788) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259855) (lf 13691617356) (lf 4228259855) (lf 4228259855)) (node (lf 130306960629901) (lf 7231916385199915925512) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 8781505960878864318514) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751396) (lf 7527172407557188288576) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728707) (lf 8560226075896518934540) (lf 1728707) (lf 1728707)) (lf 139104664330421)) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 122606285078542) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 9002812830075578630164) (lf 1810587) (lf 1810587)) (lf 3457297)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 7527136356769936703512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015844192414) (lf 122606956314666) (lf 105015844192414) (lf 105015844192414)) (node (lf 8389369885) (lf 936842191719497770) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733513) (lf 954857689606422558) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 5239505895649074839560) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 9002947947960004640806) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 1597468) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 105565196386356) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125297862) (lf 8560226073697495678984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407344877774) (lf 8707800055974254477374) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 810731505810817156) (lf 819749699845537808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161174) (lf 113263388508236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 581655) (lf 8560036925811680657422) (lf 581655) (lf 581655)) (lf 16846315707))) (node (node (node (lf 4630814725) (lf 3227955) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 927828389891653660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 950357388916310052) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 107762877497400) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 129205167022219) (lf 102265185058846) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710789) (lf 7010402333927667777544) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 8781713122063677227050) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992845) (lf 864791188510081078) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 7600923349557583544374) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 738678309214519308) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219)) (node (node (lf 10268893319) (lf 8265006115321614434320) (lf 10268893319) (lf 10268893319)) (node (lf 3959775259) (lf 1004399483054063624) (lf 3959775259) (lf 3959775259)) (node (lf 9076798002143725928598) (lf 8781505941087655018510) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2072769))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 864791188308672540) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 122607358115888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1098992669026058320) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907620) (lf 12081004596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 7674584199774221926408) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 8707746005082144538672) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 1135012670153392192) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825639445) (lf 7822284280641524072506) (lf 3825639445) (lf 3825639445)) (node (lf 123709085556937) (lf 7231916387398939181068) (lf 123709085556937) (lf 123709085556937)) (lf 16443662517)) (node (node (lf 84122774184073) (lf 94568200765464) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140539) (lf 1004392886252634124) (lf 8389140539) (lf 8389140539)) (node (lf 1777817) (lf 1098966279941685268) (lf 1777817) (lf 1777817)) (lf 3178761))) (node (node (node (lf 9740205138888510980100) (lf 3440975) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 918844280247222300) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 1071979319612260414) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 8781505953182282924068) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789794823) (lf 107214463729692) (lf 43432789794823) (lf 43432789794823)) (node (lf 2886000655) (lf 1135023665873649748) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898132620) (lf 8781442887394336833544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 936853181466918968) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 7600977398250670227520) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8781695091172493295628) (lf 64327135043605) (lf 64327135043605)) (lf 2023667)) (node (node (lf 3959660571) (lf 837764098891923480) (lf 3959660571) (lf 3959660571)) (node (lf 4362592311) (lf 1004399483456716814) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 8707908119275567382548) (lf 1728715) (lf 1728715)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p32977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7444f8ced11623484265863d15fe1ef457e48b18d3a2364383484d8a06333425e884d1a3610dc01e8448909b140c5e6843900a61a8c46a845e900315f42bf8d1b0fd310e402986a308bd0346261867f0a06333445987cb0fd2200442688bd11ae1d643aa857d0afe196468d843900a61a8c23084bd01a21bcc690486387861c72068c4bd09ea32b410a83f5042a00d468484210752062c00580d1023a0ca2223cce504be140c66684c30546347c33f86a9088e15f42bf8d1b0872014c351845f08ea1b0c45888b70f8e1f4c41688490956017c7d98cc0888f33941518d1f0d52342433f874f0a0633345e684471a3610e402986a310c61b0c23a845f08ba235631385d10b2d218e33f825f116222cc45b87c70f961f4c416880111ae21242558759075e000400483eb0319111e2818ccd007a10fc21b82a31a3e130c33f825f11aa1f1c41684ab00be33047d988450f96218c46b844715ba1d627d9cd09075e108439fc73f19a92b7626187a515ba1eac6904ced8ba2166256ec69d0e0a236636c86df19d9235621b867f10c223542248759097a1bc43d287091a4122b647188308e7f052419445038986099402785031a421a74142829505460d3c1b6837319ca347c6818d250cfe1cfc3d287d58e0a1b6436f8d23060233ba281c8ad0a051cfe39f82630faa3422281c503195a013c261829519ca23646778add01ca3cfe0aa8cd495bb02c47d148d98986099479f8503195a02d416245038a0622b6684834f06da0dcc6818d250f56098c39f86850fab0a541518ce51a3e0dfc3aa88d50f8e20b441d84ab00120cba281c0c5009e130c6848265050a1a8c3508d1b1a4a13343ea44fd8a0617cc27e47d58dda1eac1b08add15b218ac28144c385ae0b541648d21195a33bc36a80a71f6622b468d86a309860a541518323064233946848d1f0d521f546668fb7034e19f421c857d0b2234943d583610eb2235c46c87cb0f9e22cc45f86c30de611d425e845c9f6f09840b681771a060ef41bf82b71066237c1a8883f065529562ee84a88fab347c33e8d09087232b40bf8215006a0d7c3ea84bd08ba11842e784a90b763dcc17f82fd19aa330468a87ed8462094a3eac0a70daa098406a87e70fda1f1c3ea883111820adc37983df14a5130e4568d1b0d460b5c69082d5195a0b246778fb3014e1b541a78a55199a1ffc681836f1a4a1a1469287ab199a00d410a80a70daa09845e78bcb179a3edc3e38831056e0f041df84c31f771bcc06a8fb99182133e44e87ec8987085421c84bd099e130c22e84610bda173c44a85970fba18a4310889f0c862a527dbc035042a10e43f388d501aa12f42308fb58afa1d623ffc035042a10e40538261077a05bc15b88310f8e1f9c3ff80d5031a12f42be846094ab0d3c36a826106da0dcc6818d25077a1a143d5873f056e20c43e388d50ea922b616a8cad059233bc05382d71a421b541308687099a00e445688651a060ef415b88310f8e1f9c45d80d50de608543d58ccd06e63492432c039086e0db41b78ccd1a4a08542bf80d508921fac46f8864915b0b54656803905ae34842668687086e0b246778fb3014e1b54132829505460c8c6728d091a3e1aa445687c70fce210c43088bb01aa112437982150afa0fac1f68ccd0766073c0d448ad9a4232b42668687087e10dc05386d504c220c445682ff056e197c6608301076a0ef439e8d231a060d2c00d802102ee0454666851b042a0d7c27e8a549f67029c36a826104ca004c01680530502013c68d8ccd086e1a1c266821501aa1f9c3f587c70f9e20c443282b708920ed41de857f1a0634947d8c74706953ebe17e8d15014e32b416a8fad815633040a08fab86523ea62168cd49f4f237c4124fa58d1200ec13a4fa385fe33027d0ccc11a4602ec7cfc6e505893e7641888e311751c2e31085cd0ca11c2638486630e153e6e3f8811991d6205a08bc117003204627ccc0c10c153e5e05d86df058d3e5635c871f8db21c7a438c8cf10e13e4e6728cf905d233ba68ec6350baa15943284ced99da0c04691847b1a3933b6677847b19d93e4631a85750b9a16fa7c7c6350aaa12c42904f8d81ce188c12c4f5b8c6e3d6a24bc497091a16fa7c5c6e50e312fa65f48beb0b7d3e261e1834d0ce20b1a7c3c6e705893e1620e8c429f073dd438a4f8187b23dfe3d0879f0cf53df67aa823f1ef708240154f7988d211ac14944ab8d520a22252c4ab0b4e12927bbc4390b221a7c2304f758dc61b843054f738bba07c27b8c5dd03e53dbe4508f6d91d222227b5c2090185204e30c85830432222c47088129ed3184c10c863f1ecf204447488a09ecb12e4293488384ca099c15747db8fb6220a127c24f14793d8e35687169ec3066c0f84f5f8c6e119c25885530a413d7631a85591eb7119c2924f5988ce18d42ac85209eaf1e743dd471d8dca0b1a38dc71d0cd21c6a1e9c81711d620120fac5df03e507ae0fa85ab03d50f461e9860907a13d560e18207047d3d4e37a86fb0cf5292e52583dd15cd3d4618f8549019a04da7a3c63303f23d1a7a7c6f70dfa19ea7a6c20b04713d2e2dc85a9013a129a7a4c4370a9615142224f4788023d0a7a2c62f0b8218343204f438372087a7a0c62f0aa2172432240b3816602dc3054f3f8cea198c02782849e7b05dc1a44f3b84ba09c279cc04901cd) (ReplayFast.packedGroup 6 0x5dc1b88fb09fd3208c472884490d311846778869195a3fa467282fd1a2a3fac17f8cc102823ea47f7841304a633527f7ccd51fdb08c420d4feb88c233bc7f48ce505fa34541908cd505fe3304118841c9fd3342401e8cdf10d232b41ae82d91a421a242308cef04ba09bc368803d19be097441088e310623fa415b83b51f693fa641188e5108a342401e8cdf06ba19a413580ab198201ac7eec29306fa0e347ee4fb58da200f466f825d056e0ee47f28d1490d31b442308cef1a1200f466f825d006e029c4348d210db2348c1ae8fb51042238c41882b7060a0ed41808d1519ca3f961c68fb69f6b00f466f88db84ba09b2434c461007a031437682e48fdb05243f648679006231441348658c42165a416c7830f97176c367879288c309ac01e82cd0596348465688691f6a33342308007069a0d1c010837b0e3a348c39087ca8b0f12f4266886488c3085401e8cdf04ba1a2401b8d0906ba09d441388c511b6209446f87eb04d6199433886770e7a1d1c1638d25002202843d5875710ce0352003c2cb195a333410a803d19be09741668d210d1200dc684835d04ea209446f87eb04d62f345e880070022009405082bd088e03541bd84bd099a346c34f846108ba19ec2c3878708d212a42df86b30d5a0e3c6728d2306163452003c37d059632b466682151a1200f466f825d059a3484344803706ba09d441088e3105a209446f87eb10462394422826b0e3a348c0038fdd9a2a108c1d78d08800f0df401e8cdf006e09741c68ce50d560a241868057000e3304067811d15b13ed6684803d19be09741668d210d120b2c656803706ba09d4434882511be22fc1358fdd06e234943d58fe51f693f9e135838d069a3e24335801905253ed63d58177007a337c12e8689006e34241ae8275104e231446d8fb503413f9601e8cdf0d1200440288d1b099a1bcc36882c69fbb05dc1668d21059632b4434803d19be097434480371a120d7413a8827118a236c135834b1f6219c439e8d250f561d5c2be81a500220b1a434c03d19be097434480371a120d7413a8829113a21a441288df109e0ed41e18d1508460fc41f787ab042a3494666837102ee067c0d180511fb93f8e05d82c49fc30b341658d21195a1eac10a83f29fbf0bf468a4fdd9a3615f47edc437099a11227ecc00f15b32b640884fd7915a20827eac89d10d13f4e3d287031fa3198438b4fcf8f9e20827e6c6831e753f2e27284f70c153f26024819e9f8f1aa43614fc5816a0b027e1c4f30c153f0636a86f29f7f11ac0154fbd814e03527dbc26b0cd219c4149801b069922f6135801900420a4c335834c90c733e41358ce505e63e4c17a82f11982348c68a80bb10c500b634c803d19be00b401f803b006e346c6668cad0872164445e4f7784ba1a341b4826e95ff028c09080ce91bb01442c881a6916b1aec2df47d980a23dda3e3c7d911b90cbe46f88b4807b2bfc3e38cef007a33e41778d230d720a6468f872f065e1c5a7d9c20f041a00aa7d7ccc10d723e86035829295ff1f1c01e8f92934319c438b47c58f8a00323e3c03d19f234242148fa1007a33e413287c71a2a2bfc6728faf003202d405d8cad02ce330409089a105f6348c37286b9058610341494faf95fe339414c8d1f1f4200f467c82650e5e08d469048d980d60b1433482928f8f236401e8cf901761f1a46cc03d19f2236437282f91a45236646c8fa1807a33e41688d2115fe339414c872f1a3d33b610683d495ff00f414382b115fe2f3e3728f6295ff00f457f8cf88f931f240064bcb8d3a1c1257fc2f51a452b7646f884e95b308c466a48d984ca0b1246ac6e70c15230e21c88bd89ea118245bc4f109c2182a41dc8e3107522ce30284fe90cf12f443348b18f1616fa433c57d0afe21962308d1a909b10e4230483d80e216fa3e9c7d311b61d52417c8c511b520066918cc101761c723eec51d0b7d1f563ec88c28f9f238c41647cb8f1a347a3e3c2f7198119fe381865b8db61b7430545038db21c5a261ccef19f23e4c175838d1a2912ae33d802b052219ec015878708ff072c1d1444780420ae41a5432f8db2348201ecd090a0633341af8295007908d636f82c4807b130c672803d046a33bc1328d1506160c247d04235807a345417e8ce481a322b4425403d99ca097c2818ccd098634240688d21046a33bc01e802d0096014c6568d1b09fa08540538687099a2b6443280d51a061f9c0b7837f077a1f1c41d832a807b00f469280d11a4208d467786d50d42339412f8503199a130c6848265050a0dbc681816f06fe0ef4195883f0f9e20cc7d782b6846b00f469280d10d42339412f8503199a130c6848265088e0a14151836f1a3e340c0b7837f046a028405d80b5198232b402f8035095620bc3e587c9107a003432d832e846b3334681816f04be2f345e882c5058219cc37486e5076a0f24691832b107a1f2c41784ab061a015c660802b02fa16ec11a851f0235111e690804b00a632b468d84fd099a2bda068cce5007a349435084c30f6a1f5201ecce5088e00f41518d1e807b130c01e87a50f56348434e87d4807b342433f8503199a1aa406886c308ea20043ac88db0fa6219c1c483870e9e213423b803d1a3511de21c80530d46117201ec503199a11d440084c30cfe1d3c5e78bcb179a10dc21f803d08fe11dc22485a11122)) (q (ReplayFast.packedGroup 6 0x3d41114fb58ebe1dbc33d4faf863610aa7d6c33307a13eae19983d49f43177c0f74f9f91d6227a7c9c5df10613e361048103046d291e2e28571148d3cfe45388a910b5349608f82189a431e0c0e48d1f86660e7a68dc41303923d325e8c5c90c812b7623384a891cf23a447348898c660ff4102821e90db2224474886c90c7177c431488b91c2222a56cc5710b8216147b78f44948f16140eb88bf911223a440348b5911223a440c4863848606f40f74831838207ba412c75b0ece19ea408c8e91021200603a81388fdb205c47588548e7f06f47a6470b8c6a1c2a2c3c209047109c601f827089cb189c2258594898712e47ac4427816a3e7a1b2c6e50e2d0b063c088b481d320ec410402d82820392003c00710c600b4003826b007a03a468a838d1f6e22f416082c7198233bc1838d231ec60aca160c26d056503a60038cf901d20bac67740e9805a001c67c826b05f20bdc400402d9a1200f466f800719f209ac0748d15084e0d74016882311ca211417882f905ee33946918cc10d7201ac149837d075d09b63598fa0805b342401e8cdf06ba00b2074c3b5000e33e41e183c7078a33bc07482ef1a4503a6684803d19be0d740038cf919de10a4016882511be213c1f887a51042238c4188bcd17a209b436886d51a423f4c0748fcb05b909b6003803d19be33bc135825d056e02ac7c984c31f5d03a636886d51a423f4438240079a1200f466f835d007a337c0748cad006e0d94003825d05820ed41e18cef04da029c410882511c6237c41887eb056e1b4436a86d71a42348c27284bd01a604747d544e59fa21c1a160c2c109ca33ba160c365000e09ac16082c3004202ec3728fe71982348c1868ce489cb0d942178007065233540a48cc105fe0c1c6728d23071a3edc7d140ed817e182a074c26b000e03b47e28cef01d205041b280071f5509d635682ae81d303a469080ed04ea00b441088e310620d94003826b17a2330405582ff19ca0e347da83071a461ae41498719003601c41a685210cca139438340e986ca09ac074801901621fb2074c0070e7e0d942c3873f01da0d94003826b05fe3394183838d1a461ae4149800f01d20c9c20b473f8daa00f466f868901da09d4016882511be22fc41088e310620d94003825d097a1bcc217873f198202ac15b83df07ca291a076c365000e342401e8cdf04ba0ed41e18cef06ba00b441088e3106203b469086d51f5a0ada2c3c587198103b65e88bcd06ca0f1c1e28fcb000e03b23f6ccc1060e0bfc6918ce50d720e34149458782823f6407440ed9e7e03ae075801101d9118656e882486cb0d9468a80071a12108c57643658866335213acd09007a337c1b18365199a3ea4692400788c23424135803d19be09745e68bd106ba1fb467782cd059634846568689006e09d441288df117e213c56c8d230da6001c69287ab0e421bcc68f84bd099a346c21c86951fba0ed47f083f5042a3354666817700a207742c38fdf03363e327f0cd09179a2f4421084231a2a1e2c7ef81bd071e10527efc6950872125c22c845d0ba601440f84fdd807a337c3f68cef059a34843448ad91a460974684835d059632b401b8275104a237c45f80071a4a1eac3908d1f0da61bcc2668d1b0d2a10e425e884f08c209ac5e68bd11fc20fc4666842302ee014468a8cd50b0e11741e181dd0336125c7c6c7490695001e00383b51f19001e3a3803d19be0974684835d0fda33bc1668d210d120b2c656803704ea209c462880308c2073c1358fa9199a001c10a8fdc9f1b3f7c01e8cdf04ba34241ae87ed19de0b346908689059632b401b8275104a237c4278f8d07e6108c10a8d15199a0f0c7d44fdf8e8e00f466f825d1a120d743f68cef059a348434482cb195a00dc13a8827118a200c23081cf04d63fac7c6842307d634541e18fde9fd71d1c01e8cdf04ba34241ae87ed19de0b346908689059632b401b8275104e23144018461039e09ac1da83e51fbf3ea466680071fbb062c0b6834c9f5309ac7f54f8d8e8e34243f68cef007a337c12e835d059a348434482cb195a00dc13a882511be213c41188e5108a11840e7826b1f192b663f68cef059a34841658cad08c2073c56c4f8d87de0854666817706e20d241be83b095b300f466f825d1a120d74344803704ea208c47288451a1200f466f835d17a22b6468a842307652b66372826b07860b1c38b871b0176030435b85208fdb1fb467283011a460c8c190803d0fda33947ef82ff19820ad45e68bd11fe61b6417280b119aa08c420d8111078a003c7c68f7490d31b6417247ed86461fb435c8ad91a460c1c66047ed88c2073c684803d19be0d74016882311ca21143f6882111c620c4190826b04ba0a4c0358cc101560c0c68a83071a46105c1da82b70da21c5a3f6cd09007a337c1ae837d071a0eb42118d1488c309ac3f68ce510d201ac2308cef1a1200f466f835d005a208c472884506463f7456cc06b1a1200f466f835d005a208447188310cd60a3435c8d230dae0c1468a8fa900422b627d4c26b007a337c12e834d076a0adc0508ad890d31fb4672886908c233bc66083071a463e8e35c8716805b00f466f825d00591fb62308cef1fbe1fb47d1402d84de3ddc13686891a4a00b469047ed9f521fb466a4ff39ec60aba7f8c0bd0a3204447f7c0690b7d214646288509fd7) (ReplayFast.packedGroup 6 0x19040fc90a9913e046410e506d8136176c367906ca14f160c852cf6d11421902851c879111921b62c18f6d114218fa39ac615088221b42c145078a0e1cd43edc7db11a142860e1802aa13f08dc1058416a13b1bc439b509b8b920cb284cc07503a9425e34f845c99bf340c1a98cdea12b12c428f509388ca1432848c7130a19423e2578508a11b18fc7b78584a117070c0be50898d720a4a843c47706f54216003803d06ed420e34a845ca10322fc0ea447f851611fa83fc1d91012228c196507d895e141a804c36d05320e827fec33307353f9e31d87c29fb73f647f9819d08b912163c9843f0d7e12127d2c05108b91f363e680d29f1312c42904f858f8a210a7bec5db0d9e129c2dc87929ed31b3c25247cd8f9a1faa7b0c7830f251f263e487e095b3010c023859491d7072c474c0670b7d23963b88fd891c711547ec48e18e9e1bb43d748df838a00aa46cc52f0de221d6268850710f621d23ffc3590ffd235e3178ffc919f18e47be48138ae2204a462c62f1ed122e63068ad8915f09ac7c448a98c723e1244ec62f201109c6347827091370f0c7f3489984d2236244bc6871fb5111e01184468c8b09747d243318ba63d82127c245049d08863198220865b18bc322426384c60cb2195c26306610ade131832a84c3098415b4445886e1112224c437089109be12e826e8a1318c428445858ae216122c0c5710b01190e3178642844b18cc112421d8c660872111c63304451436318850c8a0f18c4283450b8c62142a139c25d04e51fe645487f88f9b237c3e6484791be211a3e4c8e50f91225647288d6904723944114879919e21e23fbc8cf0fed168647085a08faf23a43eb487791d221da3fec8eb0ff905c64758170906b23ac41a485390a622e2435c85310d51f8e44e87e2909323144244803918a200a3e2c8e30f89197e457865e8bdb226c2f64893913217b23fec8950bd91f5e44b85ec8b43224c2d041718ffa05c2006c7d700191f463e8800c8f9b1f3400642898d52097e12f82888c7b18bc31e507b8372087e319821ea0f3172431fc62f0c7d3fae2e786271fd541de0de82388b2718a42c94fff8c6a3ffa2c3c6390b0d3f4e1358fd28e7f18e439f426d84ce09b27f1c2691fc5109e13484269f2f09a47cb4fb184d63ec27bcc2671ef141d635c8f8a9f0f09a47c34f658c6e3d9238ec2690e390a16132828488b310e422c445f8872117a3a6c5790e9905f62bd817c8527099c14946518c6a19422cac5750b2916662ba8598897710f425d445b8872116a22ec43908b9148631b852088e710ec23942c784d20b1a161c26905850b1613482c48a4718dc291451f8c6e147a292c6370a49149e31b852699bf00f466f4d03800e340a1a5c26b06950d36135834c869309ac1a4434584d60d121a3c26b068d3cf61358f3ca0e707040fa423d8c7208f211bc639046d3d3631c8f4c847318e411c423b8c7208ea82fc5d520bd40be209902e9eab18e47aa5071818a04ea11fc639047d41be23485bea0db119c2ad84a8a0d712c427f50699f1a00aa2c9c5750ee6164a833c63708ce16fa832c74f0f253e3631c8f8ca0c7104c0e4839ea0c312b406284fea0bf18d4311855f0ca121b6436848497a318bc5e8505d8206041c015481791d6205c7a146418c5e190282dc1f91e85416625886230aaa13e282bc633035e087a439c79b0f3219ea437c5f70c121eea42fc8e110dd2036406848710be21ca40ac85f102920fe46f883ea0ab03346a450138ba6404a2c1c5710b054076319901ca0a7231c39c5051827221bc47087f4a09f1194244504d90f61fc2814c61d2051412e1268d1ca0071744801504984ca0dda823c04f0341411630981f9103f18cc40f50138eee404a821c1af03ad165e2ba86290b2d410610784b50c1540fe1b48e74a07b15c40bf85849e8718cc7a147fb90be1fea81dc8090fe921ee475887aa0731ab438a42358f3a3eaa0edc2690469074e0ed859d03a5400e2ba9002a06f14ec309862f095e3a343f887f711d6233c43d88a50a12166c31f4feb8aea3faa746c0cd0a6204da272c57509c9233646788cc9b373a346cd83071d25164e2288592a0071da480150138aea18a48095035837a18e4120823703e607bc0818191203120e642f8838906f233c41b50338aea404a818c19d032a00aa817c6390392082c11f502d8b7616e41cf502b8c521eea814c0cd0431409e258860aa04b181c280439d832e00aa1cdc39b0b7a0e72811c5d303dd40862fa85f707a9407e258856e9a3718e468d501d843e1fb63f6842aa03702647b850198116020c015484191d62102448c8eb1122168280bcf3f0855165e2e9859690bb217c42e4881919e220280ac07b03b13d0e2058f42a027066c2cb463d8b8e152c31e501186660e82807c5790c154036059802aa01701ec0ea50058c724012804c5c70a9a18fa803c5b50b7a40162078f4ca00718a42cb4bd18c262f42800c5d710cb15d4432481f97a206bc455821f10be207a7ffc6230ac619427fec6130b922f440eb8ffb9146202647088089ff31e043bf867a9f3f3e7c40b4ff78a2e1c627fac5750c4e165a7f9c5750b2d3fae22585929fc338c47efce190602384a7eece3d0852389a7ecc5750b25229e45488a69fa705dc1a243d387a6075a444c1af11113f4623585be9f8b0ea42154fb78c66))) (q (q (ReplayFast.packedGroup 6 0x39a8f3c0b501cd479613382650559478e02780530b29478633686730e31477e3318718a3bb0fdc82250f5a1ea20628edc819019a187487a51d98b9a18848eacfd923aa3fca8ebcff31fb205dc8eac051033d474e2fa85f707ad47461608292a39f15b4272856aa39b3d548e6823f119e181c2378520a39b16ec0e38521239712e401551c98a4a148c2dd8607047d13962e784e4a38f15240668d60a38b0bcc70b51c3809201342ca505d847241747bdc239047a08ec0e38f7aa3830234042802a850b012c14251bf816204528dec5c90c8146ee429882aa373082c11d51b78232416a8dac5ab0b76129a8b8d17120f546760d78ae69c0f11bc08485209baf375c1ac919c9baf375c1b38e068473081c0e18238a3671d4c45c50a58c1a42928d8d15b0889422e103908aa35f070c8024b03835e2c0a8d6c1b31605235e0d988d6a357010407351a98a5a469e257850aa34b03d418e8136a3471d2c1a450a1838e42821e9c1830b8a07e41e951a18e262ea28cfc1f920ad291e0c28a46a29f1854220914ea33b0d5c6ea43d383720f4c83d519b9f4e1faa8ccc2dd1f2e0b9a8cbc173039946560d783d320ad464e028884c893b127424785be8d5f1ac435785bea303152c5904a2b8c1a1612230c5c10b8a170c51543f584de11841fa4e3b9c760d6c8c042858d3a0b6c14251918c72107a8c1c1b303ad38ee8c18e3aa31f11042c151858e923cf27c3c3d51f0e0f42523c617148d460e1ab8e0ea3030da470341db85a6076a8b5c32105cd458615d867a9c97110472550b59a5632d40958d889f0b15443214d25a3021282581c18111ad2bce0c0918295d310341999020835306e48b541a38352004c0d148c58a8e03344624ae78306235a551d1070a19291e0d98753148d2a7635982929407004404f41ad935206b240ac1af03f217140c1861921021614443888f02322054692821c93531f0457648b5843e22d42c2492d83020e9c46b4899817600aa1c2c089005506c605d8898835b2bb43df8b01140a0e145018a4d15da45840d68aa1160610443c181c9073e2b9c19983ed15b506b6576837d030618645e888a1114622ac4088f6d10121fec2c285830e9e10dc54e8247154624b44d4855115e6074c85a81d515d206b40d881ff07c2086406480c71f0942d685a902e95e701ec4168af295472bb45e888a1153a3db4873918b0f0610440e4839f06662b7a54ec61903063db42c2874f15460f948738a9d153610348c25161870a280c5268b0515da463c57181830c322f444508f6d0b0a1d3c45188090366235c0ea9161135601ec57a518f848e2a928c6c4791121205e40b889ea30f0edc1f84bcb8dbe2f2a1c2cb01149a280c502838515da10c48c3918a95cf0f94573518b960e46261f28aeaa30f2c140d781830c322bb45e888d711423db42c283610e9e2b7c8c2c78322ce0ccc3c9839b0c670a641bb4385835e060c30c85710c662c14571904517a2235c1c2889f1142228c4488f6d101216142c181d50e9e11e48b08af4948f0e9c5235183874e075a7dbc1af1f6d4606023884ca2ff10f4305517d820208728bdc1ab073d45e621f84faa2ef22ac8bac7fb027145ce306863ea2e33e7c7a2516f863a03d409c516d896214028b5c40b1f6d45a637480c10589459e2d585a9081a347a8b2c409044108d61058234a08f0ccc11a837906ee05d4823465f8cbe3f5422250fb81ee43ec285516381ee08728b0c07503a243dc7be515f840a102482b4a03940628042e48afc940717142e08a02a2bb09cc8adc86b1055456634d845ca2af00ac8aac209021a08da8a9c1f9043d454623985be8d9b128c36684a8a29f160485184d8a29b11046ba514b81ea08828a4c4b50a013d9e7b38640a28f02c40725145838207ca8a1c4670a3d450687988a0a27f021c0df81ec8bcf179c26b50e98de243a4268513d8a4e052c28f513b810e06fc8865139895e1ff289bc77f0e9944d6026845aa26716f40f751318c0e13fa897c69f08bd41f6232907ca25b18342e0853f088221b2895c109005542968528584a253117c34d84fea24f01ac1495125a1ca1eea891c2150b094486376873aa23f025c0f5511d837a446e04b81f2a2330d043a651178cc2198c38b5115837a4432889c5a70b7607c2888c6cb0cf5443e2588526a21b177c0f8509188ca4242885c6a3109944262de81f2a20f22044525105837a07ca881c52d20f944063a7843f1ef9101e203820520f543fe3bf8346a1fb133439d50fb8bd2087287cc6bf0e7543de21f8582a1eb204410c50f3819a43427c2cf85075d43c630287baa1df013422e50ed95b20aca840d0810b0943ae26b90e98bce1eba873c617030a1d4c2c247d190a21f42872c6050a01438e023809e88a3173c3b684511fb143863679082a1bf018404f50dd8036067a86dc88110393f460348fd0a1b321cc305503d8e9e40f286bc6bf09114356023804109f9434e27c804d08bd434630e881110ee08642f484d28d9b1b3442650cf896619ea866c785066e1d32865c3cf0c154326105823ea18f010c04f50c58042067a861c04109f543062318f8ea17f167c24350bd8e2603e46e550bb83660e9c0ec50b9896a13ea85bc04708b542d607790b3863a04e2858c4b30c15237e0e588dea15f06bc0fc821ca15b046444f86409edf3dbc2c050ab8c26) (ReplayFast.packedGroup 6 0x17ec2da85b716ca2e241ec83d517d20e84080923d17ed3096612834f0c72461c1f88c2b076a106a604c3af18512fce2fe85fb17e62fe46048be907aa0c8c02b8c3d98c210a46374c3ba336033a604c5b50b6e0e7c131827706ee09dc00280c517e20b9c5fdc6350f6a1f0a5fcc6350c7209625f9cc29084610a46158c2304c62fc61668bbc97d318e420e4be1822e2fda5ebcc23085230a25eac5fd0bf616d42db863907aa0e8420e4bd397a631b2148c29107412eee0c882569247106c1cf48a985f60bd4601923d1895127e33182c685a71024563425f8c72106a02bc63908060fec55f40058c6e015c491800500ae127c13b8bbb00ea0c5c169925520720ab202ec05d04bd0b4e0028057093e0d3c454803111b609dc5dd82d3104e20bc428884919321a245e9872f192a1e3464e87ab18e20dec1bb83f102ee0ebc3aa83b506fa1cf41a64bbd8bf618d42f78bbc97a710a46384bbda48e1f0a5ddc31705be0b7431b863917a602c408d811700d604fc60e82e9183d127e02b8005062e09dc31b8639093e0b7c16e8bd30162002408d8bbd00d60ba45dd4bd38c6e2f4c7ca8bd517fa0ba45fd4bd585da49125e9cc5905da3032004c6370c7200225dbc11d022d127e02b8005093e0b4c5f88bb70c6e18e47ca8be105e62f5c05d8bd2893f015c002831704ee18dc31a82e724822f5464c872f0e623254646849f02a615b25f1c431186d2f6631b863917a7018408d4057800a015c5ec8bd28caf097413888db04de3ddc01d86830d12195a5ecc2d30c6e18e417d8be3022e050c5ec4be38e4a30225ecc72b0e4a321a5e9c00500ae18dc31c82ef05ea0bec6238bfd00d602c408d4bbf823a039a32bcbd31921015e002831704ee0b7417a82fb17c248f45eb4005915209dc1a785b30b6a18d42db86390b4a2f8c0028bd910421f3c32b82cb17d2015c5f0842f083a0e341bb876b0f85015e165863700ae2f5c18689238e362fc202bc2cb0c6e18e405d811702360c9402b841d0e360df45f886ab04bd195e0028be30c6e18e415b8beb18a6490463f830717f2300a15bc42f04c718e4924841c800b18dc31c8be5000a313c9208c6d060e2ffc058811b00d60c046244009827a045a002cbe317ca22a413b82d3069e31a4344826f10521f8c410883b18c218e413180051876305c31c8ab5124630f420e4005869e18d431c8421083a106c1be83b50786316c15b80050012308c12c8257023a053c0e7807d177d098e1a78c690d1209bc410883b0f9e318431b8639188a108420e841b06fa0ed41e18c5b04c60adc32b800904be312491e8bff020225d45f94c45869e31a4344826f104220ec6308639188a30ee1da8c3a988b318431c8c2308622d9420e8969187b0df45f94c3b8836305e2188c2297e702d4134834f0b6a16dc1da83c318b60e841ba82b7051601240b6802a97c709dc2fe85fb07ee2f8c1eb83d506662fcc5f28c1718be0e0c624923d24aa2ffc1878c6c982f18e455986370c722d340808bff2496308a5f9c2cd05962fcc60b840322d62d1a60bcbf30c722aca5f9c63908160ffc60b4be384ee2f8c5f982cd059630ec61e840322d62d9261ecc3b0c722afa61dc4090c720fec60bd16b158d2fce5f18be5016a1c746368bef8616312491e830f17fd2f8e31b8be3189e0c1438d8c6c97c730ec5f1830517da1c8462a4bed86160a746234be3860a2f8c16c8c5697b3097413888db04de00c401d86830d1a1a245f78bd305b22fb45db8bd9187a2fca5e9cbd3182e326c6428c3d8b22487a61dc6370e3630ea5f7cc9105b22fba61dc6370c722fc462c8303181a2fe60a0811697bf20cc3448fa704dd22a613b8bdf187630f45fc832311512fe661d86370c72495c19281170e362fe41838c44a4af30ec61ecc3d24820bbc62248a9987618dc31c811717f20c0c62188a92493492420d4c398df219ea5efc27717be0b2c61e8c39247a2fe492a82fb1889495631b907498730b2c31b863918722fe408b813f183130e661c82f3187940e631b86e52071494e05d871ca4a307e43098218a49f17ec31a85b70c7217bc2d287bb06e610cc926c1f104ad492e09f8116a49317f42fd9248a42b1dc490a51738b8245ca924c33307b1491e3b587baa48b0bcc623524380c2044a920c6370e3548fe01b88daa47b18dc31c923b817648e6035811aa46f3d542188236a46b0ddc2c88374a46701c403585209fef1b6435c8ff6a46300dc79d522f88ee117402382b2a45b125423b4df5a45a37d41b38e6ca45b0d641ab8de2a45717641268ffea4531c4c29c850aa44f1d1c1a451e9808204f48f4522582f20e3c1a452238db21c0a910c5d10c521da47ec4f6b821a3daa86cc62b21b1487e24d8695008e117a90ac5df03363fd490a8598a29f170c8a7521d82ea02e4015521b8b8e0cb290cc2c3058e02d417352178d961e4a90ac78303821e4c0f89213808e1a5424d845c9cc73994718872f1cc548460a7815d09f5483e16382dca41b2334452520b8c5218ac42652098026039a903c1b315cd48161bd81770699480e008802103414806007801b034147fe11480b9022142362e0908ca3fb1fec45551fb819a04ea8fcc087005547de01081a6a3eb01240d351278d72449a8f9c50b0bc218fa8f8c60f0c7d47be30785450c7d47b6087810d005547ae02691e98162)) (q (ReplayFast.packedGroup 6 0x1b3c1594705800a293232bc4270012226c02b8431023a18dc31c8bdd184604845f045a597d2109a299c6350c720952213c0050c6a18e42138a05154a2c1452691dd000a18e45528427149a281431a8b0505e24112213c005113616dc2d2842703e6092c4d54427800a025c4d543ad8c6e18d41d6842715f214dc57844278a76153457743ad8c6e18d44d389a50a66268a072c6431f3e088203ec5e30bd6207a004c0570c6e18e403e8009016248e4154407d80fa015c00280e5084e308c5fb82fb186d039602b8be700fb01f4218889a80fb226c02b84350e0a03940248bbb05e200141a786350c7231845e48c4318fa00c446d88290fc60eb48a382551806073c092807c875b055c3988c7881cb015c44d843506f603940a7878d056503961bd83750e8e1c1444d8057086a001403f834f0bfa17ec31a85b70c72169412a81cf03e201d402080e5004202d41eb834d06fa0bc46378c43075a3fa432b470591361efc02b889b086a00144618bbb0566490434887050dbe22a25ddc1e31839230e1bd869900ae001438286df0db222a61788c6118fe0bbc6294337809a1a6c461426380ea04ea02bc6370bfa17ec19b826307ee0f5c02b88a90e362ff2454c6370c722eea15bc00f0022046a131c2b7066e22a4131842d0c6e18e45fb8bbb864e045a454c6370c72300c08b814918550ade19b82b718a6490460442b7856e0cde44d8433066e30ac178c0050c722a94002840908162bac1788ae2866f0cdc21788a8866f10bc19b8bbd06ed226e0028aed00ff10845de889b17a601fc2108c4506ee0ccc2fe85fb0c7210740ed83d69137226c5eb842105462eec6228be318492eee44d8bd7052a2f4c210836f17a9226e5f28bbb0ce62f4c00285fd0bf6226c16283d891372fec44d8bd3084218e46234be597f6226c03f8421016a098a5ddcbbb17f6226c5e98c0100fe108431a85b70c7216945f2814f027e30340158049249930362d985b70c7201cc145841c97772f4c21085fd0c6a16dc31c8339177605f2600c5fd0bf62ffe135826907b1076e05a81da97f701fc0aa8be497df1bac33d4be798462fdc1768c1e81d303a41954bd3884218e420d8bd2977b2fec5de4be588422fe25f1c5b50b4a1ed43c94bd397a60be617c8c2a97a701fc21086350c72226c0aa82589137226c61e4aff97da09ca454c639052a2f8a03fc07f17a622a45fb8c2b084216d42db863904be107419983a1247a098a454cbd300fe10844548be5181a2bfc61e85fd0bf618e45f3836d04be0f6491e8be397c610725f3cbef04c52f96600842917fd22a62108bf917a601fc31a81491152300a5e9c07f08420be444d8bf90292108c60048678292045a3e3c7c7105501fe6148c3b084201fc5f2886724822f4c14c830d1891219e5fc86350c72219c2da85a515fe0dcc3c94be59876490417d8bd295ff18d42db86390b4a493203fcc2900fe30ec6258be517ce310401b8c5f084200141a7924117a62fec1bb8c730d1a09cc41484cf060e2bfc62883dd07862baa5f3c07f1876312c210842917ce18e45fd8377071a10725f3cc4924820c345e94be597ce10a45f24c4b88422ef261dc07f084230ea623c333083930ee31a88a98f8618e4454841d177a2fec5f1838d06ed22a65fc815b0b6a169492787b505461e4a03fc07f17d6108c5f3407f80fe226c03f8c3c90cf025c12b47078316219c91f407f88422fe40b0815b023a0d3c61d80370e0e22a463c8bc918f60164241923f00fe2fb63f188289153108445447078146108431a92410f862ef43c686910f4a00dc08e8005069e311c34682731042209c41488ad105e133c3aa80d3019e196425e83dd04c21c1c36f8c5917da314a623cc81084631ca61dc4210b6a169461d8bbc988b17ec2f787bb184930ee5fd87931876108c1518c4298770a8c6204c2997ae108431c8c29184a108c6158263066e106c5ea829506ee1ed45de4c258c6a1f0a60ec6350c72053c12a4c19806e028c60bcc3b04e530360a28bf897c716d42db83a307420cdc1314bd99856015e31c805705a6015c5b248a98c7222a4563805707fe0bc455948a98c6e100c0808b8885e317f42fd8faa800b22a41788005018a09dc19082dd24822f645f1843117ed2f8e60b82fb17c52f6691e80bb17b20aa2454c2f1000a031413b832105ba10d492088a917df02ec5f7407d80b201f25fecc0d17fa0c3c62c4c0d860a0c0c6064c09860e31fa5f8c5ef0b4a0db41b78ff297df18dc31c923d055205149214be98c6a18e408e82548acf11d42b3489b884a108c62f43378c720f0c20d42f9884630a2178c6370c720bc41918bf9022e1c6c5fb8c37060e2fc460f42f197d209dc00280c50c6e18d431c82e705ba0bc45fc8257066e490404b801f004a00a4154811b113622a2178cc2317de0ccc1e18c2b05f20bc417b8c37183a449c5fb4bef8c72106c7cb8c2b05ee2fda19bc6df04d618d431c8bf904ae025c15482b30d221acc33d8337067622f416348a998120be645482f917dd22a64548c609813303463f82f718d92fce83a82ac96f7171c5bd4be9800a031413b8be917f20c8c1738bfb06ed2fa65f98277000a0d3c2fe85fb0c72306491f8827109221446128c45147a0f9455a83d517d20df46044c4597e60d3c0028277183248fc4138851184a29f41f286370bfa) (q (ReplayFast.packedGroup 6 0x227c83c51f3903a0464440889f23e5459607a916482fb0cfc0be4817902e18fa7b3c6131ece49425bcc53916f140362d881bf20194a9e23685bea4ff01442515109a4fe227a2d4c5a922114a963808aeca547060c2c252a188122cd294fc70101c249f294ec40920894a6e00a8027033d4a6610a84d496ef152c2a28b76a4371a6c42648a782ee013c0d342f180a20bc2039c28b00e5216e42d88a724354a5e2a5832ca52b169c29052938b2a425c7f9510388ca486c44f887b220549c631580e10e0249c2948d0cd251f3d4c3dd4c4583223112946c5dd033241f2945d20d0e711d863b09118a51309ac13483d0a4c71584931502b8eee40aa10fc1af043d4a1e03a817f03d54a167038fb2a5071a6c34c8fd8a50301240d0527f90f6461a93ec27706460b9a7c4c5571f113fbe0368fee903f184440f4c6f8c2231ba874c0610055275630d90e8902703342208812939f27544e38441139d31161068c44a25344a427d45738ae63f3c144527b812e0c8c0f982b3055206fc54e52798122065c0f552778ac61c2a902d205044149d618c8138a4e7153409d52718962155c27f526f8d0609ca936c2b907b11956195865504e5277e13b89de8fb71c4c3ed526b8d1e09ca934c06b0221470e8e180e6a0fb114c56c91c323c60152295c52b20f9499e2d6860aa4cb038427e526381c205aa930c5550ca1497e2b2870aa4bb1764328525b88aa2f7292cc6110c8129c61f38a708fb71ce43ed850ca03b100c18d901c8a27144c2df52578806088210fc1f90806087a847c52d211d223e3fd888ea4ab09dc159524f8f0e41ba640c4ad190149360e081f08d9b119c2ad86cca49702747b952498eea1d8c33d52479c52193c76d52458dd212ea921c319026d48fe19986568fdb06bc3f64fbf88763efa875c87711ce43aa91ecdcb0c9e364a636c549063a31b2692c55908ce17546928c5aa4731a6c34884a0a46f216421552198d7e0aba2f5c5eb043948167cd8136a3bb05fc84c51cb8aba381a623c3d9188e0f5a3f6c3190fd9463e3b986fd0f753d6e2ad8f5aa30f14bc0808c60a2d722042f6514f86ce39ea8a3c29308da1ae42934ef38cc23bca136c2a904da0aca5e4c66d087619cc21e8bc8a26702c4885512b88162d5288dc1c1074544461668708a217018408850e7892a124c159909d80a6442a846c45b08b211dc0238695056540ee81d8138a107026c158503982fe401613b837a9ff748141bb4fe982ee0d2a432c5cd10ca425c1d645e181820b1a26cc26504d20b72255c26b067e12aa26ac4d50bc21362760c3591d813f761e182de9f5709dc8b54f8d8926420a7b7c17707a93dae13b86571e2f0f0c16e4f158d361b743814f118dbe1c0a779c6690e053a2e36f82c69cf311ac04484a69cef0b6c3844e6f87360e8c0e2834a9ad312b423385269a7b3b3478887291e2931ce1558c7305650e3e1c8838f0b7d327633286710e05326e23584a8993314b48f84c97820a44aa64ac88b1125324615c83d6991f0a341584c8d88de149a099c7f70265321e1c682aa990b0a041734c8181de149a63ec69b232531ee23385a48a7f14fc2208f6f0c7d31e6291852708ce15ba639c065052531c6132837498df410c7fd91bc87fb10041fe8b3887f30fe455f4c6d8e2631843ed873698d315243898c610fb6109a630c713234d317e00780110221316e2ea855915b91fb607a84030fda088a62acc551c493166719864f1dd1314e717864f1dc9179e6298e448bc7178c2f34c578f0e11b47c843858baa156423384a10952011c1c24c558c9e3b22629c64f1e1531466338c8f0e52325a627c2770551312e21d85770b7d312606b80dd0055311619c8c40988735a42bf8d3c988306ec0be4c3d8b5244ca61dc26b04ce0e821fcc3fd07f1274e34a884c921f15242a2852f13a5240e486890f005524064818901005530ae8d387db0e7130a60e0911a983f0dec1ba8747069930762ea85590ca130362ae86510b4e16ac2908607046d185630a918e87f30fe45594af383662bca39ac5c30e693026306908c9807070c91b45738d0609ba0b8c57302e10bc634f82f0980312e47b54235882608d2138c5c521cd097612e8270912f00e444b486d8b8218344364bf7837a2fda1d6c5cd0759164e2e7859297fb1494291846f23952fee31e854b114a233439d4705866609fc13e870497ef090c8024875895e21d246cc4af0c3623625f5c54709b22bc48b94be9841618e43ce862b0c152f9e105823697cb01ec8594be3848206f40f98f8d203110967ee8423084a38925f0cbe106c20da473b4be19e2e0d747454bdd8b9a18847ec4bd583be16fa5e9cf2f1dc61c947984bc98e2e149a5dec4390876177425343c98792182a5ddc543229d2be690c82de916b186445a4af190f22292577c5d10b29269e2ef857708761e0c4d2c1c10b7d22d60c481f91169268e13b83210565230e461835106ae39e2461ce6f06ba3bca382c39b05160a347d98f7f07a9195e13b83768b4b041425c8520884f152484e43ad8c421652178c59108bd015e36391108013001431c8aa500ae195c213811d0012001438281f90b4a0eb446186130c86227c08c82f118c22fac09082209187195c213811d000a18dc31a863911862be22d2c0571136195c21a88a90b49230e178811701ee300a454c09d0fc7) (ReplayFast.packedGroup 6 0x4e960c18582a747119c2ad93a18bb6128a9cfc325273b091c21a50cb879a432a951c6192545074e2e5877127323f640bf843f03a51de60ce8778a73717447ec53998ee24b3a9cbc31708694e56020809f2727006407353918aaa13ea9c7c61903060862406c6cf26e9074e40681d2a4b718842ba925b268a409c7c786b71efd40c68188ff2a71b10843e1538b837a09045f353898ed63f3a933c62b24cd4e1e2ef9034a26b11d422085431a9244d472a5385812207c29c1c7711de94e0621f817f21e52f8e2ef8be2a6ff0f441eb820d244d4df698e8642a487452c7cd9242a297100c8a5527380f649ca371c5d70ca112ee37184baa46f202491b537b840a207a9bcc8a11eda09c29bbc5db20cd4496315870122494dd62ed84a8a3d713ac8f553738a2e1c6a7e9c36d1fa54dc6135826707354c263409308998333046e34dc59ba237142408cc6998333042408dc2a6df1a443814f71813a3dc29b6c1bb03223e829b5c29508694da608f81d4a6cf00740118114a6cb15e41a55363837a08da3edc0f90fb54d8605e8114a6bf350c08f8ccea6bb06fc4744c178d12305a806c1bb201901560cb8054a6b7172c8c14d21882634829acc5d9049a30a28cac5d108bd22d62e281af03f206248ca8361116945761048236a29f00fc8ae84449bc7378c1b5914e9cdb0da4736535786b639ea9aac02b1f6632429a9c53d21f53f3e31587011ead3cee33d8f7f0ebe0cec89b48678462219a02ec03100ba3f3c79d4e858d1248c2741d3531d0a1a1c74153538d1e1a247955351837a09145f3534f8f060e7a9a6c1c1073d49863119260a697151432153499f2641cc02181a6a68f1984359877b0f25487690e823ca16342c433d53458aaa4afa68fc7831a3d4a4e455885d1f5d2b6656c929285c30a0c37f82e123e3036c071802a9d1b14b48f88e8d113d19661ee8aec81d3194c32c80e904e52fbe2bb85790bfe18045f75343a68637641b08ddea6870d7c1b58e48907f124c22c47d3904e1cf43e9465590663e9c41f8654a6830edc1de8e1ca67f029c8e2c6d504c1427e84f841c9ce339c471891c51b2539c673882fb061a384a738cd8905ea36126fbce7106ce0da41ab8df69ce34cfc1ac836b1ce14cfe6f0835b1bcd4cf60918d42a67747ac8f484a2a6733c843278e52a3070ea48c15337820206e411150158b964052946c061237d42e61038236981b15746064107837e090408382369f7f02642ee8627089613942b0928d0946064c7df80d921714cd623484a6a6670dc479e5331896e149a997c01b00420452996c17504214cae13c81a6a15307e48548642a65307e48b8532784ca099c154532585be1eec7ab879b058d2e8e30e861f174503960fc80e4a647092c04c81eaa643092468e531fa2724c768fe8136a43b177c0f981ef00c2010c90e531b8af615d40d353198e8e0d1a83ec0bb058d40ce8189000891316742cf84889deb174c81947798b9e41f23b2c40d0e0a0ccc1e8839b06ea0ddc146828b20621de43b282bf0cf51c162068704831b08540c64e7b9cf639c41ae8ef49cf70d441ab8e7a985f30b4617860aa62f147c291846f0221033e01a8215019d4c5605180d2a2a30b048a851398c1e151c3214e8d8c62183c89c4531895e14c407c850b209a3a32989c175033d4c462ba85790ef54c3e12281bd213e4c2a5f2c54f17c94c36367809d18b54aae2a692aa9f5f0ffc7d74c0d8216303412485f30bee14842dd8236a61706f4122823ca61312042225307871a449a1a2c345068e006c6fdc66b0525378e6fd83691bc540d681a820717c53f8e36f8fe2a60b092c614530383e60a6c21a530183821d463c18c3a8cbf1a2c3a8865ea553088c110859d255143ee43d811921f547ce40e91f31102166c28651198c22190a630c069232d238e3b685d111c50ff62978c6087f30ff41fc4c0d84923032515c5c114553c563c291189807138478a46158b861852374c2071805178637485e08e0b099438250818b8a420297fc61111394bf625986eaa5f71da47f552f98d9e129a97bc36f25b71d1c3bd50438c22172445188091142239c3d792db06d6410a97acf211e3e1c8478e52f38d720d92978c0bb24d14bbe201831901ea0c52828d05109114bb60d48ae2a5d711a42504cdf99be3422974c057055d4b9e29c8642a5cb1a843bd52e383523e7c32152e180ae0aca733c4331ccd4b7e19f839ea5bb1e7c3d080571efe1e043c952db86c21eba255c34109554b6669a812b1b6120162bd85790691179640288090232228c2f252d780ea3df2284d1070a114b562368520a5a73dd438b4c8d896232325bcc54b16f14b4602b8323056517968de85e520ad4b3e2e88ff498df172463752cd803e009421d81110a414b2e0d7822295e32bc426a524381ea490a63dc55b18f54b2613b8374a15b42b48b252c784ee2bda962c4b5018545fe2bb917ea587031413149b98a9615444dc49238382248a960c087249931c61358c70a57f12c429152bd81de059a95dc7010f754ae627e84ff0b2243c2933c4b124ce149a95bc26303e1409e31b9026a56b06a459c507f8a9a01ec83f50fb81ee43ea959c07513454ac607a871321f743ec2cf850ca55f03d45f25165840a4592956c4b10aa6450a955c07b0271403e33d8f7f201d4aa62f2863ea0f3087487d85e510f6))))) (q (q (q (ReplayFast.packedGroup 6 0x23043f782610de60f9406a4da18d1e46c412e4ccd84d2004401280bb1ef52ef672d84cd1ca925d639887231be525b6731896d0e4a1ca4730496d9c5e1c8471642fb92da3a9417d8da092db0bd41798dd292d73a44777830d1b69254e4a98e1705de38424a9c2f505d238824a7c47508e525367288e530e463932072c61301c91f36207810b237103fe05180ff0f99061e2ef82432209032630c80c9030e08624a1c10124ad25061998657058916567ec83730b2924ee0c190a4924318a49fa4913a75a46e229dc1f90441005e00b89810a761ef44c483eb123d14ee29d80171301242e20788f7848e4f9a29dc7c112d10e062eb8ffe802f0e0400b853b12e223dc85489750a5a1c4c4858241220623f44b689070bb64fcc4a4490b9a36252448393e311f9241e2e493e11e7e47ba47bd0a9041625d42578969048e2fdc207823b11fa03bc2e49229220e47ba29dc3810a7625c2477c0991ee514ee4ba852d0c1e24a488486428a57171c2954017870225d4477863b0ce619b42b58715002e0094073853b12e2247c06687131af523b62ed84a68bdf0c641ff8fc487030e042f748919f3e44622f7c5ef11dd0e064ba83811122247c38990fa912324a4476843d0aee2fa44c48bf7123e0fac4b4438191fa241c2f7801f11da23dc01294090b9225d429d863b122618fc45587fb1146202442f889f10f6005c01493f9034217bc00f809f0c6215b449081b3128215c449d890b08ca01ec80a88910702340a4a0c96b08ca01ec82780f923c124ee0d988a31012060c805896c9243005c0148025003e2504480894300f6060c66649078b9225d429d863b11ee176c9f989130c7e228c40488a11eda4fe42e4843912f6247c4a48183254606cc3a792d703a923de4ba89290b9214ec31d89130c7e227c08c81af22c607e448f48ed8bde4ffc4ba88ed0a7642f44a68953114620245de88f7120e24843899078920f17242ed843908764fcc49d81b30d9e129c03a81d502fe2bbc4a78183120d2ef69ff85ef217a2ef44a64953887245cc4a792212232254a85ec63b27fe25d4476853b08ea15b485e51e182721ca428650bda7fe23b44ba8025003e04548f090bc8bdf17bc854d3ff12b517be85492e70bde177c98293c68bdf269c2f781c10bbe10e421e8f93242207c29e3d0a925ce269c31d8439002e00a444d81a724421f0a973c9750c76244c9e3891f25ce227c08c940a91ff09c447f540ba2fa23f2854c91f278e18ec48989750a7225240dc810121514f1e9e38928a7f310e400b80290ba2189c7ec93f915dd2b9e2118ae695df189c57753c7a78e502c4b4840f27cd502e48f843d0aee2fa41f58988a78f091c31d843d0aee2fa43e1517d835e07e48be5079835e03dc29d91f320f143ee30981f90a7603dc8f990fb278d502608a902ea80f193c6fe54058c5210e400b8029280a16526c2cd851b0e0c046c95405a7fa3f62295d1ef220e14aa9fec777033d49de12492769e031c4c6e5453f8b8214fa74cc7711fd538de9a08e369cf73a641bf8f009cdb39ec73683611cf52ef604e86cf1779244e9fe89130c3e18644bb54038bbe4c129fec61127f94ffe9ff89690f7e26241f2891e9fff09247ff540184824f8a9fec6130c1a4ff29ffc3dd123d25f621c897b244226224bbc43912fa48844bb53fd8872005c0148025003e240c9108916a7f710e400b8029075a2f749fcc771033d4fd63ce93f4989717443c18c4aa7b31dc49ec53f78ba616529fac639041645fa9ecc5d327b14fce3c186390392312a9f8c7b50e05476e0fc91db22a54aae30085fb0b7d037e06f808f02d547f68fe92aaa7df1c4c5c452f78c523f6246cc46508822362811c6a125ed21e60908ca089a721e42694a2b8336408a3a9c75314554fb61d393eb830237627c3cf87058a19c41a453e98d5e1e4a54ec2a9153a0aca9f3c32708694f963159026925b06cc49653e3837a4ee29f0c3a91f5d4f7e42c8faea46f06cc91b504d8a92413291bc07b0b960ea491b81d8a74f03bc7a847638ec64e9a9eec7bd160d4f6e1368162a7b3066c2cc53d7867e4d3a981d3031ff94f560cd9398a7a71dc4800501b8aca026480d85bb1019402e2e5900aa79706bc07a93cb04494f4613382650555454641e9150a79f060c03d8615111f223c8fd504d83f203d482645858c2e1612999c74726654f361d58dd89e7302c479c53cb9f362f9240bc61303f2205a4cfc0f5133d4c260199308a7930c9c841504d863a033490241cd803e00a40e68c4a8a6f01ec23280f90a6e04e4826850c8b0b170c2c2533788164cda9e3c21d113e4f162ce863ea7871724579503b80f640ec80a53c1846602e498b8116a77f13ac7c653bd8ba63f62877c47509d643ba016c0b100591f9643587e501014ede0239158a52711d404f496f950e25c44b793bd174a4edc5a583e716464e1c51783a925254ef63de93bb87d62e9a9dcc09703e94a4e4b8896f07ce2c8c9c38a2f25262f427cec2610d123e747e053b787ce4edc5915157837a49e47b881f303de15a4043819122ad4ede1f583dd174e08d45b453b58492346a9d9c19b20014ec669184811e59456e8ad825ca75f01ac08a53ad84b609640de90c887a710041d483d2a75742842df53a988ca14dc28645a1870e0e242d0485b90b610aa649c7250e5e324a9d3c7992199) (ReplayFast.packedGroup 6 0x45422cac4770b29257e8f190ec92a31c4c5d6494b8c46409a28cc06d0b5a182c28c9360922b3b641188db69213456c7314905921224144a883eb12952426484891507ba257a484c3df07ca2422808ca51277529c61f48a7094a329448088a58830b43140c289e6a7772c3458e83e514a5132626484c4a2ff005c31b917ea75f17dc1ec53ad8f3a0f629d2c43b087a147c00b4ec1948604045454ced867233b2638c015004e06846384deb93f628bc518810119323e7c29d4de98f0e0de413e828d034207141d04bd59bd22f546f54de99d822f561af83511bd1079e0f3931b17a94d9600d800f034d4d5e2a0844109a94d0605f82368f8f05ec10847598f8e1d628fbc01123ed4c7e18b8131024a4b6238ac71512d94c761908434a2ef15448bb8f40a62f154498e8f40a607459c0e09302a5cf188c92e52cd856a0c4a95dc5510e754ae63898530a413008490449a18cd626828d1c3d123460f5a958d2b11c120d9c6ec52b186ba0d7c6ea4e499c920da41b08e089c9339241ae8e0ea54718ac95d52a180ea45ba71bc607041a237428043539c1a39041a98e389c3738dc9a083b91c354a5e19d874ca523189c9cd521d8ac21c0427e5077848606f490e9076a4f7003c193827d153949a604d8f7ca48b4914886525783e249160f581bd04b148a62f98c788aff15fc3d751698fe21fdc08c88a5278a0872558c7230e5638ba162c1a3214a0dda161c2c522d20b0c107860a87f30fe4558840508162ad2558d2a115613dd62d78f751ff148465ee8fa5200147f612281bd1f41460e1d4918310124f7a222c687007211128f5ce2b19aa04ac6a451e18eb61d328d8c62b09fd05060a091bea323189c81351638ba216fa8a6c3ab27d505f67d988df02f92ef65de8d48a267378c7f48de6a25f17348ea50dd801e4372885c0e109fd35be6b78642a2130a341d150c583120604511506980224312083c10720d106160c28a7696c70f845b150e98d2a1a4c7ec48178b8e152c40b50d3a3fa184c44e501187ba2c427f8c18513dd3fb635b84729f2f01ac8e84f2b8eda485a538c3db14e129461f583df14a139b62bd93649adb155425890d320d5320e8a883a295930d841af88b894930ed47cb483f8d2a20fa4efc495216d273e1c690888cab1a3413940e981d2195413049c7842a07444ef499b8d421e4a433c0472435219635386c28d5701440d045778b5e168c3c9442d885e427a05ec0410aee15ec05890e8805b00b405e8867096208c4216841d0292094c0e0825918ae15d420d86490bb2007c31b90bd2602238c7bf8ff0817b08c4216841d0292094c0e0886704b2315c2ba841b0d56193c6b686490bb2007c62f863710ca078c44190bd1fda1e4c7f8876d1efd00b6118842d02921aac12982590bb200b485e8792805b08c4216814904b21ef4118814910ce1aac216825304b2193c6b6841d0c92176431b83f7005a317c897874f01de0ca473680b1017202f425e899715022a4c54c854908821bc46418f2b0d3219fa05ec99b07d602f45d9499b958e41344e040bd817a14ec4cd8ac9019a15248a640bd8c3a12f440c881d1eda1fdc7a889c7139e170c2c0402d8462052462f88670d5610b412982590c9e35b420e86490bb200b41948e6d016202f489493bb170900b643382310292317c21682590c92193c35582531ada40440168a49096244a2808c42d029208c412c82530bb21aac8088e6d08394046118814910ce1aac216825304b2193c6b6864918be02c405e9129150d39b67368c5f221649a492682af04ee069a7f8c5bf0c1601b48ff4fed8c6e17fc7f84f158a3e4f0428c401f803e00940884d6f9f3e45926b6c5dd013a2b725cacb950a9215144e24b95938615445ca45198c6e16b428c860a9ad717fc28f44c59ada35bc2628d6a9cdb006c01081109bcf4d5c73648698e2e0d944344de39bc60d7c1ae83611bcd1aae216814905460a9c19488670462094c12c85d91e2a07c42d8806923fe044405880bb017a0b9434890fb0d553c5678a842d029208c4151832918be219c7f680b1017602e405e82e50d2243ec3558601188e4c6a7f6c42d029208c412981dd1e2a096414e8fed221216bc808841ca21308c40a4811100da10b412982590bb2219c31b90bd0b7d440e01888db17da02027f6c11100da006c62f81a7217a3e4278ac42d1fd91aae12c86370d561be42aa86231e2a147c98b846d0046403c20d46ab84b218dc324860b0cfe1e7420d405d8d5601727ebcfd704c143ee36c8f628ca7194c13050e788ea456285ec78308390f261e583c8a1531f0c3c687ba868b0e341a250a582ee0682621cc431abd050e05881430a2e4eba60bc037182d063601a818ca0ff172c83f4c69863a31a26d0c03f1b4124ee2e0893a81bf158406f508d8b8a4e927e0c6891f8114fe307853e9cc71a3c7314bcb85a22f2a83cc14323d5413e09e9132a02b1714951464586ce19125d1c61317453c5621e8f148ec31e7c3b04bc99792005a060c0c12489238e31388e29fff18ac9484c29985249ea7e2c62925713dee29e92b098d303e46344c2b8a5e30aa5f5c60f17d531b607c8c6c9e7f439c8464f15a59a005a748c5c7252d1d863c287609cc700fc2244e21a3220a4c037883c9c2f151c98f4e119422060c52d48c18f3e3c523f7c6d5014e21847ea886b115a)) (q (ReplayFast.packedGroup 6 0x12c45cd854f248636ec0628c5f225150365d6895121f914c66228989130a0c7c2eb9351037a09148fe80ef220a065c03a90db175a1c6c4a8853d0a6249d472e8ba70fe2157c43d93a917354fd613b8657207b40f41ba421fa71a4fd41f5821f1a42502e1f38b32a7eb0fac9fa5409858a0dea9ffcff90f254fd651d918316ad491631182e50a0213fc2af87e8a2471864922837b00ea1d3c891813a9c23062470853eb96d218545b353c1a7824f7e1f593dea4cb158c93253df87ba2dd29e0d38d27be4d641f5938d27be4ed410f526d8396237c7d9926c843f28ec56b83e716660ccc10f93c510323db49e08656a2b707043c18d1f22b54f8614682aaa7bf0fac9c68b57230628ec1f38b33278a4f1e2ec824d24c5204e2e1881298731bfc61c53c587d64f72627c2770646025c6278a9d051e3d3c17382df018a0aec10c924920714e160cb9384933714d44cd53c18e9e40529c9cf6d0c294d06311855520d54ca68e082a898371c74929934097eb306c61082f317e9486626f84ed0c151c66335871884c705fc10a8263221943f607c853d062a04e439c828700ea48627a4c403265121862e086190c82229446688a11eda204445c858324a21d3c34580390f261f1435f87e710c2034c7a490fca573180c11b52af8bee08da7b4c43f1ed146ce0c491b2a30f0ffc91b47198ce21c628c1c5c50306460a573c1af15ce41128a6c5450e6d28361f68a0ca1b74554087802aa0c31c4c07c93a8976718943284ba18c9e3c22592c64f1bd92b4611a902f01de042c8d08bd1113e21ec8d483e716492a4618e92b894031c4c29e80f90e6e142c09b86ed20c122468c390db22f9076654987bf03b11b362ee80990d9907669c981d915222fdc8a68ba11122275c0668547227222ac3fd8ad1234a2802568cad1229a2e849c98a911122275c89c889f023207645fb93c095a32a440ec8aab8382103468f4a0195a20fb45554891a29a2e840ec8a912726280412592af17ee2ecc9e0854511214e4e3e08bb0a64709dc7d591e7a3ce0b7a981c1bf03e541de4d39076a4c709dc6144a2394462dba7cdc00f27252ebe7158e5b169f1cbc72c4b2b8a92033407a8f9b2349282e2978e5c83b31f040ec8a9293db033470b492d98f215aa0ecc7bf03b2282c0ec926313da2ebc5a7892d165527b64f681d9946a2ecc991914d17422ec49319303081e2c049cf89d716a206cc2a380cd17a222ac3fd88a110ee172430e86f1063a135c0ec813b0bd207444625263a29a4c8c98192631a36091c4eb902f01de2e84066831d1c2d498e99193031a42498c5d75303946a4c0c5d88bd1113e04649e0cad320b62d429ddc6050c0e0f52981cbb3140245345d08bb117a24c8c20688a5119a172468f81ab15a64c0c822532395262a465488b6ea60742ac2a286f1256546de1238325236d4b8e5e886f10a8a2294466889f0232411485792b385ee0c3c39b514d8f824532957c40d2605498e1f68b28a29b12f48a68bb0a36f104421a47db88ca0c743ed514d873a2a4a83fc55125c5411e04c92629c0f042c00b4de98bbe1e4c0f8829f074535be3098f84990b17d430284fa98e3184c2a88d6e972f0a0446f4ae1825638921cec39d15c22e2e1ee8b8c95c30e74548c7bf14470f945d9439d95260e745b7499b8202424235dc0e319090e761ce86bb17411a5e34b899a8d771aec5c68b0127123e2235dcb2d07ce2e321cecba10d760e740e0840d1a3e2a421cecbf70f7e2d445698bb313da3114511897912f63a4488c8b970a52154429c89d717524c8c2588c7b1c0e0e7235dc6bb152524963ce83330ed63ffc6f483768d772dbc5708a350d7624945c58c709f130fac5d94b8b9a422c245c54c718d7628d45708925171a2f4444f8119043e0fac5684b8b97160fb458c49258c762e844928d1b205e08d412d81490216052c0d18b8d165a4abc5d449258c563e2419987630ed631c47ab904706ee0fdc6f49045124a3d4a7c4c63b04ae068c5c6914d16592cde1f38aaa96130f9c5964ae196de1efc35d8ae11a422802570c6bb146a2e84548840d066640b45e8889f02322b4c857917d01de03d45d48f8913ad2a463df8a01976627b61f68b2c8d772e8450089ed146a1aec5488b4f14ca0fac5a04a9196122a4453b85c915c24962584cb0907d62e32584cb8b17a22b86455885d27c11aee5b78b510d762a4a50cc5270b76432235dca351432103c47b89d70d760c8458046bb97a2154457086bf16020c7413b89a318e60aac03a86b90d7645dc07780f9221e2ea2570c31d114a233445587fb0e721cec580870d0e261bb45d48fab255a03145cb807b027507665e888a3101217240ec907f00ea2e5c36789a3160128ce27582e6943328d45e8889f0232416c56947cd848e1f324f6ca9313da280450c8b4f07da2c22511d1b7113d28665e888a310124f0c59649ed940227b4505ca3307da282a500cba10f7e288c5498a0114322cdc3b58fcf15c128665e888ab10ba4f845c64a0194324e245004a2395261efc51192b316824b7e1f38b08a5672f44455885d114620249e193e11631288e4f68a2307ce282a957c31b0a7206046f651e38d7e4aca804c7830bbe0704199876b06f20ddc8048792a2b74b7c9a451518a9e03d49578f9b9f3642ba876c2e705ba4a0c78850c581820f22731c3970732) (q (ReplayFast.packedGroup 6 0x56ca08431187ce2c2c7a38aae84c701fca0b802f00fe087ca0681bd0bbe50047a288ab0ff60c6c0e783e715be26bc2a892b70f4a22e421b874f1f9e2c8a03fc02f043e1dac1e9807f04c63d141ee831b0842106c44f81190bbe2afc4ac8955278207e4201822122a61e0c0e0914b01f603f40da8de902fe2182131c07f07a600bc10f831b0842402420e876b0c32098c1888fcf0652272412c8551250e39342b7900502fe506a194c42120121074944935d1e8a2284408889f023218641948ab3129207e462743298842402420e928926ba1e747a389290646025c627827725c207dc15d8c4686233d24571426388060ffc559407f87a63d1445583dd06360c4401781bd114a23343fd88a11eda087c3b585df039e50044ad8957136e1544575826300fe1e0c3b187930d7e249439c8b6927d61c343898f510d921b145b580ef0cf612dc63c407f87ba255c4ad876b00fe0d3c3d293e9254610dc5b44311805e087c3ce820b17fe25cc18d81bd07a63d1445587fb0ed6177c30c857d06523f3c4e4855104c60f4c30c821f005e08d43ce820b17fe25cc2be85df1e8a22ac3fd83290ed63f3c4e485510b824ae49ae88a5119a22847b6889f106a0d3c0e787a50b0610fc21b8971062110de45c85c10c323d144508f6d0b061a2c21b8551063622ac3fd88111ea247ec814912d088603c407981fb01021f7c3f087c5112a19743aa431184162ffc4b9892f063631142ef8421258e448c1bb831107861cfc077823124ea01d4882473f837a177c5f381e31efa1c442b7870d0e262ff45cf431184162ffc39f891307ae078c07782b505760c4402b8287055d27267a288a11eda17043b589d1200a05fc2c1912d087e3d2c4e4492f88420fdc1ff891313664e9c5a5432986361e741058bff0ed61084194892f1356154437a80eb15ee471c8fd856f1e7e4b5a4b9c9732715310e3c1934c92e7381c9c343d3843e00bc30c83d312e52b9e3c181c11bd125ce9778ad512fe40245aa8f47103220449ae840303f226043b585df160a313c37a9005283227621e9c21f07a600ba492c76b25461e6c02b470f98020b9401586f71e9e021c14792e88deb4d743b5862b1eae1bec7a986f51ff21b1c3c943d3a5de25fc4c0938713b21dac2ef857d188a2c147e792b9174a15241e990390e1d0f4e4ec876b1f9e2e942a483d3046a0c6c4c0897f08421fcc4648f51027603bc07c80750cae09dc4898bab07861c443868bfd18f215bc2f98f7d24363d5a388c7370e721bb435f82e50f260abc073878100320a4a387c76b1f9e2e944ec8f6d21e6185421f8f4b17310f4e0668b051f9e2e92017c3d30cbe0f4c017940d15ce0f9c55743d3805e087c1e9876b0842095c2be89fb248e28e447d88fd03f2100c3ce831b0b823d14903889f06662494387811906f228bc6f5870d229614ec0bf912d131a03bc7ad8a2c87a700bca09821f005e0f4a387c78306660de41bb804f034208340e28c4707420a549798e3087a71dac1e98ae722520ccc32b8aa487a72b541e98b55247e2c12017cd3f282e34fc017865f87ce2842017ce110afa068c30c84212306440c7a2893b11421d3c7b6908d086e10fca11902f1a36096c0a58145021604fc0a4871b0636310c6f68cc91be600bc263854b0a721c443878b2712e6197aa11c3e71615440e2108b55063640bc68d825b0216052438d8bab0e2637ca69fc21f1a7e440c92394230842096c92385c503061dac30c924307ba26dc5b98f8511561fec575942503ee182446292a316d150960e4823701de2f944168b66a847060c30c83dd16e63d144508f6d211a10fc575876b2846038489254239e8a22847b6926927d5440e8c192469a7f087c11a8d3f220550760468a9ca20708d43b5861916aa285418d8f45114222ac7b687fb211a10fc88189b30aa22b8c7e78b4b23f64f3c03a941ca20718647a288a11eda423421f8183046a1dac5718fcf169644b49348b489a7f087ca11842104b61dac1a7857d23060c6c51c898d1e8a154445088ab1eda1fec5028fcf04ee195c8028a2f067205fc94080cd23f618547a88d3f00b2440aa11c21f0ed615f48c18a0504ee0c8c32b900524024294a10c0431539507e35b8f82a83b3df45a4541982fe506295bc17f042a4ada9f4c76b0c021e6c3cc8ffb050621cc7fc93e8a50f2acc5aa8ae303f217047a285511f9e22ac5a587fb118a4a1c8fd541ba83221b421f8f4b8d9e3d2c3e5541995aa2e940dc91da9e932a947a48b04a82f0f74a0ac3e71625504e977924707ba2b9c55f5129a252481aa08c14f02ba3582a07c3dd07ce2c3aa06c3e716614f0655f8f4716714ae60cb92b883e706fc04181f2a6bb1e743bf833b23c14bbe1ee8b72a5730a041bd524787ba2872921c3dd1671481e51c89fb1e922852894d12916aa2b9c559512987a60ea456a92071565087e10f93dea19f4ae49ae4f15a2ba00aa170cc3909fa13fc22690ce843f0fac10f938d27820b826b6c6231ad9317e220924685c3502c4c4898513b60c7c2eb8c450a622b5c0fc8c5f0f0607041998d1f07420fdc14380f5209a452c5d3881d0c4620dc9778311160e1c344a882b5268a49842aa84b1005a3c54035828d05c23dfa62fcad703f20c7c2be842116ae3d1c200881d0fee20dc4668b0704ee107407a904d174e188ca06930d0aaa) (ReplayFast.packedGroup 6 0x1dc413143dd805e074c9fd80e702be18842eb842120020fac89791d72536006c0b9934f083623048008bdd00a21e0c2eb863507ba1e4a1f5c7bd278a48fc9ef43dd8d8e0f7487043e7934e4c040e08783118224cc7d9847f05160f141d04221835607520afc1d3005e08840af43dd9f6624ca110c3eb0f7a18849c1940a82bf074c0af87bd04c5057e01781d301ce0f9c3de842102be1c2c12982210ee240040ce817f17ba3d1c1f5881b10124f7420083dd0646438404d925488033d1c40d880907d61dc47f583dd94764d6c5cd415f8ee240040bf87bd02be088420081b907d60f744ed91db174d0f76200855f13b628ec5cd831f246d057e327877117ba40040ce93fb0c42175c2b2856307ba11742ca815f0cc6199433392d127890f9e0e987bd01ce0fac56b43dd97ba15742b28563242245647c686610cc61c52017c1d30f7a00bc7c441d3a71a039c01781d30dea1f8447d888907ce0f7458989278ed217443c187932602400c9108051087218a43b090e10d8e3d4c7ab48898842095c49383e70f06400c3b486290ba2475c94d92210872014483488df12560f74503888913f924ae82283f7073d249e1f390032536488421c805120d2237c98987690c5217448eb857507ba2a9c3b08f57275a2a6c94182cd1f9e3d3c7d28bd7249d23ee3f081d311f6503c801922100a21da4314888891f70f9c56d48899f9e3d5c430c82d22b11f860e98b088deb039c9c6802f03a61bd41ee94150f3a400c910805108721da431485d107ce24d43dd8adf25061bdc38091591ff21f2a37ac1d30fc2184c1ce8b370a8a190c44f81191e8e4b7a0e9c86103a6400c0ce85d10ed63d8431490e9242a501491090e10d8e25e437a83dd15d51bd63b5833320921bd20e9c1d310c222241ee900916dd2226309839d0ed61514321889f023223ec51a8b01111248fc5b748fb8ed62a7c91f83dd157121860e98927202621842e894050806411430988fb142a3d1c08c83dd113e287432186f50a8a28ba430d00302fe404c559886113f5249e0e98ad30c260e742a28643113e04647a38b5083a71e944bb81d3124e400c0ce85d10ed63d8431490e924421b1c8708979149624ac37a49798cae4a8c135887292e321cc7ff492783a61dac1ee8b6d247e2bf20e9c7a512ee2ec449381f920262d5451c81b903a5249e801819d244218a42e8876b124e0f7455d8aa126ba3d5c7e78f4f22b21e044ad496f8bbe1dc40cd93d527b207ac61e896e90af005c31b8c4a8cbf2cc41f68bb48a630fb459841d387524072073c0e70f7a00bc32f80e703a64f7a10fd32f1ea9074e0e9897107d614c4a0541d39f12098c690897127f6082c10f82210ee22f7421f900102fe0ea40d983eb03a62e9c066854921a2215c7d741d3863e26143b886210bae3fac5cd807b0a9e40ec0e980ef08ca496c5d649738bae157c2258feb0eba1e34975893292e30fac4ed48958ba21dc481844978b7a1f2a073c02f01ce25c44b984972026505a24bd2ef244210e444a8497282d2256801817f112925ce1ee8b6e92e3039c9ef496fa4261e4a073c65f0c7200bc10580e70aea4e343ce86290ed2400c910865b0c1605fc21f83e70f762cc44d784e10c262c8c2a891411f09255e16089338aea238c31389139efe42c2388c0f9206d1c3e296895723510c6681387a11efe3fe495340e78842275c7c4873f12f62ec44bc84bd0c3a03342a383e7165a2c04690876b26ba0c645a88f8512fe385c45285df037a311495c80ef01f223344898be7175209dc802865703c60f0c388870f0e1a039c05b8c7892431dc47ed90e91ec1125e91087690c5217442ba86390f0607247b086af18761a5424b88731ffe3f6a3efc7830ba215d44168c828cb724843b8820b0aea18e43ce865b0c521f7a3f0c3e71651197e3f0865f0f7a25c49ef87bd1266098a4a8c575250619fa499d3b5049225bc310925f181a1ef42eb877112663f6c941897312a2087a4b9c71b16ae2d3437887131cc9254638d83a907d625447234971805e197c3de8f888cbf1f84017938d0f4a25f44b989c92802197c801922100a205fc3b485d1112a1e0c87087928cbf400c0bf87690c52174432d91d712e2197ca11465b8f3a082c5ff865a9393500421089c917162dba4e4ca350e7e25fc5688b5092ff28d4483873e92e71e944be8bb125de25fc32d940c92e31e0c831465b8c7218a410585752006488402887690ba24d747ab91590cb64a0c7fc867b12b71b143c94937926e00aa44ac895248d255e8838642926f064c6204933837a0904515492f8a42005a492c6f122991f861c087e091af2ce41f08b0a912b2184921465f8cbe21861d488d68fc300bc9c687e107ba505c94f8aea8fc318ac25e863904161e7439f85750ed21f7e91088b71ead1d5637c920e8e7f0e745d845ab8b5608da345d2af0ca1150e2a193ce8cbb40f41bb429185760ae433d802b0f0e0a4221bc19705020dd21e9ca0d146d0ca60de863922aa436c867802a862317c42ff850084c70faca05422187d62d5a10fc3eb1475056e832893a805f087c3de802e81f70c346cd407f834e013c173402f843e00bc03f8263281a0f9c18d8f45113e046418881c10f06177c4998937155e07e420189430442454c8a58b2701f603f40da89af15be2184938817f042a2c8c0f781f10a8a)))) (q (q (ReplayFast.packedGroup 6 0x3ac384831d13191c260758317048e10d420790e4897305fc0c1837b04431dc40ec40eb81d62c1c11084b9147617245e890df114620244ed8b57036609dc1bd817f201607545cd8075146112e65838221069e091c9cf8325081e28ec86f8e3304ee38147fd8f770d1a1f4a244c09b0fc5088620891b70f0628ec5e890df115622943fd88cd13b61544416832104ee11fc5cd837b1572431c869807b035b0c3c67a40eb91ee00bc24484b90b922f4486f88a111462024502840f16ce154411081b301d60754805807512162bd43e586cf1efa401c3c0843f035a10cc63990f31fd64b1a075c55117a2229446690df02fe2b6c1bd8277258e1c2407580cd1c2e1bc49598d7284432b8c63c8551081e2f4445587fb114620242e4917723f603bc1108b4a96cf26ac4d981b304ee2d9a63cc07512152d9e1bd91dd1217103c13b8321121528c636789a28443432456d822092172a74136890a940b2f44451880921be15bc47e81b307ca2bac13b837b06ee3fec0bf874920161f2c5b348fd87ca2ce22b7c3e5136d12e647b848921ca103c105928911fa263450285511ade22ac45287fb119a09dc1908ab90e1a1c4c51888012192472450c81c7097212c454e8f3f012a15ba400c0ef100209b255cc7390e6e1afc37682b325860b9a4dace9315723a3a485c1c7219112262088d210f06242c5e890df1146217c404918907ca09dc23f882d06f605fc86389a30d7e26d44db8b6700f612224dac5510a9626d2485cd2121c923de87190fd21be242c123863911ee10bc6108e3307ca1eac7178aeb04ee2b141bb8ffb06f61d2c64e82c501c2189c63c50fd921643961f28a1ca1c7104447b50df8e9e1dc449d81d89e2b06f49b68f1494cf2d0c0178a66958f29140178ac6a1b7070468f50cf805e29ca562c08d24f5290e562802f148540962fb902497272e4c0178a98a19b06f45154b7b8b822dea861c2691132233a85fc771111b17447b0475f8ebe4332242c5d1090a4a423ebc5710c2e1f5a269c88d0bd2134a85cc0cd0de24d5a527ca4f13c20e944f1418582fe400c0c24a4f87520eac5274ad983c62b6285ac78303820e82102c20514d514de18e87130a6d42c687190c280cf019c7c74f918f16312a031c06300ce3e42846c51121be3cfa83bd1d1055541962b184fca0a717140c181d4958718849c14a41958600bc520503d8aaa12c48bc503b83f214ec10e83f722f540de4168b7ca0631c6c66c4ab583f22ad280ec5d92209389e7138d470256334a570ccd115c235124ebc44f2741263e4c7827113ad40366678e29090238b264fc129025e327a698c12d1a613386183830d19c140266ac8d3b025a372a6acc127023e35ea697d0091ab2049c6975009823e04b46d24fe3835e17248554fa385a23f8a4aec6d91f4524464ae8910827b04f4946474d90e61d347a7495d805e2572497c1c3217110f621d843d125d280e2dd86bc8a23006450140c18a2203027ffd36522753f460a791aa9f8711d42b748e980c623a27d7c5d10bb61fa2459c5f511653e962fa90e49f1717dc8984f89837a08fa7c2c4e31f851b863708716972b153c5ca4f6f896248ca0a0c06b02813d6e7e891be9ea715d48b14f5193e201ec5404f4b83d207842df4f498dca3e2c63d82c69e8f18e49d54f3fa14208fa786c2ab0d7231ca703c8df0741012e02580530a0137ae31b8511079241f22b4c4750ad137a623a845c9a7f04740884cc99922466c9184c91806e3ef24e1c551138531e607682dc938715142a589c2989f145c7c54c4b8f0231ca620c0f914e9297652e8a6b080a297a61eca7d07f629ca52ec3fb07fe2972614c54113992ff63898baa9333266407a8101137926664cc80f915812fb63898a8c97632a1c2208a8081db1b7c2f080ed058d23562f088d497531b9c3d14b9f805e187430f8b82957701ec2e5885f10122aea5c5c1b303aa402c03a8f7d16f92dbe0cf93131edd2db60cf88df27ad2d46208939c966f091c68d4b2d8aae12c49429026965305dc8fa4b09a3ae47540e2934e960330a40dd932a95fb3ecc0158f7f19210fae2ba83ea95f3103421a4af784523d624e4cf7f13912b6e0bf8183259e0762244c48920152b4e007827928392b463818af8957742fc80549578aea255a3c2c7850682418a55cc5530e3526a601789a8954310449b8863920ed1e1e3c39108941b09dc5064a9f86664fd254dc27b05cd29de9a9853d20a529c6018808117da24ca528c01702162f22525c191066a422a51ad15905cd28be723864f1e192836162900493a31c4c87e40e790e6039a4e4d16107ad25fe25881d321b125f69d28bfc92f71dbc90b497994e229424bbc0e1243924ce0188fcc888b1334222479f8f3e4a5a495c77f23c1186630c908c9247076453b48fb809a4efa444d11d22ad21e62be91348fc319ac9a347dfa64e4b8238ac5b720191bd631b92668b0f08f42c38114824b42d49af812510f1100607b920487d702cc8e143e7841e12d480743dd879a182a131c94b08de3eca0e9c6370f0e4a9a0afc5150b7d039e7a7902a805f00bc0af83dd01ce1da490a826281cf057c3c1802f03a60f740e08f91242a18842ba85d70c6a039c210900117ba1e4c0cc819321d21234357845d24560f9c491834b0e96106c4d0847f0fbe4d1493091ff12950f7601783dd0ed2) (ReplayFast.packedGroup 6 0x1d406f8243037a08f407789129363177c51581d911721d3c3c9877f1ff526160c380de92eb06f40fa495392a63f8249cc0df17ee090c0de8d6f0aa20c74455893922e924fe0c3807517ee090c0de8551063a04e4217893981de384c73882ff18363862489cd6f0aa222ac3fd939702710c4e390872f0625235e3908ee683871efc0e180df17ee15be2b789da8387070c06f450d8f0241ba0e1c24327c503ae55080df8a1a235c48981810b92037c01781c317a20f8445088a310122bcc4d88b350aa22bb407583ed168a1e743b49221254610fc8798b3c81d700bc0e188d712262f4431d80df0a1a1724451880915e603ac12d81a3168224ec3a793428a1b18ec06f81c304b6346c2864913805e070c51348d781d6070c0178b1e843f3d541a541c38f7e087c5e888a31012172407588d70416103c0e18913166626144c48af316ae2c1c0e4902f0f0e0c8407787851392198c13d8989063a1f7c03a9176926b1744207928927e61f32489c1c301be276a0e1c3ed01d624fc46b821f15be27f4591855101d624d449c840f0416087c5e888ab0ff6037c31c897503b215d42e887cd0642070c31388e30eba1e344af8913140e03bc7aa8f3f14370ae48d14a07863a2f9409c8b2100ea112c99a49fd863a15445e888a5119a22ac3fd88a110ee184c06686f118d224944f6927309ae2c9c38680ef1ad22c824bacbd111561fec451880911423db42e48183127618643a7843f12ea2c2c0d981d5201601d47be8b2092eb40bc3c180ef17ca1f2c59049718a9a2aea3e6c5d10aea103c105863903921e0c1d1878505821f3249fc0df01d624f61f689ae91af235c1f083ed16e9235e075893c8a1715d48c8421f8f7e142a0e1c5d10c4e070c01391d4838717442ba820b0c4e238c9fc91d503860c6410f450b8a160fb451d47cd9e562722285c0eb142108d629c854b1451037e11a85c901be03ac5e888a31012142c0178b1f15e62d1a285c0eb01be08d47f381c917a2227c43d802f0f9a40bc2098d1b01de052c0a4810b0e364fbc46b8539234e142c6458b85095a2fa246bc02f27de1c6c58b818111ae37f40d185d10ed218a48eb934e91af00bc2a28b7916fe4bec0d18975254a380a3e6c0df0a1b03ac0178b1f07c22d9211ac02f144e037e3df824701d608d42e48bd1113e228c40488d70416103c59b87cd04761c6c49f8af301de005c43d8935164e417438985390e1e143472e8b2308ca053406f8b20927f2c2c1f68b5691af08d487180eb11ae2f4445188090b922bcc49ecb1307ca2cca46bc0eb11ad08d611a893d081e4e7a49ec0eb127a0f841f68a1a927b281c1f28a0e90af28ec1f68a10901b39ec77b4235848e03ac87182350416103c8d7823b0206203211ac0eb046920367c391a28cb71b3c04d880d1ef24f2211ac9ff07c227f20fec02f144903ce0178b8307ca2d6a075c85712e22d9c5ca80eb15b208d43d283b5069e00bc32d876b1f9e03cc5c6802f16b22702079cbd111423db4408802f127a24fc4d88b41167a0c740c18619205227b422183f103fa07ec07987d095b3215c5ca8971046a2d9c075865b0ed63f3c56c876b0cb608d45e888a11eda00bc5a08b3d03061864896843f24d22cea5c5c599087e4a625accbd1114620244508f6d0b9200bc49d81830c321d3c21f8b8a95b306cc5e888a3101217240178b8d1276060c3a781d500ea09dc1918a9d24020dea3e4c31d13da2b6407980f10f92020242bcb9501d625c442b8b6716b238160178b6498f309dc3b586571ff61d243e54a3588ee28d25acc76b005e2d6480192210ba2067421c896504ee195c63c8ffb0e924a8c33287cb08b92d663b581ff17a2228c40488a11eda20442e4802f1c0a2d1c0c1938f0c3206cc0ea80c5087e01d48928f7d170a44b45be485792e21dac5ca80eb005e072442b8e17142e2d7c5e8818311423db430c843f200a20b4506804916b244948968b5a9c2f2e545b380eb17a222847b6881103fe1dac0178b8d03064e3c30c80c5087e44945c2912d206d2d9e0758b669c0b00bc5c64cf58cc61f7a3f1c0e10fc5289650b83e5144931e63b587990f363fec02b827f27fd2fc60178aec972b00bc0758aec92e318ec07587c290af1dac4168783187618a49108857217e248422a86c712e12d9e0178a268ecb2a7c3b281d896a309f41bd4ad98a8e47ea075c63b01d5293e2e98ad8887b10f48e64a41805e293a518c11d172901ce0e580729403091480e492b83b2290221dc799125500265f88008852309a414843198c6e0c6207fc31d140103de07b80fe87cf008c1f342638876098a4b9c63512e528162fb8e3683cf010c0f349ab8b6a3dd243cc4bd10f11f863c087e08e1f183c38749218ba224823edc54f0fb514662d9851891fb1e7c02b879291ef0a041bd804905b91f8e61c82e68fa70c7495d47098aa21c22075c7bf01d51c2618e8ab881d71c2458380eb0fa60c744ed47d3862e184c1238b51273e103c51d85c917a22284451881110122d5c5ba81b303fe09dc25c821903aa031403a93da8e1303ac38485c917a2228c40487d30fc60c742b782771a4212e44d9890b036642623f1c31d13551f4e3848bd11146202486f85c901d60c5c1238b51086a103c47e81b323122b1413b84b906ee0dec7fd81d5214a19ac2bc877f00ea174471082a88e13)) (q (ReplayFast.packedGroup 6 0x6dc58947a783b2170430980f70c82227c08c91650f4d06de0db8b750f8a08f20dbc23d098206dc30981d90b8203dc3e28641113e046495a47c583b2170430990ad01ed0ec61bd88e105bd06de0ec80f707ca2bac1908aeb03821e0c1be85c10c261904450881103f2032445587fb113e04640e7802f01ea42ac81d895512b206dc0da8551063a45bc8d28075018a031c88687c506da210c8cc83b11b551f260498ad68f4f024c1f28abe898307642e080f70f4e3d143e487d31422184c0ec85c10c76024c07b811d04aa3d144508f6d0982227c3e481f9023215c23e9c1d90b8203dc3d38f450f92227c08c916514391f2645188091142204444f811903f2060c0d790af26d24e3a3d3c23d01262abc30981d90b8218ec04980f7023a095432088a11eda13043d38ad703b2024c2e080f713f6060c30986411276229446688a310121eac55981b30fa6478c0ea47a781262a9211ec093047a2afa0b8c62b251d03de3df817101ee0fb44ed40f782e203dc4d74711964e15142a58b231ebe2c82382c11903f21c420bec0dd01ae05f462441718e0a03dc0ec8171031246cc45c8ac906d20d6c8ce87a70f7e28ea3d3c24b1c6a38244538dd882e305c40ec87051e8a227c08c81f901ee1c467a18b0a82e31efc0ec87051e8a229446688a31012227c08c80f70b82500c7088a1116663d9c45c9045035e42bc3d580c503aa03bc56f8075064a05c2382c7bf01ee1bd60498677955e0fb456b45719e8628522b7c19702b607aa260c333081a3ff49b5865c82b70114021837a81ef184c0ec85c101ee056c2b78f450982227c08c81f91e8626ca2b7c0931339056e0ad80f703b215bc30985c11e8a130444f811903f23d0c3df8b568adf056c07b856f0496177c93181d91e8a227c08c81f91e86184c0ec85c11e8a1304571456f83b2056c7a280f70b82184c26081d91e8a227c08c81f91e863d1445288cd114620244508811113e04640fc85c1142a060c82281af127642bc9c781d50f5603bc062807525662b8c294832502cd13064508f6d113e04641998783207619740778bc90e09056e0ad85df01262a941259262888709ac132865c82b707642e0861301ee056c32088a11eda024c4fd90df158a2a949fa8277214a0dea0adc1d90b82024c3098333081a4dc41e88d1f21b619044508f6d0cba110c20687831ffa459c14c815a888723d44f982b9172d0eee1fb9045143905c60b38529256503de0ec80f702e226dc0498abf03f23d1444f811928063d0c59c41718f7e03dc0b885df03b20ca47a2889f0232101c98283e516ad0ca6049823d87ca2b5a07bc7bf03b208f45ba81d9012603dc11e8f45114620244508f6d1022227c08c856f0b8215c4309862f15d60c9455f8a1d03f206bc8578183127618649c781d501de1e9c06280750ffa059c260855716d108f604983e51e8a227c08c8ad722be28ea07bc1d9047a0ca407b8b75012617042b88abf143a07e449d87a71d1908f60ec85c10ae2024c0ff823d01ee3d14746889f0f2e046456b8a3b0776415a0b8c3e513b503de0ec80f701263d1444f8119157e45f450e40f7812607fc7a2889f114204644088f6d07ca2b5c51d8983130e411485781af030618649c783b7007205c407b432996d608f61f28bac83f7174c198938523f1037e0cb8b508127024c11e896101d600bc1948769127e24e45c24093847a258406f81cf01d6184c017896312ce2e3419485c10aa21e7431f88ab0ff6024c58f8189181221b4576874f25462e1422088c5088607ec3e4409392c2154430985c10c7e229446688ab0ff622844c2896101d600bc18e896506521dac06f823d188a1e742a889690416177c0de87111712119c0498677170a1bd48fd86bf00ea3dcc9c084a68e2303ac017871115da4a8c5c2498581d600bc4b283290ed6037c11e8c4512c2154430985c10c7e229446688a11eda227c43d879d0416177c5be90611712261433b86f4930b00bc5be876b0d7e1e4c2d793e5170a2fc481c86148deb0c743ce8551023a18ec3e987390dda1c347ab86f5245108f611e80eb1c09258606f80eb005e50044e0493f81be44e42a380cd11421da449f4673831244b2336c66d0ce61c5c9d2493f8ba6165c97b817f087e4342049c4670c56154c7af9027021e04342bd802b0126275a49ccfcf15d9041e0de8241020d244e1f68b1e8cef25a42ef81bd021e04349c2802a8cb3031410a84fd087e21b21cec19b0ee24f649ea9086847b08f4075802f0ced08f611e832912260e741da80eb18f21962498c26b2091244e1ce83290ed620b233cd1e705cd0e7606f80eb0c2600bc4dc8643114220447b6832920261dac5bd89c1073a05fc8028aec873b07fc309802f043219640629029170a0e7487b9124865303ac7f3423d847a0ed407580df005e0ca4132867926020f84498876b1ff50ca606f80eb005e0ca433bc3e1163d0ca64b49386847b037c07583b5005e24141f283e10bbe2c744b0903481d708f421780df130a02440438075037a070c07586390bbe218c194931b23a224e2194c0df130a0244043823d037a090c7b881c301d6184c51581d91e8a22ac3fd8329052e24fa194c243037a28ac0ec8f4511423db4431817f11721d3c2e0936d0bbe2fdc31c865d1ff626c4135878b0cd615e433b85bf065211ca11ec1c3130a) (q (ReplayFast.packedGroup 6 0xd961b28b7107c22cba1b2c3ed07ca2c3a193c6070bee13ec16d84f8861f47c48cc42f78a42148c2368364858713a4519427f841e09fa15fca870de22a6213fc021143508d64fd8ab3235a2aba012c02500320044010808482fb14e42a88992803f007c5e440c78312024c31d832102fa095457c80c682fb031c19080c9031200242068af925120eec2e8817d20d208d43c6858f12be2db20bec78308fe4a240be827f0eba1db414186ed10ae07e430983ed103e46f47f188a501de0bdc1878101119a1c4439b4283a5120b8c17382b9057609e433d88df0f0d09fe3c185d10b323fd4416921708ee01e2063c3ed0012031c2e48a10846b1e0c2e8840d03521e4c2fa862723a62dbc15d804f00924dbc1734009819200240cd8771073a125c92541b783361dc44b7938306f60de421884330506474a004c009036e08d413f8fe303f2207c205899e846b00240db823504ff184c4c6907f142908d631d8093001209540fc931d07ee207a0d8ccdb0f56335a042d28926a901e616e82e705761c0a004c1b700120fdc0fc8613103e15c408c889f0c7a446451685290cb5002619381b7158a03243b889310312174408e81f90aea184c9f383bb00120f4481093bb0cae0de41bb817f032a09fc96e83d50bfa083c16191c10dca02143c982b10b7206c429384390b2a08d425e834f0c2600bc2e481af237a31bc7b390ab113e228c08c880915ea075403c93150fd6211c82d83ae810b1dc42e88fd9126207e42ba86130f161b3c8708b2d010a08d611a86431f3e15c2042c7710c2617240d791bd1ece42ac45180c501de217c57a81670a5212142328afa80131dc449885d106760ce4203800909820aa4155808523821b2c02b8fb325ba0afc1eb44c18ee217441b6827f259e166422e90e12105002600487710ba2130429d8c4b0f2514ee3c586b3052601bc0388f5289831dc42e8836d04fe0a6414b92cf0b321e4c91785b908734dd429486130c86227c08c905b15c5101e13b8f9104ee1dc449885d111fa485c3e5866905761f8c8e98fda87772f240a5866c85070aec1e6833b0ee224c42e8836d05020a0c16792cf0b3228d421c89c91ff2256a1cdc4f903b613ea0dbc189019206d6206833307361dc431990be831306d45ba81b5098206d40c480c9036e25bc9ec824b087e2da44db85450de235bc0668af0836f06d40498abf036a06240db4329993a3fea11ec87702fe2e2a0dbcb6925c628720dac1890c260f941948ba7036a2d5c2038119113e4d2a0dac32907ca032494e8a3b242a06da0c4c18916ea0fb40c4823d162506260c48c71036906260498329157a062411ec0c927aa0eec0da80c90c261dc49cc8feb252205fc21f8b9b113a153411e8a3a877703249ea8093036a03243b88feb273205fc948843f07ca15fc31d811d04aa0eec21a80c91fd605fc21f832113fe14ec572457f93ee2adc29dcf410aa208f655d88a2836b032431381b5270608f45ba84c187da2c4a11ec0c9036a189c9c183e5036f0f8459941b5a316032411e81b516ea26dc50e80e1064a17240d78bd107da42ac4518b1301de20243b8929115b6075403a816709d249f20dac3e5253a28ea0d4c5d1161106261f68aa681ef03d429d40c98f7e016a063c6130c821c1444f407fa5161902006c1d92366003202dc1d9001a06242e0805b1ece031407b8ac90c2646cc58388b90e9e0d3c08e80930c7601fc063811d03b217042ef80c9081a4dc4460878315ce07048ad8c430f260e8c8fb936508661f84088921705322f244e483cd05b9031e12a81a31bb101fe0ec800d23660f845ba405b83b200348d987c8801b003459981a903b21704309800d0c82031c44f8705098207040db840d001a03dc0ec85df22b61e0c62183a308660d0419f87e10c6e269c2ef937103821704309864103f222ac3fd855100b645bc8d28adf164601d40628c3900fe07c20d4c1d90b82184c07b800d0c82031c44f887b02323dec59340c7801a024c557400d83b2170407b800d018e024c3098ad70193190444f811903522d5a063c4c1155606da006c659098200340db405b8aa217043098641114221dc02d400d8c2607642e080f70c822aac44f81190e1206a4006405b819a1bc42f1857e801b15440fc85c10c26190445088110192229446688ab0ff63db444f887b0232251c4a280f5063a46948b78f7b215627b4063807500b62d340d581b516963dcc00692ad02fe21ac386858326121ce2384c0f703b217043098641113e04640d480f70aa207642e086130c82227c08c88a125da22ac3fd8f6d10ee25245a491a522de42e4062807516963eac9fa827706421be419d87de8aff170430986411142239c06686f117d615fc4624659898206dc309809303b2170407b86411142229446688770e122b2c2a8831d0f4e119c3e98acd255a154c7af870d01de1cdc9be86ed0cb11f4e2a88613019a1bc449289ed09ae1c3464047c5a55a154c7af870d1c563b2489389b508620e0c76947a7863a047408b8acf0e361c4c07c8db70866364a384c613012607642e080f70c82228455588a5119a22ac3fd88a310be21dc44f887b0a9a0c748308aa5159e09dc85c832110021c24566870d096232342938a9d228e118c03a90d7055506de07b81d90b82024c3098641113e04640db87a71622459455647a78f4e) (ReplayFast.packedGroup 6 0xc943e0843507ee2a5c1b2c1890e2211fa07ec01f06f20d9407e8325086a107c1a182770f1a321c1ba437981fa10c21b2c0fd03b21f042188365031211fc306849714b64de48de436588860d941bc4497892e2792218c01f064a10d47c9841e81fb1f0407e80f70c5a10c400f8325086a09dc964859906f60ce41e283c701ae1e348bf91c1134510c600f83250f8210d420681d907ee1db400687a70f8a15fc21847a783b2016c54c8a6913e2291c52d40fd803e0c9421a80e10b3203f2321c643233d166613b8f17259110ce0708bc920323ecc15c92c481fb007c0708325086a07641fb87c10eda003421980fd02c510ce00f81d9064a1f043b6843507ee10cc07ec0fd0b3210c207ec0ef03b2185c3e2805b13e203f48de4433803e03841928435081a1f040b485570e361e9c2188433052e39c23d3c01f064a10d438d87c1081a1f1402d87a7052e10cc52d47c58a622a5a3d3c01f064a39c23b6d11f003d1c4653989f126f62912382ca0f018e27d2374ca31138630a44e246bb8d8e323a33bc6c7056116566fa835d06be0d446f044d181ea03e451f442f9a020d5c66e432194b6024c598401f8f7e007a12ac837259903ae51c80eb13e103f67cf92ca81ef199c13282690cea4a24381842f05bd01e67798078819301f4821408589ae134407e83ef00721f4200fc7c1010a03dc35d8321003e03dc12a843507ee165200fc3210f8203dc042801f04ee22a41ce805b1769021607b8a98803f1f0400f80f70909007e07b8bb50cee10341908af9003e09549b880f70126245c3e680c8803f0c8433b840d01ee2fdc00f8085176a032607b80c88cef03dc33b848501ee1ba41fb840f0b2b2ed407b8a990b2a1bd68228ad68dd303dc190843504aa2a6435dc0eb176919de07b848501ee2fdc5da8a9916ae184c4ed907f15ad1666064857f952a22d451b40c981922a62219cde30f1e10ca242c44308ff062454c444386ca2a52219c78d05561f84639443194b2016c59743b191aa0b1a1a1c27706420dec0d69203058a4a0447b8e8b1f550d067b6858481ef1f0407b407998e61b2c03c4335a7760e6c1e8430f8112326a0ebcf7f1f6600ac1ea8343139106de0439302830f3ecc7c082b9126d03de0c381b701ee0c8457c81d71556348412a41d781ee0c8457c818703ae0954075865e83af0c842068aa1003e021402d865e810b07043c3878308fe310c19f830f0bbe4a2404282b30f2602443b68afc810b310c19f92890d961e347bf8ae70332021207bc18701ee06de0c4858e81ef0d0419a81870c3e03dc207890b00ea4a245fb820b04ee26045aa8a39097206cc0db865706f6056c852908d04ee0c843678feb18e63bcc99141b78e9e1dc484081d881ef0d0413b8335030e0c8407b8255086a0fdc4ec8ad5147207e482680f5063a4f2c5d28d891732075c08b40f7868209dc19a8187064206dc45481d90642187c13b8ad513b216645cc81f901ee03d418e854f0b86206440e92051eda1fdc06293f510020b741e18dac86830cd432f8186866b061c19080c9012615d419a800504ee06dc3b882550cae0dec21a83c3078a0f1c2a682dd1f963e6c7798a9d18e61b3c8634335830e0cd449e80931ade227c08c80f70ced0cd60c386f508160fb4585428388da3d92121ca9b050506b61bd817706ed061e54b8997030e090c1a0831d0aa20724208878308fe4d3c55086110f0e4dc4190891f13e229cc7a08797114222ac45288e70ff623342428277066a2ae40d6874f1f523ed43d783b10dbe0afc35d90c2835b27c418e878308fe1f2c1bd8f51218e06b48bb4341932e2a5c2a89119113e291408c916514e5090e0c38321081a1e0c23f82430392418c1058785205e34845fb89350f0e0cfc07781d9152e3d1445088ab1eda1fec1a08433086201d42a890b2886723fc4794431a51227241878cf48683263c4c5424386422be412a8a97064210343c1847f003e07043c38c43067e0c3c1a089970e0a22ac3fd855104850c3e944827b04f22bf2121ca45234a45bc062807505ce0b7436f87de830f061c54b41d78d9e3c349564187932e15fc534855103ae061c13f8277063a1544219832113e2246c48f8f41113e228c45588a5106a20243fd88cd13a22ae44008a8d0e1a090c218870d0366362471586e9060e307c70c817f0bc2402c49687c51501090e7aa8711183e003ca1041878c220c841218863030e1e9c0bf8043010e09fc13b90cd26da07642e0917311423db42c18443123e2ec41878f1484ff121453941d78aa22fdc190840f0e0a229446688ab0ff6228c4049289063a27c448f85c903ae242c13b8ab910021c345f687111432472404a901e83af2fdc4f881b3123e0c842078435251209fc52d83a7148e42ec62e81d71d9207647a8836702fe0dac2e88e67239e3b4413c84670f123d1a3d3c09d030d1c4638885bb08de233a388cf650a4e181c79f4709917e402a286c5db0a191c162a891188cb7102c5344643835e190c40d46598b1e2ed2321c80920a518ce51c85e3818e27ea2ccd12b15a9165604989fb018e28ea2c7c3e516e515fe4cb8a69152e2914308907e8ae30fb455744c3898646aa006cad715aa0034522454d9fba0dda260c18906c9125e1f189e0890b0f8c52d44399d4e3b641838dac886710145394407952a0de653783e314ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a00bc01f064a038426c8005048e4e7c528840f002e01e406480e5a73209dc0c340c9803e00149cf811d0386103c042c0c9064101e6431819317c5005e00f8005273e04740e1832501c21364208840f03b2005c13f805b84ee00a200bc01f000a04740e18a51048e218c9c3817f01c900360fc90f5233d0016002801f002e09445da800d000a007c00b82510b1e0212006c005003e005c1288ad5010a07e402d8017003e092c1288005147200345d18325174a22445d580f716aa416c13b88190972204410c80c500f23eaa07bc01f081a0ccc7d68ffd205a4eec979913c80b7005c00f8251010a197c002c085002e007c125818900b6001407b81b5039903de0428189000a00345d38545002e007c125805b14762f4444f811915ae42bc2bf83f71312229446688a110220c945998181039a494495980c50dda090c063c75d118100160d4808500b61dc40c481b5000a03dc5e888a3101222842e4801f002e092c06385d1001a0c945598acd03661514378823d03aa01d413b82a90a76268a0d4c085003e07cc00b40f7810a007c00b824b0bc5021600f801704a22a5c00f80170496021413840c987c629ca042ca99002e0034064834f0c22007c1da824b08420eec4f885c924b222847b68085081a4dc43b240858b9249644508877113e046430882bf150e247448c8a4514d203dc2a2907b259617a410182010109032600f8017001a092c4f885c924b22294466889f02320afc5438a5b148a03242a281af20864acc2f540f78cb62912006c017044208d4006801f04a21962014c07d0042480c60f400d846a007c00b8251176a088430f801f002e00a41dd8235064a038426c8251049603dc2068ae9066606d468f8fad03b2072c0e282b900560a041bb83750f1a010c02891b5066a11842ab865d110e046451c800d22fa2eaa07bc01f002e00a41dd832501c2136412582771f562b1416e86f9057206a41bb83750ee203da11ac2210052007c07080170496062402d85750ba21dc49fc862711c64a44002801f064a136413b8fab0cae4b7416e8c0307b9088600f801704a22a5c00f8017049609c454c8611003e005c014832501c2136412583bb13e2172492c88a11eda09dc7d582dd0df20ae40d483770cba08820d4c27706760ce48e092d08053007c00b825100521304203801f002e094401484c1049609c2014c029003e005c128865f0052007c19280e109b2005c125805b27f2189c18c85c917a2228c4048235166606040e6840d03521d741218c390f0e0a340d590990ced08d600b823500510c6651d83ed0e0900a600f801704a22a5c00f8017049600a44f88a990b92189c9fc85d1003e0c9407084d90c22496445088e7063210340d4874f0f1a1d744af82430dda30e43d787870f2a009446f4319948a172492c88a31012227c08c8a6914b64cdc20590bb151a4b2c03a8557257900a600f8017049607640148f4484e309c43088a9884e327c452285c90c82227c08c915f14e508d600f81f38496125a0e6cb5715ae102c2bf402983b22a644508f6d13e209c452d4017802e00a41b2418781c2466403e816924060b0c07ec771252103de90081a1214a465c2bd81868053007c192823501ee07cc21a840d0052001400b80fd158a09dc0d085d10ee2195c2a683c31de60b7463980d70f1614ec0e69328846b007c07081f3064a10d42068029002e03f411a87711ed508d600f8ac5034107ce00f8325086a103401480fd003615ec0b98339030f001413b86570f1e1e3483b4029802e007c192843507ee1f0401484c10862101a03ec75505cd00a600b80fd21ba007c1928435081a00a40cf804f284100a63e080290cbe00a400f8325086a103400b83f70f8215fc0638633155e2acc1d3823480531f0454b820d005203f400b90dd003e0c9421a840d232e068c2e88575253641a41fb8a990886038431388e30632046c03e816902c61e3415282c31fb1005e00b801f064a10d4a01841e81cb007c19283791531005e07e87c107a6066c298865f0332064c0cd801f064a10d420685df03e60fdc21980f7030e005c3368bc90ab60392219c0e1208e136421980e581de184c23f80e50ae2152c5cd447f81de24a45658c970a9618f423f8ace8ae303941f691808a6303f41e9801f064a10d420685df03e61f042b88531152d15c600f832501ee247c0c3c1990326066c0158c4905720b74171827b1de6327479e81868a6303f41e981990326007c19285df03e6038482384d9086603bc48f8a991502325c308863d0a962a3423fc89f10f642421e9c01f0bbe498c1e9443381c210cc0b143d3803e177c07e8b0127710de62e0860d14b61d4c7b688a123de18f45439047150103f63e0837901fa062432c40fd81fa11fc1e98379003e0c9421a87c1080e0fdc218c71115310f4e218837981fa007c19284350f8210343b68379152e11fc29883d3165e4fb45a9437981fa1db400f8325086a10341fb87c106f211fc2b8457f8dea28ea2b8c571018e18cc55993ed155d15c65ab8a3b16662b5c2f293c2892f031c2b84379803e0c9421a840d01fa0fdc3b68a9906f2110c23fc7712009110e54c80c98c2227c452d8a45057e03248de4379a59e4e643c6807d8c2229a44f88a5b148a46f41d3807d2086390c3978e2486cb007c192843507ee1f041b28659003e) (ReplayFast.packedGroup 6 0xa4a423d1370685144e31b8512908738ac6a481211b191df62a28549137d06062a2853903021df23f0c7e1170e14f44df47e18aa214e44de477d8a8a14e45bf46a9805e29a20c9c19300550fce01789f087171df4354838a83fb07f44f343f187e600bc1f84677a63e4b6408f8d60874f0c6c53a420984123b4a196ca4113ce294c1d38a5e84131cb476a419f880a2d820a3c147152a29e41ef8a6e828f00bc5b083e5171d041e9d683d70826489a03cc00504f201e2064c73b241a0cb203cc10700f2158431582650c721c0407087e1019222cc2ff84b308fe0c643a6410787021f0a03cc07904ca18e4315870101c2140427e8fa50bfe12cc25a847f0f761e3c1ee8221058219dc25c815d028e24ba042c5a30af219ea03cc2650fd249dc3e187691f5e4b3c03c80210412041c13b819e80f31fa493b87c3010a01e2313c471105902167d787690c4e006c13b940123a901e613287e924ee1f0c2ba86a30c7200ac1038221106e210a02dc08500b61cbc03c4843a4ee1f0c3b4824701c21c0416381f281b300bc04980d8906f19a4259840e905b13547a948258d7a0d0a34bc6970ede0dda40fcfad05721042408c77f0f02200620383650f751ff62ef83231ec243fa004d2c900111f8e9c48008803f007c00440eb81d600223f0d10b00111f7e569800881cb039400442e185c2002203ec07d0011075e0eb80088fa749940044327864e00223e8d199001118f631e80088cf319e400442c385860022012c02500111f3651a80088f9331e400445e38bc600223e2ca0d001115362a68008886f10dc00447c1953e0022073c0e700110a4614880088f7f491400445318a6200223d3d23f0011143628680088f2f4f1c0044773a4e200223b6c97700111d9680280088ebb21a40044755a24a00223a9d3250011107e20f80088caf195c0044447888e00221b2c36500111be637c80088def1bdc00442db85b6002216bc2d7001109e613c800885030a0400442cf859e002216ac2d500110b6616c800881c7038c00442d185a20022164c2c900110b36166800885970b2c00442bb8576002215ec2bd0011036e06d800884ef09dc00442e785ce002237fc6ff00111bf637e800884f709ec00442dd85ba002206bc0d70011037606e800885730ae4004474da5460022380c70100111c5603a91008e2307249274705a1da0022070c0e10011095612a881c8deb4574015467b80ae19b626a87928cbf02d4125465b8c4a1eea32ccff114ad074619983768103074457f80808c831b941a142018f0610441d141a9840206a2072c20101c90b8610082e083af08040eb41078402041a31ec20123e105c610081708c6708048f641fb840207ea2f5c2011e29179610088fc8bc708043a645998402381a2c7c2011e8d15fe1008f3e8ae308044ab454d840227221f3c20107cd039e10080e68a7708044bf429184020a42298c20118711436100926c89b308044b944d78402225226ac2011ff1130610089aa897308048e044ab8402222224bc201192d1216100924888ff0804850446184021c52221c2011e7510d61009032886708048074431840212aa1c2c2010709107e1008c488823080446f40578402015a207c20121b110361008fb2880f080443943e184023ed21eec20110490f4e1008f7e87770804467437984023e021b2c2011e9d0d0e100867a80570804015419f833e068c02892f686730ca481f8f0e86530d741b08e88805300a41b0835d1d010c960dd81c1244d0c8e2ef87928643243c19085390a7a2732190c90f139615445ce43198402143441242e5808649fa171c783082d09c613882df800a259213fc027002a008c00e88f126022402138c02f1235094626c800884970b7c00442479f9e0022121c66123bd08f61008269113108d67d48fe90e961eea110c3230011086607a8d90840711ec68b42018402001600280088403247c017896883e70b8c00441cd85ca00220e1cabf08062d920dac76f0d2e0dea0d7c79d0ed2488443087ba8353148c29284b70b7211b47da88fc83131e0c47540299ce60da4781400983122c140048a4d005e2bb43df8028801329340178aed0f7e2c1c0498009154900a60148b06831326a4526405b862e016c03c4187970200bc5424181805e2a0a07bc6290ee643a422a86a481d718a48c740e584d2458206ccb1b07c22d82064c0d9096a46c2042c0851dc63bac3918eec810b021439687271ddd021646b8ee480f32f4c39587311e6d016e39487331e6500a61f68ade800b1efc002401f841e0ae49d640178c4e4ef2002c7c1003e00140648005003e4e7c207805b0c22007c002939f023a070c0148017081e01e420880eb057e2a1c53980850b9247bc3cb88a111ce1ebc3a7827706523eaa014c005003e00a4064cbb5023a070c54c40298052007c002939f081e016e2c78a968053184400f8005273e04740e1840f064a091c00b802900f2294406e80d72142016c06280eb057e2a1c53985c90a8a47bc3cb88a110ee239c26a84d70f5e10fc257874f151a042c11b83430bee4e6a02dc4c1010a1212014c66704ca19d45684017803e0c940028247273e10442078079002e121413b80e1030e4e640144017800a007c1928247273e01e420780170192039400f8005273e103c208832501c201e400b805b0193130454b4079a802)) (q (ReplayFast.packedGroup 6 0x1da407b874c81cf1dac07341898126302449140e78e9a091c3cd879901ce09c47fd805710e5039e380874d0f321e6c0c48027039a038c0d0840f08aa039c138863c81cf18e400e81c70c4e039a0c4c0270e02073407180e1000a1ef412c82710c7a064c3a6824712e618042fd86050f3603dc0c481a1081e115407384eb08e220b40e58c610a4208e20c4c1bf0bbe07d40c48ffa81ef1e6c2fd81a71f92174c07b81bf0c4e101a0c9c701039a009c13887bd01c6263c3b581a7000a038412c80db0325103e07189590341009e3de8026847310641fc871b1299070e489890b01262c6a013c175004e15ec3d284bd0e02073407080db003605dc9d681c30c7220dc0b98005087608e4434825b03ca064406c891300ae23f415782c107b908e60bb843b02ea009c2bd8639106e4eb40b9801b0e02073407180db01c2092c002862b125e08e48df82e3082e12c402b8963051a0a6c20783dd03ea238c16241c3800a0964088841b1c36070c70e8e0b1ca2362c36a80ab1f39263e9fe81a0931b1a0c7e347cb988a1f2a4c5c0371f99050e35c8143189e07324c4c47505e1261e34988ea930b00bc53f497982a648b417345798b5e15e21f1d01112f20f8a4c1cd0d1a0e1334654498184420aca4bfc47f17cd137e03093608977137c25d407984ae01e412d497784ae4ac21f1c3e316c629ea4b9c66b0cca25be203874c92d71d7c1a149698cce19d4381893c92cf372c0168e5c92cb1b2c352415f82be04524b1c59900860aba4b0c7471cde4c624afc90b163d21ae474802a833f0fe452e802f0126067c43542038406345478c84811e39080e1018d1309063c6a101c47d0405256e6288c9318ca1c8463542fb85f625aa316c7b70c59256657792910ee23f22453c36d114d255e84e905f0fd1005e834801723ed064e0c985d3036d1ade1e986b72555057e31b815e8993131426384c91e0d15e62d68579104914562ed93771eb512766c78d930e423642102c5d10f2507fe00d91bf125d06660cc81ff156906661028a3c832706640c94473812e46aa036c06d093a1454239495582ea47d24a4c783074124de01c8687099a3eea10fd02f043d1f862aa871a82fb05f401787e090272c5c29e89ac817f02fc7cc461d819a24da269c0cd0c3a204c30a844109a5251e16e80ed05cd251679387ab1e5124fe7ab8234927b0994134824a91c717444719283238607323b1c76306c924ee82f855f09ca112c7f581e30f1a129249ac9351cd91e8e3d887a28a8f151c09d87f7114a44e249cc939182a0d9c61f493986b20d5c60949378de22eea498c6e50db2092a1f1c3e307da29aa492c3e9121522260e0910d0666222414b90b48f97021c015477b805e2a020ecc1d916bd0c3e2d685af12610a163e5878d050a15d484e82650bfe15ec2d189250ef61c048d8830f0c791dee3e582850d4615e42ba82770ef524963e58575050a42742af8561092a13ac2d8892506e63dcc002825b184e2ee45ed89c7181d2496142857b11ba249245ccbfd11724682492c285000a15d484e855f0ac2125427585b11ee6096c49247cb8b5e1f2a142c277050924c635e8bee8187030c0154285800a24dc152804512620a14132857b0b4624e43509311013a39e404d82970f6a1ef401581f304b602ec5fa4939926e0a942bb49378b4616b497c49358c0618042bc857b07ae0f642098348926316b42d18930850b16b42d1828512630a8c15084a6850b00142d685a325f20a142d685a3054a12840a9827b013a15dc98887bd04b630cc610872f186124b638d86bc9253242c504492597b6309c607821506be244a48fc5450aa2264248dc6690cc2246a1e3c3c7078a3f2a48ec6750e2d245e290852308da1c5a3f2cda91b4e1c9c6d2403389024c2401987e490c7120c4318f0482fb245c0be853d1515246e2e8866c92333d34666847e922f05f44ca4321864230ba489c90b14a5243e0ec8b188b37108c769452d8c2a428c9ab44af895e14b420181010b36088c954859f0a11242e0178a5a9203183c9a548ff951e400c54a48378cc620da042c271010919b6138866c8fbf08843ef48fd869e44ca47bc42114f92276294889c90c31b1c9f046fb824e218207bc6fb01ed23d609f8f3891e700fc93548bf84ce22fa320c2690c8123ae1358747068515c613385708a7718dc29d45e38dfa178a2a6d2890a99098e2d6826291c317d49d748df9726237c53e485f81c6217a04fc4b10c46027a46fc02f1225235e6f18de7034605dc8ec48d580c208f2421c84311aa34ac0978d8891ab04a499e48a98cee00f445488611975217e13c82e6884310842018ac68cef19dc42f48cf82f60d2a462c70109f922fe058806b005522d620683d89153227498f803c913b4c7c64f46418d5a190244cc333001122563b5837a91130ccc1ba48738f060c8a435cb430126297a25dc50f0975027e03390b1013d019e03080668b37046444f881d110232642cd908e86ab21ac4398ecd1d8a0d546f8487390e622241aa8df30e4237ba444cecb0e423b3a439cec70e423b0a435c86b0e4a1cbc7008efb06aa3c4a435cd3d10d60d546ff87291c0521ae77c87291df921a60f1825a8e2318e43884863890211ec68445898b1206962ef81a490c304a40918ca68cef049c33b485fa5b204c469842d383860fec16948579ede) (ReplayFast.packedGroup 6 0x9344cb47098b961c242c141a582ee06943c98f61230906962e881a48bbb1774102482d86860f4c41641d7a512075a4eec5490a7a2a0a358c6b10d5a149249ec02f13b921ae72d8e5d0e4a38aa179c2e701c247a40a9824b016a3f444358e5b1b1a38ac3978e59053e0bca435c24b05ce02d40708fd101ba24f444d8a091c5e30cc399886b1cc1282644d872d0e623084716886b8f1a1e2c3c881ad10d50bce1798e148407080c2f449b787a626da476c8ed04091f2e04887ca8c1b183485344819dda12047704a079db6120477144bb816e12ea4ffcbed005e271a253c4a7040906060c081870a5e263e4c7802f1515046e7f7811a93fb1e743e1484385ce1a644f9416382d2210c4cb412582c604944cb492f837a1bd649786f48cab0da432a49578e16255a4fdcd8b023e351a4fcc601076127de240820493eb295410249f385ce3c4416e49f198b608124f6c089040927a616b84fc93cf0b1c0e649e58af6163a4f0d017213527062338204932f270401789969353175410249a78a5215043b0477d8efa26a42a889a688630aec15c843090c7218c7844963934e01ec4b14993932600bc51f49db93d200bc4b144c9951a00bc4ce41c78992071a0a8c24b02a20732261c5d508ce4cec261425f848a4972002c00504bd0b4e00282d2833f00140cf4079800a01e24afc00512bd0666002819893b300145ec4977800a25da494c0051251270600289c093af00146204913800a244a4e8c0051725237e00288de939b001452143a7800a0e9a3bec0050ef90606002818083fb00140fe4147800a051a196c00506590b8e00282e2922300144884187800a061a47bc00511ed272e0028a6681e7001407949c9800a2b1a0c2c0050309271e00293ee938b00145cf4999800a26624e1c00518792416002890487c700141f143f9800a0fe24dfc005217926f600290a89377001484f49b9800a4c3a4dbc005188d226e002889a936b00146124259800a096212bc00504ad094e002825291f3001447c49b3800a2d1a4d8c005170926be0028b7e935b001458a49ab800a2cf24d4c0051701269e00289ba9347001453a499f800a2c5a4cec005171126560028a20932700145604991800a2cfa4c7c005170d26160028b8c92c7001450f4961800a284a4acc005144d25360028b0c928700145ad4923800a285a47ac00514f1238e0028a7c8f8700143e1441b800a106a45cc00513f121a60028b1e907b00145c84837800a2d92416c33b1169207e0ba9280902b0a5c35e4813927a13d412841fb837e07ea3f4c5db23291f8e2ba82850fd11f063e08e0f06d637523e0c36906ce377a3ccc00514fa024c5c8463f813208121f0c3e11ec117a625282048b3f0014536802f16b9142604e82048447100c08085390e2647cc11189432552167c2f485088b3b417c102421d83f2184c8f9821d0b3a167c551863e8ef712c43b0d1430409189e31186e2876f34541db8d028a9709dc159450d85020b9a281c1f305ba131634e870282873fdc0a142058ef60812238c4031f6d105e0028416852311c419983cb0ebe14341484471903e347a12dc5c50c2e1f020e1c5ad0bfe30b463b81c318c508160028b7c835f001412d41718f3a400c91080510ed218a43c18761040a06bc36381708083010402282e6883b001429e8a748833001409f88f524ad0d260e081bb069110561bd92910589103e0df883c8803044428192be863306ec0c881f0847300145bb85450a96261210fc22102cd07fe0028414838f3c1478584cd0989070e0168520832714fc1b5912c82fb015c26a8322822312c496a40d985ba13bc1254027804e0364073c0050eca378c4af40d981b2039c0138701039a092c0be819301b6038400287bd0ed61e243c7913b04e2495c31e81110536258484541938ed605f407787010496009c18b81cd01c2031400287bd04b64ac448589ad12524c5c58d417d804e00140be876b0b2a257a0bec17d0e021ec406c80e7039a0384002862b0ed61d1c73693191f62087c0bd8253204e2f6438d921905a625320bec7010f6203640738027039a038c07080050c5605f4135874708c21dac98c821f032505f61ba87b101c60384002862b04e211840be81938f7a09647d0417d800a4c2c2ca81c281b3009c44a80270e02073406c80e1000a1ef412c92b112bd036613880e7004e1c040e680e301b60384002862b0c7211fc3de81c301b2064c115825b0bbe495c2ca8de3263239b41c887b1106e0e3c474902724322fb418c8fed02fa03dc6fe4193800a1ef495881c281cf1f8c3ce80270e02092c18b81cd01c20314002862b01ce15ec10683d7204e0fdc0c98701039a039c106879d000a0f5c13880e3003622d419f841d038e18ac0138701039a039c106879d0af603840028bf90c16138c9fb9219204e091c3a791fd03861c6c0be80f7117237f20e3c79d01ce08341eb83f70e020734315857b204e009c070824b000a071c3de825a838f0c5c062819383fe4ac4489890b135a2aa458b881303f21002073c2470e9e009c38081cd01c200140738193038e094c95889131252242c4d68aa9102a2c620e3c2470e020734138863d004e071c3c792c0838f091c073879d020e4dfa0c9c0272005041e002841c81ef0d9c1af8e7481cf1e741058106804f1c040e6802701ce09c431e80e3034e))) (q (q (ReplayFast.packedGroup 6 0x1d410f4487893200bc3de8ac313a20fb443444518f56274219ac49908a224ec228844b0932417c11682530eda11442728feb26661264225855f0c4208b401789d107ca3a6408383ed066a2532228c4c1005e237c24c862108ee08b426089d107da00bc083839b090e130c82585cd0aea18d43bc93d3032a114409f814918c225a43828f97092e0db44e3871b1019114624c84c1005e08b4310877108ee27441f681070736121c261845109b241b438d44d9805e12644e8822d020e11dc1cd84d91eba271c4a287030dbe3ac417682211db113666e087ab1b7a488c7ae89c71b7d130e1298ac30add121e60e848689831ef424c44879a3a271c38d8117133236fa205c81b20b627221cdc40b139108b624c822d06831ef44e8422d8b26265c18e849908ee187c1a081b3090e08b4102854f0a6e01ec01789850992060c2a190530e1226c4405843f0c46155425887f720e213ea116c4870b26265c1a0861f063a126423b802f0baa08b44c289b109861bc463485490992156423384d92472232c87c8d24845b121c2c989970682126423b84df07da17542af856f20be188c30f802f04160b7c4c284d910fe1fd446580ff09923d7c25892ad045a08c4087911709821adc1eb8ced0736113c11e44d9830617140d988091116414c2c180751ed1121e1a08593093211dc26f820b090e174c13884d88ba7173431087a50c6a2544261c997005e26c43788c690a92033426485590d9e2b742618d78890f0fb44cb81b3005e08142a784870ade1dc49e98bdd02fe10fc805880721e626c22b7c02f10d1121e4cb8205005e21a429b85cb0a9e01ec0d993d301fa05fc21f900b1576202c3fa887117ca121c07790c10991137e1f2839d805e20da1a0c593132e12641a084df0b2d0d063d28499068200bc2cb824520be237c1ce898486830d0410284990b2e06f41228f70868300bc1a089590932164c4cb84df848a26e43d2802f05be237c4d88a11080f31a44ce43418b26265c2a787a50932175c2be831d005e0d043a78597037a09144dc9261265e271c46f899d03ea41842b7813d09be21ec46a88c7080e1cda2cbc02f12b10d0601789590932175c2c98997048a4984017899d23fa41840bf834110f9164e24c8593049215941c08c0d005e271c38d84c9005e282c4d8459389320e04606802f040a271c3de85d713a2271426484650a6a237c4d886f111b221d44c2843f0c42239224cc4990a7300bc3cc45118fbe069a24cc9c908ee126425e840b03f200bc41e82df0c2645c483f8817208a1cfc4cb82051f7e256224cc02f107a26c482d8f9f120111de01789b288bb157c10244078dda1efa10ec31d0e2629da080c5390e26040410e43eb87d632ac0918cbe87d7049c0968d32864336ec6b8811f1a290bce8dd898c813b027471841df83be014c87041df84ca1a8c84e8053241611dc2e781de847322a40b3c167132d077e3b488110f25061e84e84770b9e014c351920b04ca0b5c3b487bd1022101c3c940eba13a03ac801415183e608f409240eb80a643843ec80530d46482c13288110645027666c812b1a9d022604480eb013a11da07bc0f702a20d746f240eb808e03ac3ec869f200621320a8c0f71bf103ae044804701d6404c04e845a81d7022490980eb0dee1bf443385d30a6503ae0758047092a277c22e86290cca3d5c47e895e81d7022404b80892426011c33c815108ba42dc14d86610cc603ac31485970ba6293c3ce8651127e077c37489490e2e067c20b92f482a30274044c04700ea10fc3dd8a0705e60224426845b13be1984332869f0346061c0a889970cf20c5c6f189131252242c48789ad0c32152444741518346054463d82b9088e37dc489890b1e92243c4d6899f1c2214bc3898dfc830f026c4cb91ab039a0c840d787c11226242c0c38238864321bc31a86250cb63d5c4fc40898c52281c04487691ead08e682a89ac8113281c02387bb047218a428884950642022424c82f30b2607341f592090f6247522c9c629064215d413885930f9200ac1d8820705a6094c20d89dd1c991f2631483210aea1ec405f45938c5215d44378ff320d20ec2288ca070f76011c22e9097272a14443318f5713cd08e65039213008e026c11087cd12f2053c3858239175d0bce50387bb008e226c2c9845d212e42dc075886f0aea18a43ce87c904420bca3e4d3950a220ec40e645938f76011c2c9862924161dd4a044593940e011c2c9884d0eea3d5c3e48047242612642c9884d0eea3d822c9c499140e484c2c9902b0f3614ca503c867276e173c37e86f7242614ca4eec2530ca2061a3ddd2130d46427423b85cf0f761bdc299c7690cd90c8631a85f90bf617f431b853306411eee23b80470d46482c84e92130ed2173c3dd879b0cd9129666791eb025a350a241c5ff0fc613e223ec4a5040a11f42418a0719f1120e23d848319ed11f6252847d040912062408cfe844f089c4ee447d9dc633ec23e8edc880f26f4362840693f727ec6694a1d89d2486a50dc78d055d2866275884c93bb08a411583ba935f1ef412b491f84ca09a4013477d8a7a15244ee802f135d061e4cb877d0a9200bc48f81868473081411c8541030d285e6ba8cad1aee27de25289f6942b041c199841a942741d40f94a11837a4db40fa8fa1008618ca506c559040918ee31d87c29413) (ReplayFast.packedGroup 6 0x5c410288ef01321b3402893a282e3024c006802f0ce644b429f886902fe1d3c444841b15cd033604f802f107a00340178183019a09c42cb886907da2c0c4e88ac902e226120c1c093005e0b4c8228958819b0034066876b0f4d03363e1809f819a027a080c8d30e71027e3de80931392027c0fd80d3073a0034199855d02024eec7fe902d1f5a4bcc28f41018202003419993590aba274430f802f07ee19340c18783074206ac2dd81cb22a6169416f8959103216647b6864909ae26142e282810cb9060e006855d072e06841cc826706661a5c0c18379042e083410791cb005612e413e89810f1a07420d0c46d03a61ae46b541838aba0ccc1cc8697072e4bcc0c1846d1ad6074a0c1c3cb0ebe0392080c00d0666024c0fc855d0c6a189c37182710be217cc2fa85f72396175c3c1875f07aa0f6434b8101072e0b0407241018be60bdc08280ef0f061a5c1d08599035616ec0e2851f0e1a1b945e781010cda107c1408317108504062f883f7071e106c112825511c1027e0fd809f01e7024c4e4409f81a6265c049800d005e027c2ec839d0666311416f80f307ee41344d885550f0642d421b86971ede0a44206828d06f103ce1998fad205a3ff49dd92f125e6149a04fc0d3132e024c0178253013e248c59591510b3a250a04fc09304a6265c07a81f9001a00bc04f8183113205fc814880f023242bc4ac409f8c461554371409381260034080809f01e6033429c415f83921c2c7c682af13020e34145858681e734842cf40cd8f7a075204fc00d013e14e40798101019a072462b85550962142c37085230f061dc4086810f187610d2066c621036a248204fc00d0a72040407981a1181a265c0e48639005e175c3c187bd1a42274418e81b5040a153c0af809f0be2188c2df81d908c6170c10f874f1ec2192435f823701de03344b19050819b033443c415f8a7230344cb800d020206d4102854f0f7a274469081c90f0630ec2eb80f30aaa07643279155046e043c0af857b0c66087c3a7828106f605fc269802f0385087e017861d03870f944a1409f8a7230344cb800d020206d418e85d701e6027c0e142178c0a12dc4b5409f8a72027c37141c3840a153c0e48783187618e411f83f70386074c96985230c0a12dc3af805707c1027e29c8c0d132e003408081b5040a153c18e87bd13a234843c180f3034207240178231073e0f940fe8a2300f6150c003809f128506d60e487831876175c233855920ce15ec2ff82851eb2043431982e506f61e341c241a1839217641228a4b106208dc0cb93010c6503ce29c81010c72003430180f30bb209144189145032e1e0c9808a1111d217aa079c539042e0814103820b181a06d40bf821f103e0684028822d132e1ef44e881d901e60334378852c845b181c2fb9390843f14e410b85f7020200340e485cd18ae0674490855524c208ac114843d123a4d120dac539042e06d20ecc02f07ca076210bc6070bee2bdc60e41b58a7230344cb831d041618243018101001a07240178205042e27440fe890507ca175c3c1875f27a6074c0da8a230686150c4a186f91ad9085e3de8538820314e43de81fa81a71324049c0d3012604044e442138f4a1bca0eac3e513a106e6367820481a700bc069883c822f08142b2899681a700bc3de88df0f7a274406983e5022e00349ac800d005e256441b88911a42272208bc9971522034e282802f138e1c6c0dc80d3023a14f407c81172479034e3de899701a607ec13b81d483f700bc46f41d584421222069c1830c46265c2b186e30a0a00bc4e3871b0bae27441f681b9001a081429a80e11af60854a0380d303aa1f4c79982f10f563cd20eacc8b0c6a0b5c5e58ee71d6e0ba41758e9d1cc64ce2069c2050a6a265c2b180e11af60854a0382131912187c91586350c623a1c01b81fb05e2075479a87950caa20a426780d3262a02a48b5909283f714d44cb856301c235ec01b84650c460df4017906509f63cb437684ad11e6141c41388292762212426783af028a4c546dc41d5932e03846bd8e87006e322c17880511e6a1eac32a8f33105222dc267931301a60744050932c8373060c0dc8381132d06e6017800d030606e410285350392141438d89c7063a03e42eb87830f7a27441f281d50c9e346c41b41d58c6a3b9c6458967190506e60e485050e36271c31186350abe4c842ea905f132e0c7429e80f91dce322c6e589670e2208a49b387830a2a16fc1cf82e10e9614620c1c02f136103fe00d81fa812f025c4cb400d801a08b424c8477005e0e6c4e481f901fe08140c18997063a153c82680f50816416c902888b103a26144d880c5042e085444085c30c46266c2c1903d1339060e0c1800d0932093488f93b903761e5c28840ff8306126407f8997049a406a07fc477093208b40c189c9073600bc826905b13622074311855f11021fdc46680ff261a26720c1c22d139211dc116800d005e060c1028959073600bc205888b130a190c80a87150c31060e0fc8477045a0e6c006802f0b2e4f2c2e5840b132e20244458af310d226140c190150c3218543a7843f136209dc3ef8414801b08b424c8477005e0cd41028487139225640dc81f9073600bc9e585cb233e102c4cb881d10122204579899b10d2267416f87bd0ee24f4c2ae89d117ba05fc02881950c3e00340ea8497018a)) (q (ReplayFast.packedGroup 6 0x92c16e83370d3613d40268de90a0a1ca41378e5d104e488c417808923ca072a067c1631c1a3964341805f1c3e063c28881cd1a921a6c0538037095214141398829099e09ac426919310ce003c0088ddd19aa033c0b28d8d08d60452135c05f1c3e058c0e68d49014e383472c8683006e09cc41088ad104e214428a850704d620bc28c81cb839615f40b18e0d1cb21a0c3d286f70f6a12b472f81c30eae1cf41a1451982c63834341803704e620ac429922310ca397228ac26107e21b443d28702895314440b1805f039a39640c7802709e212a2288ce59031e017c0b18511004e13cc254c4a90f85144616c8e5b1cb21c8472e9117009a063c426870b03961c6c3e189c1095914160b18e0d06d20d9c72f87d91bb90e0e1f8884f10963e9c456926f000647120c7c1631c1a1a0c0c7804d05b2396c1c18de905e21a7c2be8e5f0f560da4202c7591eed0e0e02f816305b2396c0268e0d004e07fc4e887ab1cbe0d4e34f82f70ee2257a0c7c05f02c6383470f81cd1a921a6c91888271052200c267818f061312f410ac00d1991063e0b18e0d006e017c70f80a71bd20ccc02880470afa377466a8367042a033c03d818e82c7058c150816305ae396c16a8d4919aa05946c683091cb206444ab87211cba1c6c3e1851b06f6077a184c2a302c5064672c8cd513ee39520b1ce2b0322145416d8e5b00be387c184829902c50c262888e2a832338ac02f8e1f052e058e1748e1480bf0c241a9805f059a38ac70681630fa20ed46a48191104e2144720835d08520c4e00683ee832300dc0ff88da80bf0d4c70683091a92396c74283531c1a0c24173805f19aa35240b28d8d1cb61a24413885103220c4c06692531cba1c8472c829d1c2a01741be8405082e3932189c7a51c1a0ed40ff83f08323017c72d89d10f56397c0c88e5d06a64bcc50d41918e421e3472c416581de047c0b2405f86a63834720835d00be0c240c8405f86120d4c70682e71c820d7472d8d491d0a209c42882a71cb21c8472e9253076a0fc418b8075044203bc09c86f10fe220d403080bb1a7e346c41588530536385415a831321aa017c4c64313805e0e0c189435386120b241688e2b0a2a396c152851086130b2c71581db1cb614145e7851083ff0d7472041919b1a058c1648d49014600347068037059a396c60b8689023e09cc66a8829099e035425e8bbd011205b637889d080bf3834134811d02da0ae405d81631b1a24bc14d82a71c2a3964720805f06ba15cc184837d03fe39320b6c1cf1c1a3524134802b02da14646ee817703220d4c4af4519806e0d9c10a87068a2b47ac0b545118e622d3a283ce1f077a38e2282c86b156238c43988e6489cb3284667816b025e3352252c4a502d5137e05a8bbe89b306440dd81ee89a7003447b44c39c3613061e880cc8973270411282e080e71e0c7f78072896f031421844ad85ca022410244a99352117432844878822121a232c4b108c9128e07088c482b7056c20a44a1808e487c0e9811d0f16018a24dc04705e11266227848c892f070c2df449584aa4882249c2210a9512461ae8ec8891f177c926448d81c205aa245c0e106f5040e08186f489131a7c17b4487838a16fa241c1c305c911de4e0852488eb06e4235c1c108d327041024467840a274c17044659382148208ec11d2525117e08e856888b704747e14335823a0cd222cc11d0ad5044e08e8112822b047408a4259823a09620d7c11d035d094e08e825282d705ac4cb416582ca265a0b4c169132d08b61168996844b08944cb408f811e265a04dc09b132d114e31f899681c303844cb444f8ac6265a226c557132d112e2ae89968297052c4cb415782ae265a0b0c161132d05560aa8996827f04fc4cb414d829a265a0acc159132d05260a4899682bb05744cb415382a6265a046c08d132d09261248996844308844cb41098212265a085c10b132d040e081899681af035c4cb40dd81ba265a0a7c14f132d020e0418996848309044cb408b8116265a082c105132d05160a289968863186c875441f878610c2205c8630bd101b62dd806c87e716cca0f43ed8ba214ca1eaccc10bd105f6138817c86c70d3c46b403b86c600ea1d7ce110cb10e862e0860c873f1d143d1439d84d224621cdc7011f890e162f884828703013450c4005800a27621bdc70123610cd623a856c866711d422c42f788ea117a178c47508b50816254820485cb128410242e18946081216fc45304090a162a982048503124c102427d892a081212ac44b040909362278204845b158410242258ab60812047c08f0409087e2468204842f122c102409b8136081204ac095040907ee226820483f31b1410241d98d9208120eac48f0409074e24d820483a3124410241cb8b9e08120e2c46b0409070e23482048383176c10241b584e20d0a017c9ab005e29820d5c961005e278a0d0c93d1171060e4ca802f13d505c64c8802f14c503ce4d8802f150d03ae1f9895881a71aa44d940cda19e20da04fc8f9005e23c204cc5d10ae1020648f853a807700ec0404093a4823e0a014c8331f4e23ca006c0f3013e0034017883c801b18ec30980cd03f2027c049800d0052265c12c80f50aa241cc8b492a0805303340698093001a00bc3b980992026249c3b4922110d20b4c20d80eb0051026601789b1001a03340e080d3130a) (q (ReplayFast.packedGroup 6 0x8b43de870105aa244c1908769114e1e340c292190e36256a0c2c6390b6e09647d08bd7030a3042190c0e301b609c430185fd02f6489c31e8783090d004e040862b0e0209c4009860702f63ec4913820f079a0f14013804b081a0a2c10040138102004c3ce82fb8f360e7a009c08105f61da400689130102262434f87470f7a0bdc0098053008e3ec49138027091e25dc1e180e503921e1a17dc0810ed202043de862b0e020bec0d1817726662ca4453850105ce12c419a816126910bee006891301021ef431587010ece0bec2ff88051cda140407080e3083e24d412c8c0f06be309a17dc0810f1a1d1c3de870127ca0cd417d83210e3625b40ae807906924432190c33504410bee006870101c2244c17381612561075628b833481030034315827112e6091c1a583470036004c489808103820bec40087e90bbe1d5447e80e105aa047435d408184e225cc123834b02f218ac380874d0bf60d1c736886f0f7a020411682850f0616fc0ea821703860fcc439875512de06bc35282d512d902063158701127e3fcc1388973048e0d2c0bc8013068e39b443787bd05f6020417b8755066a038217dc02104f61d343cd8247058e009a17ac5090a950bae16582d5004d0ba6506854900610a7e06e850c84eb2ffc221426f896241ac37f84fb008e0bda12ec9a91382119a11ec9a90971074e12486510be6042c29085bb0d1504be32880310a9e26a2041c1bf010607d2045d36d0056065c04581ea825b17cc878412984ee07ac92681f104b206fc1108a9c824f153c0184123845a123207dc54f01f606e409440fb824604b416582d9024e03ec09781d30e461c9c1838eba83a734a43968d26825f0a746708cf105fe339a096c31d024604b409380fb19fe1c8c67e81db060e33a2096c5290a9e11dc18e81230a9204a46db87231b6a076c6d183011b360a646ca8da103a636ba094c12302521cac39187271b660b646e7412982463744399872d1b6e0b646e940fb824614a42a784770a9204a407d812d025e016c11e81d389ea1df2097c29b05b20b2c097872d1d460bfc75e412f9d4a0bfc75f412d854e153c2a4812904ba04b40e98ee1059e04ba096cead04960a64096425d83a60b6411ecee105b604be6d08e6a825b0bfc74940fb8252048c29487230e4e04b40ed82d9025e0a7c07d412f83b60c1c755412d825a016c14f82fa825b0a6c15382cb1d420bfc75d41238a9e1524096823d025e04a4091825d0e461c9c1378d7d054e3592137c26f1ac6074c1528d5f1b423542137c29b059a0a9c6aa82ff1ab5097609181291ace0a6c1538d571afe1cb417f8d81059a3572097c529001a04b411e854904ba34ec0978db705420a9c6cc8dd10e5a1a0c6e98cc9059a1f9212ec12d047a1cac391872704ba373c1538db484bb1c9c39585290a9e04b411e854904ba36cc0e982a51b5e36846ca425d85360b3415387e50602367a096c529025a049c33b90090e461c9c69c8d37059a0a7469783011a5908f612e87230e4e09bc09186fb196232bc166829d047a0bfc651426f8e4e1c8c44e8cbb198a330c166829d047a0c0465b425d9966048c663423d994a048c65c41ff819a340c5e683bd0c161784677419187be0f944eb8f011345063e1f5832082c71c7c7ca827482ab0b540aa825904a617640f8816312be16541928de282c7055412982590bb207c40df924d05aa0b640c782af02c642242a7810709a64bd20c7c78d0ec9058e12c82531352444c10241319b763abc17f8e968257070c1024101876a1f4204ed003066501b60c8818f02c601b4168895280db04c40c8809d025638bc0b1827b12da01b4080825103721e34363845b1c6625bc228406d83fe064404e81630262040429481250c6a1ef412e8bcb12da04ac13b827903721e343c586c71842314c62c8ae100f601b42df8fef0f560d8411e81bb141d09760c8809d031e04c412e8fde84d73fbc089412b82561c946a6425d82560bd46a041ff831e1e44158419182024dcc092418f820204940c785171fee284a0c7c163053204c404e8101031e064471681251f4609dc13c8c2318421a740ff825d1c521a0470c86d71a86029c3538ae104de09ac711835112bd09be1828e2684d738b41a283b504c220cc19786c284bb3e8c035825109d2074410b81df0a0632741f186db116a10341eb9225071e3e5a0ffd00d039713a46f4419182561ca46a5418f82c60a644b64163824a0b7405d82a900d61f4469f8d1b153904c618e8cce820300c427284a5026205aa02fc09b02d500c6018805f02c6387c0808e2b0442072c72e818f1c2a0bfc6c681ff04ba064435f86ad0e721d7446880c50ff204da12ec07523d204e40e687fb0dda234c39b41ff804e05920c7c031031d072e018805f1c3e0c0470a818f853a0a6c0c84101863604020b2c6270f8504060b1805f1c1a00c472a825d104e214470f81ff001a0bb417582ef05d20fbc6c68e4d1cba385498385068063058c02f81650062033e12584f505b900c602f816302ca12f406786bf1c1a387c18b8221054e0a7466a8e411c2a00c41ae82ff11b620a418084cf001a324409b87fb020105960b1805f031e033c0b281cc831f033c02f81631c3e063c16c829d1c2a0c0472e86ad0eb9063e067805f02c60b740b2c04d21c1033e02f81631c1a396434180cf1c56) (ReplayFast.packedGroup 6 0x342439890fb1a190e4e87d8bcf03e50e3e65e8ceb060e343a1bdc023022900360068c1886ab003420e4351801a24da1a5c00d1d810d2600689d6868f00341d3427f801a09fa197c00d09a10afe00682be865b00347de4325801a3242190c00d13850bee0068902852f00341fa424f801a093a0c5c00d0315035600680d4848f00345324235801a2a22116c00d1219080600689ee83eb003454941ed801a238a0d3c00d152d06164fe83b082f7116c0e081b9094e1f643c9417984f60b9a034c0691a7d05ce110854f06523c3a0aec0130f85048e4f2802a80f326a42e682f680e7003431c8bb709a2301a036c54f131203da032cdcb1b8e1c846e4401380261ef438087a500da400c039876700ca05740b980e10442026c1738079024505ce0068913035e00c42a888f511fe27bc1d793cc82bb049c38084a30442217c17b41278a9e04960d7803080cb003403680730ece400c48980130f7a18ac38082711ffe177c09285ff0bf2181430384b1096612d44de83dd09aa049c0ae806501ee0b9c2a7822082bb18ac380827900560bdc0dd88c50b7e0b541f9805a824f14240954125a00618ac380837b09f2038c31e82f7037614248864073801a244c00987bd0e0209c44b982470e9a04b4066879b0916015c03987fd024901ce00681af006215441ed88f480db003448980130f7a18ac380827100da038403989730e9a24fc3cd8125034606bc0938494824b05f413d8de680e701b4071931b002618ac38087690f621e3c3c4878d034625540399027024a13e42fc85bf07e60bac02d412589c6262430585090b660812036c0130e0209c41cd88c506f647dc0d1936500a217fc2fc84b3025a177c01583dd0f1226240dd849680cb003448980130e02009c6f182cb0f1a016c97982aa802f003448981a3002d007e0068913263624e200bc1af1bad004e00680170ed20194489801f002618ac3d8878d0f7a16540d1806d01c2038c165895526360acc81383350a1101b62ca870105ce08840368285010327fc38d88c280db18ac3808335131245b2032c00d1226005c00f80130c561c0413882cf05921a84197827900ca08b4226806d0ed20bdc28091490bf212cc3c7878d07ba0ac483a828f05820d540b9802a80db01941168279002e1a8400f82cf012e057414b800d1226005c009862b0e0209c43b482f7034645243c48599065a05e2032c01f05920b3c00b80130c561c040408501096201943b487bd066a14240bd40658e02007c167862b010214042598017059209c403681250bba01941ee41258e02007c167862b0102140425887bd066901b6025864f00d9020613c801f059e005c35082c90e020204092900305ed049622e81d104fa012c0928151a22a0962092d13f03da06ec0a8408189b6007c167832f002e18ac2c8898911ba068c22e827d02e605d43d8860b0c7209640fa40178f7a00341388973003e004c48980171bce08b43a6879b059e0b2413d875502fa09f4025c1af00d9005e00689130e9a1e6c2fd86010e0221bc123827112e6007c009862b009637dc1d891f7002e41a422a817c80971d343cd8701025a09c44b9801f0c560b3c025827b0eaa0bdc04092cf02fa41a2040c62b0e02007c3a685fb0c0221bc12383b0803f004c315870104e2009c00f8125030a25cc3a6812d0f36012c13d808105ee1d5416a817d02f50616006878f004e1a84092801f04f20bdc04080130c561c0413887b10f1a1ef43c483350962140448982d502f63ffc230863d0af6409c289895506a905ee006891303460c745ea41258ba204920bcce3506b23762092c0270e021da43a692f70f3613ac35181f3054619b2040c70101c208840f9401f892a007a032c1c303f2129a00fc1c1050a08b422e8027002618ac380827100ca091c00f93ad0c0e0834105804b005609640e289ed010207cc275878d094d020600682a30e362edc268849c80e705cc0d34065850a049417d870104e20204032802708ba0a1409282fb0f1218ac38089bd038601cc0f984eb094e14240d14125804e09c40924065804e09c4032812592e61d343cd827b0cf501963d882850e0209c4032808187ba1c6c97e406583861e343c48285004e004c0328073852a24b2032c00d12261c0438d83548027004c0e0800d01021ec4009822d0f7a01cc013812502f20c8416589130ed22ca40c29219100a39b40718747088e09c419f863d038a0f0c100841f00ca1a4c2534179824a02043a38073004e111c009862b0e021404259823502f205ec9138393012a0abc0fc8986846b1c0431581250a0212cc2fc85ff0102004c138823503860f7211ac7890b7d05ee13881790822489a092c7bd00e6009c04087b100260a14126869f09b6085c13e8789024a201420f8e6c824b00343a38027088e18ac138858f024a05ec1e1924111ee27fc63f417b801a18ac38082352632123c4bb8912824b182c86587c680e7004c040862b0e0209c4192832f068e012c2808125042e09f42fe817b1f62489c039840c868f02043508013050a1d1c13884db09660d0c0e187890f1a1c6c40a84a6824b0cbc04086a10f62004c142822d0e8e1ef4315870104e214043058217050209f431c85b5024a0a54164924125fa2092092c70103e60ac491d825902490cbe31587010bfe1f8c2804325801a02043d88013050a))))) (q (q (q (ReplayFast.packedGroup 6 0xc688800b1a1a1eac66e83690d1a3ddc14b882710a20fec1f8400b829a0b34005838f0db23d8c4ae82ae801700340a682cd19d633740018d1106d21a3416c8ca9006e09cc1d785491a12002c687851702c5002e0a682cd19d60b6465480a70006344466e83690d1a00dc1398821115a0c1418086d71a0a338c130806b076a0ef46808345071a37ec7fd400380523434013816d00160ed40018ceb029a0b2466e80391052133c1658ca9006e01c2005c00319d605341648cdd0092332c1b380391052133c4138851059632a401b80291a1a0fc437880d5014600a46868039104e21440018ceb029a0b2466e804919960d9c1f887ad0f5220a42678803059632a401b874f062e00345e08bc501aa002c05480a5031a062c44985ed0b8a222c3fb81390b0214a4391843f00de2f3c6874049807220a426788211076000c675814d059233741658ca9006e09a4013800d178e2f0c024869f00a216444c487d9015a12f4680842f01aa028400580a3197a02bc1da82bb06561cf407281c109aa070c0fc812b1fde163c1428112815f000c675814d059632a41648cdd006e00e441484cf00921f6425e807181aa028c65e802900e23432024c17f007220a47ea84cf104e2144410883b000633ac0a682c919ba0b2c654803700523434013874f17822f146838983088a225c06a857d001602a405280a3197a01240568d01085e02bc1da8071a4a6343c3908070815f0cac1f887410f5a32542c240ad86e24b6a024c00319d605341658ca90592337401b80391052133c014898301aa028c65e8d0d0cc21a4c685806f0e42313c6874039800633ac0a682c919ba0b2c65480291d0a3432001c0291a1a0ad401c8cdd039a012434f800310663e9c3228ccb0b220e04684872d00e31e34685400381e200e40148d0d056a000c41380ad01de02ac17f8303071e47146718d05139e01c41da838d00360dc460f400382de00a4686803919ba1a2432282731996000c7d483b5238902b665e814d015a0ee40748d04815b21440b782b5005200e40e680c51a1a053418b800d17822f148e280ad015e0fc43d487ad026617b20b7c0490d3e00e466e8027069e0d9c96d8591199503c60148d0d056a05340068d01077a03348e283d101e232f4074c02d19a1014e1c68416809300a46868049004e05b2024c78d0052343401382b5007207340628d0700a60124685806f0e42343c3f087c280a7337401f8689029a0c5c0068bc51a0210bc1de88f3229e208441388290a9e22b44288fd5238a0fc422480ad01e202bc3d487d70fe604d2024c03919ba341c0148d0d0d1200345e18049069e23cc8a788210a9e22b4684845b0c961e346858721055e343c0a186b9197a02ac18191c51a0a0ed41c682e31c4101263c68d071a1600e466e80291a1a009c484857d0e424b6c88b8d0e807300a40a682d50092341c4c18038809301240148d0d029a1a840298de903720a546858ce30e5a1c8417f8d091a1e4dcc65e4049805234340a68027001a12f401c8d070092408c151829504aa342c671854f0e420bfc6848d0f197a1f840ea4049897a00e46838053005234340a682d519521a8413286d5056a009c68083bd0ffe033466583730b224b94502866b06f100e60148d0d029a0b5465480a7004e1a1c01c87ef065a225c3f3857d115a408c1d391c48053053416b814d00520b34675402999ba1a64013814d05b232a401b80a70092340421783bd01d205bc66581b5064a12f438187d90da2341c0148260836b1fac3f38fa7115a194c139404999ba1a6401381b5009233746858683029a0b6465483090e0506d60a682d91952029c36886d91a1e06d4671878d1a16262c41088ad04c20c141da8fe51a0906d636c83011a1d012634c8f6311d6343c35983dc804f1ed43d2814d1a1a009c16a82c90d4232a467580a70daa0d4468381df00a6004c1b783731a021ffc66540279a1a1e346858bc7178633740da8ceb039a009c3d887b701661c843968d0f1a1212ec3058049076a0ef4680876b0eb6233a024c7a5001a0e0c1b38bbf0092332a0dacd0d17861ec45e387b7017e09a43c68d0b0e421cb46878d090dca0b1c15790750d72143c24290cb085e257a0a6ccf3063a0032037cd091a16341c23d85e8801b01bc67581f3036a343416882b3029a32a40378ceb036a34341688cdd03e633cc1c98d0f0e5634243c68d110d1a0da40068cbd029633420dac1f3036a33ca0f9c1f31a12058466841f380de33ac1668d0d0e461cb46878bcf1a1506d6392872f1a1e0e4c685414d80de33ac16581db059e33cc68682b3179e1c946874071876a0ee41de8d05068a3402037c221029a0e4c159806f1a2206d40f98ccb06d601c20f9c04f06da06920dac06f1a22053411083931a020d6c038c49312bd01be15a8221029a0e4c1598265178e2f0c350849304f20ac435c82ed03e61b640da88eb0e861d1468083bd019a0de445a820d12be01c403783590b7e162466542ed844233cc17782ed19790536687814d1a121c9c1e68d0a85df04fc668414d9a1e05341778cf2829b0ad40a6838e879b0f3414e83dd8602338a1e6c72b19e50ebe414882b099e1f541928ca905b234343d58fc087374dcc65e839319d60a7417f8ce287270e6c1c983af02ae33421d7c31d19e50e9e1de8d00873f116c0dc439b99e6) (ReplayFast.packedGroup 6 0x5fc0bd83a104aa0a144958223046900160f680c100c209f41408049055e02740d7804b01aa00141da80091c7a334c7288e4f1c161c841ae89331ca6257c413814310a2362c4fd83f100b213ac16586f114e23eb4005c3a9005d002604e81af0016002431b924113fe30da005c0c100c209f41408049013a012c06a83170a52002c00bc0eb0752034a005c1af0016390c7048e45085602a433e893310aa08044e5882b108206cc429838b0d85001604e81af000a00ec20b800980c209f41408049055e027410b81d1072e0e341cc85bf0af615d400b86ab001100ee060806104fa0a0402482af013a06bc02580d5042e38f46698e511c9e382c390867d1ca6050c6c589fb00b2013427582cb00762efc2618ddb117a0e540bd40c180c2012404e804b03da06bc1fb82f908420fdc089819f1e9a46e42d89079039a0e7402882df049a039c95880c112be0dd431690ca8227346c190410f9a360332054c9e101d501a623f80688097053403081d104fa0a0404e84e9015204d416f88830aea044c08786370d36085c0248151026612ac02582cd02a630042c6858f0efe246c3e18883100105462ba81af037a0cc42df895f0f06379c3a48f3d221904d6087806109d2027413e8c7d026a44540d74135826a05363da87c2826b13a463e814c821f018405484e90d36027410b804904b2054450e8c7d001e004469f810f27e204d20a8c28102a1054e3b880e682a31f0c34d86f707d904ce724895e82270184140827d00920b64159410f8db24cc2074c0b90036081c69f40a989d2116404ec06104fa01241408221056501c64ff8c6a80c30124099806102ae0584173811300a20b0c04e4061826602a402480e900c20bdc33382f10d2a122488b8335022613ac0e684db09ce096431c81af021e089c0a880bb0c6615ec0c2807082a3443c2dc832280c3014403080a9026605440d740e98152116c0308133015206bc12c81bd06620572030c1330152096431c81af0092011c0f1811304e2039c34f84890b1643bc6f48575039a136c07480bb11aa018411483b121160f3c03840e9808e01240548133035e078c073869f1bd2136c08990ef039a12242c58259066a15d40f1827103d2011c0de8639010e0eec11383c91fea142c07487451751053602481358eca04d204ec2e70d3602740654133826602a402492b112be051e44a87c2821f116c19a810f191904d63e0895e8267053409a804900a2044c09984eb039a0ae415e8023131205fc0548529087e054c0a3801312e6015c7fd8873111a480a0a3c9d1019a051c1f183df25fe21b4451898512e23bd44ac4153809204cc11082c28267053409a8051022602a4024845b01ae04ca0a6c05109ce16341784135815204d422d8051026a3e34089804904420b9c0a982b2826b26240288113026a02a402484eb09b60b0c11083350c6e073415d8269029a432c2d185af0bca4c6a0a6ce3b0cae257a09ac04900a2044c054813508b613ac0e68269058e1c7433186e705ee15d419a902702ea4cb401586331919035602482c301a904d60288113009204d427581591bd2127c125413580a2044c024813384420b9a089c69b0395040e6b98dbd023e3462078c3cb083503a634f84891bd21ddc00940a98f7a02a206ac2e70496013426f40a993a202a427484eb09ce136c2aa8049039a27fc38d81ed0c6a14a41ef80cd0c9e28bc2118c3507924ce2068c0bb016b018408a40afa0c22672054c0af00a2274405a869f06664f4c054895e816b02bc0288049016a378c4af40b580a21d92057c0af062e2744024843f1bd20bc433186670d361a7c2ba86210b9a3fcc0bf80b5039a07b41f483df12be03340cd8195057200ac068845f1282035437882b9128214a407481ab07fe03c40878deb04a63942078c0f104a608640d040f1857211fc86483c30cad03a655d88590bde034a06ac9db230e00ba068c221015d02d66f4869f05e23e34057815920f2117c5df85cd0f2616e488b8f64815f012416180cb0d361a54173824b009a02d45df844b015e054c156907512d9032e6f4804d13e502be0ab816105ce1a6c4f940ad880e26c2054c3e903d902961f4895881470c6c0f640a184ae00c2038c2590c72089c305404984ee0124037c9d112be0fa446f405385160a3420680e506f20e342a640498026077a01cc3df03d900d600c810280531e4c10f85be804f1354474400d8aa214f44c740038bba26a412b4001801a05340018d1100160b5c16482d51a1a33ac65486850f561b540148d01004e000401a80cb19961bcc45d87cf115a0a8c14a933f1a16338c1da828906fa3f4a014c7ab06b60ef41f880d1267d009e0a6800b05aa32a416b8d0d059233ac36a80031a221eac05383511a0e1a144e886d5030e12f41098fb90659002e0018d1119ba0da4346814d001a002c68687ab004e343c36987210e46342c684802919d60b2c654803704e620ac3ea86f3097a260c41f8f8d05020144800845a8053002c68680271a1e1c8c68487211a16000c68887ab19ba0da40a68317001a2f045e282b5039a031447d8d0711e6209c1d78851099612fc18383f1026a0f041df87f70bd9009e0018d11001634343d58cdd06d2053400680271a0a3ddc413885107e20ed40148ceb075e0ef42a48d011a120e6c02982ae80532f3c97982ae804f)) (q (ReplayFast.packedGroup 6 0x8437f806305ce00147d280710d261d344e882a7006606c2038c55500421bfc005807104860d2424e4071800a008437f86232292155422e806305ce0c5c0e68311204a002c31a82430762127419793510476346c07583f7246e03e40b8406384f6008202cc1b9094d00860108045800a01063e1808b002500ee0c4883c803b00741bd40218c9e0084019c45d001601dc03d8555000a12f44ff871b007600cc72b403b8fb61322010c0210aaa27fc8184027803a009a010c64b0c9e010437c845d0c6a002c01080ed09aa00ec02c82a5015a00443c680628077010437c800b08ba008407684d5063a13742aa803b008a1f84038404580160c74325864f0aaa11743118635015a004402280b500fa03641e491b9065e134c6d6403b8e021be4005845d01da135418e864b0c9e274437685550c6a14a414d80fd015a004402180b50fc227fc39b88c710f602bc1f483df12be033422188990d7a16ec5f389bb065e00ea07ec45d00160a6c37c80ed0fc215e2010c64b0c9e010437c87010c6a002c01085b10b5e16b4300860300b2044c14d82cd03de079c3f0866d06e215e41ec890480b30c741538c208043002c18e864f0aaa021c0488021054a0a9c06c825101a224bc1978d888043002c22e855500821c0437c864b0122021c18e89d10dda14a408982cd0cda1e244ff80210e6e02d4463887b015e0fa41ef895f019a1f2c94493512602041a010c0230042002c18e870113a21374376855508ba188c31a80050a521e4c4ff874f0e6e231c464887b11ce02bc1f483df12be033407e8059208203bc3ca93a90f5e185c11a411380160c7432785550fc203c64ff8e30808301043118005229240942aa800b0c9e02d49b1871b065e02d4078849c80831ef422e800b01e203b431180050a0212cc2ff9149204a3e942aa863513a2193c32584d5015a0104022829b039a02d43f0849d065e0d2411b8a0302ad03c615282a705cd03b600e801502390386360821481070f14066400b8016020c00980e1000a022e3b587548107002c22787c28103020c045401f891204d2005c22101c202040af86230dc60304005871b12ba43ec2008049028a0ab2005c08101c2057c31180c109c21a6c371863504a2002c95f9095020a05142d6846d00920b7403e82b30dbe432c1e9878d108d002e04080e102be030434d816d0c6a094400f800b02ce0adc17b85750df2012426a82dd017603c2005c0e1023627440af816d007203344ff80810182134c00f869b008e0bdc2ba84e10c4618d412886f90092002c16e82b921960f2426b8ef71cfe0d5c4af408182be0204070801f0c4605b427d84d309621c6c4ff933902c63b62040c0e102be05b408384fd190a044c31a81430c46251c16e80ed0c0e12c41e188610dfe1be413a808112bd044e0af80e1064e13f41688c8502da106c08383d907220cfc070862309f612d41938c850286252c371816d0c6a094432680f102260114015416d8492189a0b1c535068d04ce13b895e82371c0406040f181c212640b3864d0235007e070822104a2030437f81330ef6058c02480cf049a13c4270815f0c6a167412480f113fe134c0b6841b01da041c1e1857b0522007a078c15f0b3a092411081630092033c099877b13fe134c078816d9db23c8439981b91e4903b61e480ec82c706e404d85e8826703840b18623135205b40a184fb0c0e12c40498133090505b638d80e104420304270824d0092058c4d4859d0c46490437f86f904a211944e08109028a1f44102840d0d5a10ca0b1c0e1044203040b184651382042c02f85dd08a643ec102405f84ae017a0b1c22101c204cc04d85e900922fcc0674161809227a20afc7c30916004c380815d8ed604b20abc3df07d203344af82bb04e9054e15d80cc8267090c38c86ad0c821c7c09984fc82a3119438d414d8bba114c17041438be217fc27d406381ce0d8c021895f026a018c21a4135858a039a060c0c109f904ce02481cc822723a47f7816681ab0ae406640c398c631943938c6a81830124173400b803a011c00582f6815b23a408e40a98866106a053c259006102766ce811f1aa5018697a83b91d6a3acc3908eb680b31034061404b89e61884426400b89aa018a004c69b0d2a016a002c061000a283438d8061000a0a04004804b0c9e045c506845d0f7a2744056809d13a20f7c06689ff00b2346c7328e470de2002a04ec9db18d2060a02ccbb7065e1272025c061000a283438d80050c9e1bb40308005022e117402c8c6d009626c202cc061000a28344ce804b800a1ef434d805900c2001422e863518061c0c36d804b0c8e182a025c69b00c2001422e87030da232744e8804b059a0b6408b8a0d050209f4024809d05be029c5db80e90466082c261815f0699029e1ef80cd04160cbc6c78cb51b0e34ac6c18933014e3f5a04ec061000a117477989d100960b3408b8a0d18fa28740078011022a0fa41ef895f019a22641058293065e361202cc00500c2283432789ff0e3630d2025c04900c209f414082b2801300140308117141a085c13e81d1001100ee2698dbe801318d44ff871b14022edc19784d31b7e302c08389bf13490016030828104fa012421f809d000a07b40048259037a069c886817f074207d4017c051033616444af81a51bcd00260d3827d042e10fc4ba81eb0b52) (q (ReplayFast.packedGroup 6 0x19201fc00b268a11bc69f401f804203d4311801b25ce097c071801f0e3600b42588f8f0222245c37080410cea068200fc71b01ea008400d862304be0b5406d8037001612c400f8d3f209e48cc157401f81ea008406d80e31f1e0444237801f222e070a00fc0f500160084232854f1f1e16e42dd801b0c46097c165801f05360e8c0c48130803f03d40108f8f0b5a16ec08886230036097c2ec80db0dc2409c057817503e1006e07a863501c60084005801b0076189c00f8f8f268a119408885a70b7616e42d6854f015a00fc21e816d076e01ec04f403f84561b844a5401f8026008400d82cb05b20b544e8803700161c6c00f803f07be0d541a48064807f008400989d1001603ec4ff89671d0e3adc799834901561bbc1f48bdf04c1007e38d80f50076006c16582d901b6038c00f816d02c611fa01dc623004200fc005401f804200dc00989d1001600ec030401b8036007c16a80db006e002c05a82ae803703d431182d901b6038c010800b20b2006c330866f08da01e404c90950ca215ec35a858f04a5006e07a801b0af609c404c401b81ea004c010801b0132189c016819b02c5026631180e30042002c319803e803703d400582d920b218d40718021003603a47c28627005a1b843bd811d0026008407a862705960b644e880db01c600dc005877b212a19342a785b900c2070c260897b000e257c03d80a4803f03d431a82cb05b20b5406d80e3006e00840058267028201ac45f806920b234fc2bd82070c4e3e14016815b10ae1b843bd854f003e0184063809882b718d43308079058104be01b80210a1227d207ac0130f85029e01b8021041100fe129812e80770f7c1aa403780160c740ae8021001600fc0b2883d0aa2029c0de801313a2184401b815b0d7e065419881b9221a2fec0bf87ab007500fe005803f02ca00dc010815d0c46097c0cc925d049e1afc010800b063a102407a9165043a481440e899d018a2334890906a82cb004c4e883df006d05760ad803700262744010800b0f1a06e42a7819507be074403d908482b7002c18e82a50026002c0dc854f02ba0a9c4e8803700423b2473483df02b6073c3c683b31dd221144118f7682b7008400581b90a9e0494152815d12be1e34250815a826f008402482d109f900de01b800b007f153c0dc4037806e00fc16582d9062e031435f802100161e340b28eb50e7623443fc829d1d360bfc09b41658026274401087ab1d72004c010829d1d3e0bfc17e8dcd1e4600b40b2415d8042057473a83690f1a3c3a0aec0210f1a0ca201fc03f00160c740108ec902670d840ae403f92be09dc01b86bf001604cc0b9824b063a1bb44af889b0026274401084bd18c639a47648edb0e761a3c479803f229e232441388291eda21447ea83130892108c30b85c31da6079c32e417380262744010800b03b60c7477287ab02bb1e347744133806e257c44d8021001613cc27180cf063a318c0f940378d7e004c010800b02ba1bb44e881730316257c44d813305ba075c18e8c631ac21cec01b88c91eda075476d84f109c207ce0f9878d06ed07560108ec9097a1a3c479914f104e20a44288fd50626112421186170b863b4c022865c831705cc0ae80210016062c0eb82d100920c9c1528143190a01dc11c91eb0462096431a862312961e2c32681d504d5075e010800b063a39a20c5c02100160c742484173804205840b9878d067105ce0ae895f0f161e34138818b0df2015a0afc021097a39a46d08eda82bb0084060800b09fa01240e681530d2a22cc7c5815f002627440dc86c702e2257c03681730f562f82009c021002618ac38081d705d6057427f420d93520b920ebc0130ed6008438080c101b618ac00982770ea503363c68fd9026901be3c68bdd02690086107820d08ba155431a8021019a274427780e301b6001400585d7063a27fc38d821105960b540378271082a1dbc2eb86350c9e1e343c48213055e05046e28349065e0f7c0eb421385360c3c05642119dde31ac3d58ef10f1a1e240568480841f0334037820d0c9e008410685d901c6036c26c81b704e200aa106c7c3019b004c13b802105d613bc27680db0ed61d4a029c053019907fe1da81fe841726dc06641fd905a03320fcc3b505a507ce86580cc83df1f2c06641e984b603320f3c3c70199075e4bf80cc83ab41040664199876a06620e8c3b503f9031e06380cc83971e9c06641a983520332072c0e50199070e0eb80cc804b009406641b58bca03320d9c3b50641026604c80cc8363153406641ab8f0a03320d2c3e70199068613180cc833f4eb4066419b876a24120cac3b507c5063686280cc83171e7c0664189876a0fe20c3c3b520f9061646080cc82f70ed47fd41799a4203320b8c443019905be9a880cc82db43240664163a51203320afcbff0199055e62280cc828b2f9c066411b881a0332089d1d3019903f681780cc81f3408406640ed87a6033206cc7a1019902be1da82108117083c066407d8416033203bc3d7019901c61ec80cc80c70cec066404587860332020c3b5083500ce20980cc8043008437f80450042001437f803300c602ec16489650042002c00286ff006601c44da83110f1e1e247f781150aaa0102031c6ff02f1011613d81cc806700cc32780448067008400280630dfe1b2c352803300e31dd400940338f86) (ReplayFast.packedGroup 6 0x2bc04a85dd01562704002850900b1025605d81a70aa200c400280af016a1f0c05c9221012a0a8409a876b12be068c95840bb863e069c2a88031000a38a405780b50f8602e40e08075014e151c2668e2f0dfa1ed437b866c817302bc05c40338bbe1e0c0e4831f00fa00cc0d5911b0f0e029414d829d0362337c7b0869f0816108c10140a58b363b22017c92513a100a635f873508c622c2010c0510092008401780a4803f177c0dc8509221a02e410285e90b7216b400f8028817302ac00289c111d9001e00380ca816b001c1cf40af800e116a056c0070acd02ae00384588153001c5df40a7800e03ca052c00705e1027e003849a8133001c0ef4089800e0222049c00704b901ee003884280f3001c4f94077800e0602039c007083101c600384c480db001c2394069800e25a2033c007057d0196003895080c3001c0c6405b800e19fa023c0070955010e003936e807f001c888403b800e3bca01bc007193900b60038e76804f001c9114021800e438200fc0070fb1007600387028037001c2a480f2802718043018076801b114c02f400ba1ce001e009800d000e1f0c010801f212a11b43bd92bf096218dc00d86232682097c27d86ff0df200fc0248023017202ec0d280a903f2009a003c00d005a00840058007176e03d4311825e800f004c3e180210016007c07d8073063a006c01b84bd0c46097c003805b065e012469a8db11b8e365c1668683042a1f92006c02d003e006c01b80210016018400686350c46189c32680430ef608142d681c5003a073445980bf022a03ec03289ff1ab2348a00ec02d003e003401d80210c4e0184021877b008e00dc32682050b5a16e42dd85e90256188c31a801b00161384305801d046227fc07d90091a45011e00989d1003e0084005807d045203ec0c8401d804200ec313864d006e002c304823f003a14c43a287928087008400f800d0076189c00d800b0a9e010c9a092bf212a1bfc37c8229046216b4236894b008e0edc0c3807b004e0fec4ac404782c603b2021c00b0a9e007c01089ff1a4601ec075402d803e011c0068047003e188c016806700d100b60238061005a008401d801b00161e243c187810efe039c1b182710a62010c4af81cd1f1606b41bb817b01a20354457857e805b18d4023806100da0a6c00d80370042175c3c98071001e27b4474802d028501c6036801f001627fc03880790a7a132203cc01b006e00847988e871af63a74179898a80e3006c01b8021001612f42a7811d1e623a1c6bd90d50d8208541668eb680db002c18e8013003e006c01b80210182094406182dd0dfe1be44da800d09aa188c313864d11d201a406880fb13fe3b9a034c01b0042002c258877b04de13ec22b811c80c3002c18e801313a2007c00d80210092058409b832704ee32140a1895f032a00341f480770076252c4e3834907ee2454313404780160c7400d80210a12153c07a92e703c6011c0b08277164a3b241af895e808f007c009850901ea0084311825f00b64b9c0f1827103c2177c4da800b0a9e0c7401b80f701ce257c1ba87470a62011c06182c10555011e28480f50042188c12f805b25ce0a6c023405b803e006c9a08060808f078c07380210016153c07b895f06ea1d1c1388013003e26d400d8037097a1bfc37c8531059a15e426a8f4b08da2edc1978dc71b2e36940708d34805b0084005804900da0d4a00fc01f01e9001e00d80370042002c27e8c8509f60f5450b86070242047c0ff847d000e0b34038401f8e36188c00d802109624d0427d86ff0092007c02380790ca2016c0498101005a01a2049c021003610049a0406980b6188c010801b096213ec9a086ff003e011c03c806700921be4005851d14921c5c0d9866f0d6a009c034812f180200ea02dc62300364d0400f8021096213ec02386ff00f2016c28e86510092490401b8093005a257415540938c46008400d84b109f64d0437f804700f2194403386f90016058c26a806901aa009460086011e9600ea034c1231a7d016e0108400803f008400d8623096213ec0248037003e1ae408886e3055a00b400d9341006e008431184b109f6012400f86b900d2002c2a78093055a0b3437184c100b6001c269807b048a03aa049c6230042007c371801b096213ec024811126820404524802d0366016a034c037004226a4234405b8042006c31184b109f6012401b800b031e009c28e89a90409009e00d80370042002c25e854f1e3a35c475780e11cf9007e00d93410df21c5a00dc0370042002c00d801f063a009c23e8049019e4bcc156402781ea002c18e8623003e1c3400d80db01c6031401b802100ea009c2a7871b0276019c3fd811d11a6097c39b8d3f09a64f440888f8f014e1b8402081a0804f03d4311801f006e00844d4802700920b6c1c2832709064164049402781ea26a400f801b01b6038c01b8021001624c402d813d0a3a083440981fb09aa009a02dc01f00420542013c63700d202f43ee401f803e008400d803700b613d4005831d08fa030c00989b50df20b6c37f80e3001a189c3268027023a1dec09e80fb02bd0036010800b024e04943bd800c803f004c3e18021003600dc02d84f500160c7423e84f704be413c9a280fb065e36c200dc01f004203d4311801b04be0b6406d8061007e4252030c0370042002c5db832f01f6)))) (q (q (ReplayFast.packedGroup 6 0x1ba00ac0a703da009c3d2803f006e004c2a089a90a5200d4034801501360aa40ec804305c203740e280531539009e05381ed007e1e9401a831b005a1a7403880270dba269c02284c713fe359a022c1ed009200d418d89ff1dc100fe0f680a7006a0c6c378803f05ce359402484c71dbd00fe0f680a700261504378831b006a38bc0228529029e04fc11e89f108ee012401f4045814e07b401a86f106363b342118ed707d2257c0098e2f0c92319c1ef863500c209dc125404380f21a44159403f92623d8a00fc0a703da1bc4009803f0002092400f871b13fe399201fc1ed0f4a00ec00980010492007c38f803f13fe391a01fc1ed0f4a004c0008249003e00ec38f803513fe07b42148e30806b07b40008220806700040f6402f88a64412012c901014d008e2a08030804317742848205000a129a00fc10b003e181c225929503a5007e225810b0b56074a00ec0ad0061004600881bd006900664e08a0d0419005600082210002026c15940138f4a1f0a007c7b500f500060008341014e152400980010f4a249413b8021004a005400c86630cd219c400e842107be03b4072820b0c0e022c37581ef05b2007c007843700aa34fc50a8005031d007e00989250f4a09dc00a8001014e1524012801d00320f7c33486630ce20394105808b03de176401181bf03e205fc07f81f703ea2724634914b099220649c9801e8047046c105401d8bb206f41229385036e136449780470056043401940198f4a249413b8015004a008400980a70a9200042ec8019003a0b6401f869901be06b4011802b005e09146008047006727fc72e402f8046004c4928019003a1a643b28001276609dc1bb869b0f4a010c3308015014e17642108a1507c20a4c157850903c6392c0fa4023924a09dc0098019003a1a641bb869b0f4a010c00085d9010e06dc5008421142a193c101401d8f4a249413b80150026029c37880010bb20f7c00e81cd01aa07bc5008421004634fc03586cb055d008e0818a15020e1e0c34b401d924a004c05383df004a1bc400085d9005e02dc058816f0066149c2dc897a80331e944928277002a009401080a70de2004c000801d07be008c165802f0032004405881fd050605bc019c9ff065e374a017c3df0f4a249413b80150042004c00081ef0152280493c81970c9e0552011c9250026029c3d2801d07be055c13b80150de200042ec81cd01aa07bc5008421004600ac69f8437008a040a011c4d5036a05c41478a1a802b199c011801504d219d4054801d03990096012866f1239009605386f10f4a008488b802707be0c7c38684271192268400989250a920004012802f06861ab4797864f1cc100be88b82770de2152433481530eba0314218874f01be02a404580b102de082a012c8e710ee268488b82770de2152431a86bf158600bc33480d90eba0314218874f01be072c1918577015216f405980b1004a1924216402f868605f435c874f055e2754284844103e9008649282770026029c37887a50a92000418f8021002e24c462991170039005e00b8ee6804309dc01086bf05ea0acc561809f18be07d2010c2770de21e9439d88c91eda00843a784b700f500864ff876501be4ecc0bf81f50c2a142400fca0d0125004e00980ea80371a6c60180270ec1004e00986bf003600cc4e8801f07be00bc069817900422724443811908e100be18f800113a20f7c13b80a700ce09c42eb83a90bce315401d82d90eba1fb41ff8c69139248dc26482e9141a3bfc11881a8804342fc0f481f4803f00cc01740178c9e38c2009c03300360c7c00980670e75004e01989d1124a23247b68013006627440758021039607a43b881f48027000401989d10036008418f892500ce1cec469885d002e10ac1fb8163002603e4089806302a6015c00f4013800200cc18f801b00ce1cec469885d002e10ac01083f718aa179c01f84d3002601f431a85e700b61b2c00f40338f7a0002010c00107be0d0200fcba11c85000602c81af0bbe02ac02c81af04b206f431c81a70aa20c7c00f807503e20084019895f270a0c6402e80730846102c000407384ee0abc4418e91114a2334101823100e61ce439b93b10dda1f0c38d876b025a195c91989ce80e71c34057405d80ea01640d78259037a00cc4af8319270a09dc31c801f03e200840d38e91114a2334455885d0b8e02ac0e78551063e1afc06487390dda3a0c039842300ba025432f82e680bb1c343638e911146227c31c8551053a01746268e9719ca08c43c58271013a16fc4be80a90032253a02ec70d12be09dc2e385510c5e0174118809104fe02be4be89fe8123171c2a8862f07120e1c1bf8d03061a370c602918c80bb345463a8f191cfa11e42d0805c80e70c7c2158ec9053a0c2c74a403380b206bc12c81bd0c72007c03a81f10042069c74888ab10ba171c0558551063e00cc35f80c90dda024421583f707b605b40538073038d0246099829d0546286c194403380b206bc0558075034e154466f8259037a18e400f81f10042102c1ed83e9074a2b2401989d12442091a03ac1a700b206bc12c81bd0c72007c74888ab0ff602ac2a8831f00ea021c0f18091027209c407782271f120fdc42d80af12be0d7c07b82a11bd902be13b8146815701640d78259037a18e4057801e812b09dc9c280a905cd01660d385510062) (ReplayFast.packedGroup 5 0x12413b922112be068c0518ec906be37b2009c2210026003c0018241000e27441598089029e023491082e70f6a04d2009c1ed014e001c35f800f000600242a082210c6e1e443c6878b0146318c7748ec9014a0d84117895f0b7e1d9413b846302fe39a439a868d0809000e003800f0012274400189af14122734005892b014e14fc3a7912d02fe004c3b2895e8027064c053400b800e2744314901312be48843b490030092379c028800b127d003e05380230011000e01a80070682000c0198009813611d2001c0a70a8200c400380a703da00cc00180d704361504050806d264e03744e8813f001e004c1678277009200f44af801724421e347ff886f005600240bb83db033d004e159878d000e092c4e8812d179e148a007c007014e01b499389d10a8218dc16d86fd0dee002c3d987b50f720acc15493bd08c2039c358817f03ca021426a80570052178c20782fb067a2ca2001c007014e00cc10d825100060b9c16e89d1001a004c52480150a82003c050809705660aa413686b3030a0d9200ac033043600344e0805f03720082009c2e702d2059c12b81e3001e039a001c007000602644e84003814e00cc10d80030046001c4e8801302d5000e00389d10f7a000c10d82570066025c10d825704a200cc11c81050212002613c802b03764432001c007014e07b41288033043618dc02789d1002a000c2a0800d04ae078c0ee81e5007a08e40828109005615ec0bb801705321abc21d90b508420d940838008802f07b423e84290815003600383408007001c00a89d10066086c00184b90f7a003200ac007014e2744019821b02d600c42a08013801a26a45d94009814e3c6478f84cd1ae1001e0f6800103da0f7c05381ed006a002418d8013002e112c715864d0c92282400a80071db611041f4895f04ee029400f81f5020e0eb40ce80cd217d005e05381ed0f4a1bc401a801306360024629803b0e3e27fc00b4015814e07b41f4895f0de200d4009831b0012314c08b80a51c5609dc0f68013006a002418d81170c92318c3d2803b000e18d400c871f00c23b9c16e8ea9027e0c1c6d84007814e07b400480350636004c31a86f10f4a01240028ee507be0fa434d895f00f2001c02683371352029402580428013029c0f680350636004c31a801f0f4a14a42a0852f135200fc01d8037004e00b401c801b13261c7c20183e912be0054004807901ca013409f8337009610e4021c065010648d200ac0390029006e05380270f4a00fc2a085290036004a016c0a7004e1e9401f80130a8214a4016801b80360062016c1ed0f4a00d401d831b0e3e03c200cc9a9138212e400c814d011e)) (q (ReplayFast.packedGroup 4 0x52c4ff871b002a3b9a004c00b0066002412b8221008200a2004c00b04ae004405180088023001c3b581ca801300cc00880310016000c003895f0012001491081a300321ed49a14019800a39147128e3f003205646a2401581fa0d1c0778036802314a400080768017073c001c0eb0006003400589c9006609040de81450216007c03b801c801700840058033048200544888011122200cc0114015800e06f40198241002a000400d9155000a48841168023810200aa00ac0150066090400e401b803605fc019809703d5002e01089cd001624ac00d802302fe1d3c3b2802b801e257a00fc033003d008601989c9003f1774120802e800700ac0068003040200e40c140038006028c019821b012e088401d834b131e007c3898021110a1afc41c8315050e0ac201dc039099100ae019800d00020894294800501d6001c91080030146177c019821b012e069c01581f51592006c4af817f0251001e00389d08073029c25781ec806f1c3c053403583da241c053402d8a56029a015c85b03d900a621281ec804f185405340238a7e029a010cc2b014d007e1fe80a6803744b40534019899a029a00bc60f014d00562a080a680271514053400f87b607b2004c3ab03d9000e20181ec800307b40008007014e003c00182410012150411089d10026) (q (ReplayFast.packedGroup 2 0x34a000c007002200240e48751001e000400292210056002c003803304421dac13b87c510c21d8c14f400f800e0044051800f0026257c0bf876b0ec9004e00881a7001e257c4ff8003000e1dac01288a11eda172400b801300fe1afc85f8f61038200b401382348023002408780fd034e004c019810b0292) (ReplayFast.packedGroup 0 0x1a069c0018001006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32977 : (runProg 6 (evenMask 217) (s32977,get4 s32977 0) p32977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h56 h63 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z631 45),(R Z4960 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,(R Z6132 u92 92),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z7284,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3684,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z926,(R (R (R Z5164 u63 63) u78 78) u127 127),Z926,Z926⟩,⟨Z1853,Z6624,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z7466,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4142 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),(R (R (R Z5498 u22 22) u63 63) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1994,(R Z6829 u92 92),Z1994,Z1994⟩,⟨Z2780,(R Z7745 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z471,(R (R Z4708 u63 63) u127 127),Z471,Z471⟩,⟨Z1364,Z5763,Z1364,Z1364⟩,⟨Z2176,Z7031,Z2176,Z2176⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z5014,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R Z6246 u16 16),Z1625,Z1625⟩,⟨(R u109 Z2356 109),(R Z7329 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u84 Z1027 84),(R Z5217 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1884,(R Z6715 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2557 113),Z7557,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z4212,Z356,Z356⟩,⟨(R u84 Z1238 84),(R (R Z5624 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2044,Z6870,Z2044,Z2044⟩,⟨(R u56 Z2841 56),Z7805,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4803 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5827 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),Z7091,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z808,(R Z5067 u78 78),Z808,Z808⟩,⟨Z1742,(R Z6312 u92 92),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7356 u16 16) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1089 u87 87),Z5270,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1950,Z6742,Z1950,Z1950⟩,⟨(R u56 Z2640 56),(R Z7633 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z382,Z4480,Z382,Z382⟩,⟨Z1293,Z5666,Z1293,Z1293⟩,⟨(R u56 Z2061 56),(R Z6918 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u49 Z2911 49)⟩,⟨⟨(R u107 Z548 107),(R (R Z4867 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1475 30),(R Z5989 u92 92),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2243 43),Z7150,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5130 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z6464,Z1782,Z1782⟩,⟨(R u113 Z2506 113),(R Z7388 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1144,(R Z5448 u22 22),Z1144,Z1144⟩,⟨Z1975,Z6793,Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z7670,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z399,Z4584,Z399,Z399⟩,⟨(R u30 Z1320 30),Z5712,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2088,Z6976,Z2088,Z2088⟩,Z2978⟩,⟨⟨Z596,(R Z4908 u78 78),Z596,Z596⟩,⟨(R u30 Z1525 30),Z6048,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2299 45),Z7191,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z659 109),Z4981,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1586 23),Z6156,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2327 109),(R (R Z7297 u16 16) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3708,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z960 u20 20),(R Z5172 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1862,Z6661,Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z7477,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z333,(R Z4150 u78 78),Z333,Z333⟩,⟨(R u23 Z1165 23),Z5592,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2018,(R Z6842 u92 92),Z2018,Z2018⟩,⟨(R Z2784 u120 120),(R Z7754 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4732 u63 63) u127 127),Z478,Z478⟩,⟨Z1369,(R (R Z5773 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2197,(R Z7056 u16 16),Z2197,Z2197⟩,(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z752,Z5022,Z752,Z752⟩,⟨(R u30 Z1636 30),(R (R Z6256 u16 16) u92 92),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2361 109),(R Z7336 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5237,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1888,(R Z6721 u92 92),Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z7572,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,(R (R Z4252 u63 63) u127 127),Z363,Z363⟩,⟨(R (R Z1251 u87 87) u120 120),Z5638,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2049,Z6878,Z2049,Z2049⟩,⟨(R u56 Z2847 56),Z7815,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4811 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1419,(R (R Z5842 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2229 107),Z7104,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z812,(R (R Z5094 u22 22) u78 78),Z812,Z812⟩,⟨Z1756,Z6356,Z1756,Z1756⟩,⟨(R u128 Z2477 128),(R (R Z7360 u16 16) u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z258,Z3827,Z258,Z258⟩,⟨Z1122,Z5283,Z1122,Z1122⟩,⟨Z1959,Z6752,Z1959,Z1959⟩,⟨(R u124 Z2668 124),(R Z7646 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z387,(R (R Z4512 u63 63) u127 127),Z387,Z387⟩,⟨Z1304,(R (R Z5679 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u56 Z2065 56),(R Z6926 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z557 107),(R (R Z4875 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1506,Z6000,Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z7159,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z6480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z7428,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨(R u23 Z1149 23),(R Z5462 u22 22),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1981,Z6806,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7676,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z403,(R (R Z4588 u63 63) u127 127),Z403,Z403⟩,⟨(R u30 Z1325 30),(R (R Z5731 u63 63) u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2098 u120 120),Z6980,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u124 Z2984 124)⟩,⟨⟨Z609,(R Z4913 u78 78),Z609,Z609⟩,⟨(R u30 Z1532 30),Z6070,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2310 45),Z7227,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),(R (R Z4990 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1604,(R Z6172 u16 16),Z1604,Z1604⟩,⟨(R u45 Z2332 45),(R Z7307 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3716,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z982,(R Z5181 u78 78),Z982,Z982⟩,⟨Z1874,Z6676,Z1874,Z1874⟩,⟨(R u113 Z2549 113),Z7508,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4170 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1169 23),Z5606,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2026,(R Z6846 u92 92),Z2026,Z2026⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7759 u92 92),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z488,(R Z4760 u78 78),Z488,Z488⟩,⟨Z1399,(R (R Z5782 u63 63) u127 127),Z1399,Z1399⟩,⟨Z2201,(R Z7064 u16 16),Z2201,Z2201⟩,(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,(R (R Z5041 u63 63) u127 127),Z758,Z758⟩,⟨(R u128 Z1661 128),(R Z6274 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7340 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5248,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u109 Z1918 109),Z6727,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z7609,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z4430,Z372,Z372⟩,⟨Z1279,(R (R Z5646 u63 63) u127 127),Z1279,Z1279⟩,⟨Z2053,Z6889,Z2053,Z2053⟩,⟨(R u56 Z2856 56),Z7834,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4839,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1436 u60 60),(R (R Z5856 u63 63) u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2234 107),Z7112,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z823,(R Z5116 u78 78),Z823,Z823⟩,⟨Z1771,(R Z6412 u92 92),Z1771,Z1771⟩,⟨Z2483,(R Z7373 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z269,Z3831,Z269,Z269⟩,⟨Z1128,Z5301,Z1128,Z1128⟩,⟨Z1964,(R (R Z6769 u16 16) u92 92),Z1964,Z1964⟩,⟨Z2681,(R Z7650 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z391,Z4546,Z391,Z391⟩,⟨(R u30 Z1308 30),(R (R Z5697 u63 63) u127 127),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u56 Z2069 56),Z6934,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2956⟩,⟨⟨Z579,(R (R Z4882 u63 63) u127 127),Z579,Z579⟩,⟨(R Z1513 u94 94),Z6008,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7164,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5146 u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1830 107),(R Z6560 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),Z7442,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4050 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1153 23),(R Z5476 u22 22),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1986,Z6815,Z1986,Z1986⟩,⟨(R u56 Z2748 56),Z7685,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z429,(R (R Z4648 u63 63) u127 127),Z429,Z429⟩,⟨Z1343,Z5745,Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7010,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4920 u63 63) u78 78) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 (R Z1541 u22 22) 30),Z6092,(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u109 Z2314 109),Z7234,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z5006,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1621 u127 127),(R Z6236 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2336 45),(R Z7320 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z185,Z3737,Z185,Z185⟩,⟨(R u84 Z1019 84),(R (R (R Z5192 u63 63) u78 78) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1878,Z6692,Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z7543,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4185 u63 63) u78 78) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1209 23),Z5611,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2035,Z6859,Z2035,Z2035⟩,⟨(R (R Z2836 u87 87) u120 120),Z7797,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z500,Z4774,Z500,Z500⟩,⟨Z1404,(R (R Z5810 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2205,Z7079,Z2205,Z2205⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z773,(R (R Z5050 u63 63) u127 127),Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6296,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7347 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨(R u109 Z1931 109),Z6735,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z7621,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4468 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1286,(R (R Z5662 u63 63) u127 127),Z1286,Z1286⟩,⟨(R u56 Z2057 56),Z6897,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u43 Z531 43),Z4859,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1468 30),(R Z5966 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2238 107),(R Z7134 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z827 u78 78),(R Z5125 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1778,Z6440,Z1778,Z1778⟩,⟨(R u49 Z2499 49),(R Z7383 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3845,Z277,Z277⟩,⟨Z1137,(R Z5435 u22 22),Z1137,Z1137⟩,⟨Z1969,(R Z6776 u16 16),Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,(R (R Z4551 u63 63) u127 127),Z395,Z395⟩,⟨(R u30 Z1313 30),Z5708,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2080,Z6965,Z2080,Z2080⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z590 u16 16),(R (R Z4897 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1517 u94 94),Z6036,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2275 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3328⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨(R u84 Z921 84),(R Z5152 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1841,Z6608,Z1841,Z1841⟩,⟨(R u113 Z2519 113),(R Z7450 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4082,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1157 23),(R Z5489 u22 22),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1990,Z6823,Z1990,Z1990⟩,⟨Z2770,Z7723,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4690 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5754,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7023,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2992⟩,⟨⟨(R u45 Z622 45),Z4927,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1573,Z6112,Z1573,Z1573⟩,⟨(R u109 Z2319 109),(R Z7251 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 Z633 45),(R Z4961 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1580 23),Z6140,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2324 109),Z7287,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3686,Z172,Z172⟩,⟨Z927,(R Z5165 u78 78),Z927,Z927⟩,⟨Z1856,Z6630,Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z7468,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z328,(R Z4144 u78 78),Z328,Z328⟩,⟨(R u23 Z1162 23),(R Z5501 u22 22),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1995,Z6833,Z1995,Z1995⟩,⟨(R Z2781 u120 120),(R Z7746 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z472,(R (R Z4729 u63 63) u127 127),Z472,Z472⟩,⟨Z1365,Z5766,Z1365,Z1365⟩,⟨Z2177,(R Z7053 u16 16),Z2177,Z2177⟩,(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),Z5015,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1626 30),(R Z6248 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2357 109),(R Z7332 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1028 84),(R Z5220 u22 22),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1885,Z6717,Z1885,Z1885⟩,⟨(R u113 Z2558 113),Z7558,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z4216,Z357,Z357⟩,⟨(R u84 Z1239 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2046,Z6871,Z2046,Z2046⟩,⟨(R u56 Z2843 56),Z7806,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4804 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1411 u92 92),Z5830,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2226 107),Z7095,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3153 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z809,(R Z5068 u78 78),Z809,Z809⟩,⟨Z1749,Z6320,Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7357 u16 16) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3817,Z244,Z244⟩,⟨(R Z1090 u87 87),Z5271,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1953,Z6743,Z1953,Z1953⟩,⟨(R (R Z2652 u20 20) u60 60),Z7638,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z383,Z4492,Z383,Z383⟩,⟨Z1299,Z5667,Z1299,Z1299⟩,⟨Z2062,(R Z6920 u16 16),Z2062,Z2062⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z551 107),Z4868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z5990 u92 92),Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z7152,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5131 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z6470,Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R Z7389 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R Z1145 u94 94),(R (R (R Z5453 u22 22) u63 63) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1976,(R Z6796 u92 92),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z7673,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z400,(R (R Z4585 u63 63) u127 127),Z400,Z400⟩,⟨Z1321,Z5715,Z1321,Z1321⟩,⟨Z2090,Z6977,Z2090,Z2090⟩,Z2979⟩,⟨⟨Z602,(R Z4909 u78 78),Z602,Z602⟩,⟨(R u30 Z1526 30),Z6052,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2300 45),(R Z7192 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 Z660 109),Z4985,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1589 23),Z6158,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2328 109),(R Z7299 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨(R u84 Z970 84),(R Z5173 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1864,Z6662,Z1864,Z1864⟩,⟨(R u49 Z2530 49),Z7484,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,(R Z4156 u78 78),Z335,Z335⟩,⟨(R u23 Z1166 23),(R (R Z5597 u63 63) u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2020,(R Z6843 u92 92),Z2020,Z2020⟩,⟨(R Z2786 u120 120),(R Z7755 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z480,(R Z4733 u78 78),Z480,Z480⟩,⟨Z1385,Z5777,Z1385,Z1385⟩,⟨Z2198,(R Z7060 u16 16),Z2198,Z2198⟩,(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z753,Z5024,Z753,Z753⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6264 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),(R Z7337 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5241,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1889,Z6723,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7573,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,(R Z4350 u22 22),Z365,Z365⟩,⟨Z1275,Z5641,Z1275,Z1275⟩,⟨Z2050,(R Z6885 u16 16),Z2050,Z2050⟩,⟨(R u56 Z2850 56),Z7819,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,(R (R (R Z4812 u22 22) u63 63) u127 127),Z512,Z512⟩,⟨Z1425,(R (R Z5846 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u107 Z2230 107),(R Z7108 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z820,(R (R Z5097 u22 22) u78 78),Z820,Z820⟩,⟨Z1768,Z6372,Z1768,Z1768⟩,⟨(R u128 Z2478 128),(R Z7370 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z260,Z3828,Z260,Z260⟩,⟨Z1124,(R (R Z5284 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1960,(R Z6754 u92 92),Z1960,Z1960⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7647 u92 92),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z388,Z4514,Z388,Z388⟩,⟨Z1305,(R (R Z5686 u63 63) u127 127),Z1305,Z1305⟩,⟨(R u56 Z2066 56),(R Z6927 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z558 107),Z4876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1507,Z6005,Z1507,Z1507⟩,⟨(R u43 Z2251 43),Z7160,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z6482,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z7431,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1150 23),(R (R (R Z5463 u22 22) u63 63) u127 127),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1982,(R Z6808 u92 92),Z1982,Z1982⟩,⟨Z2731,Z7678,Z2731,Z2731⟩⟩,⟨⟨Z405,Z4600,Z405,Z405⟩,⟨(R u30 Z1326 30),(R (R Z5737 u63 63) u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R Z2099 u120 120),(R Z6994 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z612 u92 92),(R Z4914 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u30 Z1535 30),Z6072,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2311 45),(R Z7228 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z679 30),Z4992,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1610,Z6174,Z1610,Z1610⟩,⟨(R u45 Z2333 45),(R Z7308 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3719,Z182,Z182⟩,⟨(R Z988 u87 87),(R (R (R Z5182 u63 63) u78 78) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z6678,Z1875,Z1875⟩,⟨(R u113 Z2550 113),Z7509,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z348,(R Z4172 u78 78),Z348,Z348⟩,⟨(R u23 Z1172 23),(R (R Z5607 u63 63) u127 127),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2028,Z6856,Z2028,Z2028⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7760 u92 92),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z489,(R Z4761 u78 78),Z489,Z489⟩,⟨Z1400,(R (R Z5788 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2202,(R Z7065 u16 16),Z2202,Z2202⟩,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z764,Z5045,Z764,Z764⟩,⟨(R u128 Z1671 128),(R Z6278 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7341 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z5257 u63 63) u127 127),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u109 Z1924 109),Z6728,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z7618,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4465 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1281,(R (R Z5652 u63 63) u127 127),Z1281,Z1281⟩,⟨Z2054,Z6893,Z2054,Z2054⟩,⟨(R u56 Z2859 56),Z7837,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4848 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5862 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u107 Z2235 107),Z7113,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z824 u78 78),(R Z5117 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1772,Z6420,Z1772,Z1772⟩,⟨(R u49 Z2491 49),(R Z7374 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3832,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1131,(R (R Z5302 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1965,(R Z6771 u16 16),Z1965,Z1965⟩,⟨(R u49 Z2682 49),Z7661,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z4548,Z392,Z392⟩,⟨Z1309,Z5700,Z1309,Z1309⟩,⟨Z2076,Z6953,Z2076,Z2076⟩,Z2965⟩,⟨⟨(R Z586 u16 16),Z4884,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1514 u94 94),Z6016,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2272 107),Z7167,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3324⟩⟩,⟨⟨⟨Z139,Z3660,Z139,Z139⟩,⟨(R Z907 u20 20),(R (R (R Z5147 u63 63) u78 78) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1833,(R Z6564 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R Z7445 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4052 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1154 23),(R Z5479 u22 22),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1987,(R Z6819 u92 92),Z1987,Z1987⟩,⟨(R Z2759 u22 22),(R Z7694 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4669 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5746 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7012,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2989⟩,⟨⟨(R Z616 u92 92),(R Z4922 u22 22),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u30 (R Z1544 u22 22) 30),Z6096,(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u109 Z2315 109),Z7235,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z5010,Z724,Z724⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6238 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),(R Z7321 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3738,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1021 84),(R Z5209 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1879,Z6696,Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z7553,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4186 u63 63) u78 78) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5612,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2038,Z6863,Z2038,Z2038⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7798,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z501,Z4782,Z501,Z501⟩,⟨(R Z1407 u92 92),(R (R Z5816 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2212 43),Z7083,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z774,(R (R Z5056 u63 63) u127 127),Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6300,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,(R Z7351 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,Z5263,Z1077,Z1077⟩,⟨Z1939,Z6736,Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z7623,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4472,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1287,Z5663,Z1287,Z1287⟩,⟨Z2058,Z6898,Z2058,Z2058⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u107 Z542 107),Z4860,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1470 30),Z5976,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2239 107),Z7146,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z829 u78 78),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1779,Z6452,Z1779,Z1779⟩,⟨(R u49 Z2502 49),(R Z7384 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z283,Z3847,Z283,Z283⟩,⟨Z1140,(R Z5438 u22 22),Z1140,Z1140⟩,⟨Z1970,(R Z6777 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2712 113),Z7667,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z396,(R (R Z4552 u63 63) u127 127),Z396,Z396⟩,⟨(R u30 Z1314 30),Z5709,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2082,Z6966,Z2082,Z2082⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z591 u16 16),(R (R Z4903 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1520 30),(R Z6038 u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7180 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3337⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨(R u84 Z922 84),(R Z5155 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1849,Z6612,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z7451 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4118 u63 63) u127 127),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1158 23),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1991,Z6824,Z1991,Z1991⟩,⟨Z2777,Z7724,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4692 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5755,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7024,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2997⟩,⟨⟨(R u45 Z625 45),(R (R Z4936 u63 63) u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u23 Z1574 23),Z6116,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2320 109),(R Z7255 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 Z634 45),(R (R (R Z4965 u22 22) u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1583 23),Z6145,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2325 109),(R Z7295 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3688,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z934,(R Z5167 u78 78),Z934,Z934⟩,⟨Z1858,Z6640,Z1858,Z1858⟩,⟨(R u49 Z2527 49),Z7475,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z330,(R Z4146 u78 78),Z330,Z330⟩,⟨(R u23 Z1163 23),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1996,(R Z6840 u92 92),Z1996,Z1996⟩,⟨(R Z2782 u120 120),(R Z7748 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z475,(R (R Z4730 u63 63) u127 127),Z475,Z475⟩,⟨Z1367,(R (R Z5767 u63 63) u127 127),Z1367,Z1367⟩,⟨Z2178,(R Z7054 u16 16),Z2178,Z2178⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,Z5019,Z750,Z750⟩,⟨(R u30 Z1627 30),(R Z6252 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2358 109),(R (R Z7333 u16 16) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1031 84),(R (R (R Z5221 u22 22) u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1886,Z6718,Z1886,Z1886⟩,⟨Z2574,Z7561,Z2574,Z2574⟩⟩,⟨⟨Z359,Z4232,Z359,Z359⟩,⟨Z1241,Z5632,Z1241,Z1241⟩,⟨Z2047,Z6872,Z2047,Z2047⟩,⟨(R u56 Z2844 56),Z7809,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z509,(R Z4806 u22 22),Z509,Z509⟩,⟨Z1414,(R (R Z5831 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u107 Z2227 107),Z7101,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z810,(R (R (R Z5072 u63 63) u78 78) u127 127),Z810,Z810⟩,⟨Z1754,Z6340,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7358 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R Z1091 u87 87),Z5272,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1955,Z6744,Z1955,Z1955⟩,⟨(R u124 Z2662 124),Z7639,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z384,(R (R Z4509 u63 63) u127 127),Z384,Z384⟩,⟨Z1301,Z5670,Z1301,Z1301⟩,⟨(R u56 Z2063 56),(R (R Z6922 u16 16) u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z554 107),Z4871,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1504,(R Z5991 u92 92),Z1504,Z1504⟩,⟨(R u43 Z2246 43),Z7155,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5132 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),Z6474,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R Z7392 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),(R Z5455 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1979,Z6800,Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z7674,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z401,(R (R Z4586 u63 63) u127 127),Z401,Z401⟩,⟨Z1322,(R (R Z5716 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2093,Z6978,Z2093,Z2093⟩,Z2982⟩,⟨⟨Z604,(R Z4910 u78 78),Z604,Z604⟩,⟨(R u30 Z1529 30),Z6056,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2301 45),Z7196,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z4986,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,Z6160,Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R Z7301 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3712,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z971 84),(R (R (R Z5177 u63 63) u78 78) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1866,Z6664,Z1866,Z1866⟩,⟨(R u49 Z2531 49),Z7489,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z341,(R Z4166 u78 78),Z341,Z341⟩,⟨(R u23 Z1167 23),Z5598,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2021,(R Z6844 u92 92),Z2021,Z2021⟩,⟨Z2787,(R Z7756 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z484,(R (R Z4750 u63 63) u127 127),Z484,Z484⟩,⟨Z1397,(R (R Z5778 u63 63) u127 127),Z1397,Z1397⟩,⟨Z2199,(R Z7062 u16 16),Z2199,Z2199⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨Z755,(R (R Z5028 u63 63) u127 127),Z755,Z755⟩,⟨Z1659,(R Z6270 u16 16),Z1659,Z1659⟩,⟨(R Z2381 u78 78),(R Z7338 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u1 Z211 1),Z3765,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1038 84),Z5245,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1890,Z6725,Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z7575,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,(R Z4361 u22 22),Z366,Z366⟩,⟨Z1276,(R (R Z5642 u63 63) u127 127),Z1276,Z1276⟩,⟨Z2051,Z6887,Z2051,Z2051⟩,⟨(R u56 Z2852 56),Z7820,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4828,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1434 u20 20),(R (R Z5852 u63 63) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2232 107),Z7110,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3599,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z821,(R (R (R (R Z5101 u22 22) u63 63) u78 78) u127 127),Z821,Z821⟩,⟨Z1769,Z6378,Z1769,Z1769⟩,⟨(R u128 Z2480 128),(R Z7371 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z262,Z3829,Z262,Z262⟩,⟨Z1125,(R (R Z5291 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1962,Z6758,Z1962,Z1962⟩,⟨(R u84 Z2670 84),(R Z7648 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z389,Z4520,Z389,Z389⟩,⟨Z1306,(R (R Z5692 u63 63) u127 127),Z1306,Z1306⟩,⟨Z2067,(R Z6928 u16 16),Z2067,Z2067⟩,Z2942⟩,⟨⟨Z559,Z4878,Z559,Z559⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z7161,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z5141 u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u107 Z1827 107),Z6484,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),(R Z7434 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4008,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1151 23),(R (R (R Z5472 u22 22) u63 63) u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1984,Z6811,Z1984,Z1984⟩,⟨Z2734,Z7679,Z2734,Z2734⟩⟩,⟨⟨Z406,(R (R Z4620 u63 63) u127 127),Z406,Z406⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨(R Z2100 u120 120),(R Z6995 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z613,(R Z4915 u78 78),Z613,Z613⟩,⟨(R u30 Z1538 30),Z6076,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2312 45),Z7232,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z688 30),(R (R Z5001 u63 63) u127 127),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1619 u87 87),Z6190,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2334 45),(R Z7314 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3733,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1016 84),(R Z5185 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1876,Z6680,Z1876,Z1876⟩,⟨(R u113 Z2551 113),(R Z7525 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4182 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1173 23),Z5609,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2029,Z6857,Z2029,Z2029⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7763 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z495,(R Z4763 u78 78),Z495,Z495⟩,⟨Z1401,Z5791,Z1401,Z1401⟩,⟨Z2203,Z7070,Z2203,Z2203⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,(R (R Z5046 u63 63) u127 127),Z767,Z767⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z6282 u16 16),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7343 u16 16) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z5258,Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R Z6732 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z7619,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z376,(R (R Z4466 u63 63) u127 127),Z376,Z376⟩,⟨Z1283,Z5653,Z1283,Z1283⟩,⟨(R u56 Z2055 56),Z6895,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7840,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4850,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1466,(R (R Z5868 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z7114,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨(R Z825 u78 78),(R Z5119 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1774,Z6432,Z1774,Z1774⟩,⟨(R u49 Z2492 49),(R Z7377 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3842,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1133,(R (R Z5306 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1966,(R Z6773 u16 16),Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z7662,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z393,(R (R Z4549 u63 63) u127 127),Z393,Z393⟩,⟨Z1310,(R (R Z5701 u63 63) u127 127),Z1310,Z1310⟩,⟨Z2077,Z6954,Z2077,Z2077⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z587 u16 16),Z4892,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1515 u94 94),Z6020,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2273 107),(R Z7173 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R Z908 u22 22),(R Z5150 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1837,Z6605,Z1837,Z1837⟩,⟨(R u113 Z2517 113),(R Z7447 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4056,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1155 23),(R (R (R Z5480 u22 22) u63 63) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1988,Z6821,Z1988,Z1988⟩,⟨Z2768,(R Z7695 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4672 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5752 u63 63) u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7016,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2990⟩,⟨⟨(R Z617 u92 92),Z4924,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u30 (R Z1545 u22 22) 30),(R Z6106 u16 16),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u109 Z2316 109),(R Z7238 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),(R (R Z5011 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6240 u16 16),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2338 45),(R Z7324 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3756,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1022 84),(R Z5211 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1880,Z6704,Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z7554,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,(R (R (R Z4187 u63 63) u78 78) u127 127),Z353,Z353⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5615,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2041,Z6866,Z2041,Z2041⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7803,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z505,(R (R Z4783 u63 63) u127 127),Z505,Z505⟩,⟨(R Z1408 u92 92),Z5818,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2214 43),Z7089,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z775,(R Z5063 u78 78),Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6304,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z7354 u16 16) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1078,Z5266,Z1078,Z1078⟩,⟨Z1943,(R Z6738 u92 92),Z1943,Z1943⟩,⟨Z2626,Z7624,Z2626,Z2626⟩⟩,⟨⟨Z380,Z4473,Z380,Z380⟩,⟨Z1290,Z5664,Z1290,Z1290⟩,⟨(R u56 Z2059 56),Z6905,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2893⟩,⟨⟨(R u107 Z545 107),Z4861,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1471 30),Z5980,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2240 107),Z7148,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5127 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z6454 u92 92),Z1780,Z1780⟩,⟨(R u49 Z2503 49),(R Z7385 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z285,Z3849,Z285,Z285⟩,⟨(R Z1142 u94 94),(R Z5441 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1972,(R Z6783 u92 92),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7668,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z397,Z4570,Z397,Z397⟩,⟨(R u30 Z1318 30),Z5710,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2084,Z6968,Z2084,Z2084⟩,(R u124 Z2975 124)⟩,⟨⟨Z592,(R Z4904 u78 78),Z592,Z592⟩,⟨(R u30 Z1522 30),(R Z6040 u16 16),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2277 107),(R Z7182 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3341⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3682,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z923 84),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1850,Z6616,Z1850,Z1850⟩,⟨(R u49 Z2523 49),Z7462,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4120 u63 63) u127 127),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1159 23),(R Z5494 u22 22),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1992,Z6825,Z1992,Z1992⟩,⟨Z2778,Z7727,Z2778,Z2778⟩⟩,⟨⟨Z455,Z4704,Z455,Z455⟩,⟨Z1360,(R (R Z5760 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2155,Z7027,Z2155,Z2155⟩,(R u43 Z3019 43)⟩,⟨⟨(R u45 Z627 45),(R Z4953 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1575,Z6120,Z1575,Z1575⟩,⟨(R u109 Z2321 109),Z7280,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z657 109),Z4980,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z6148,Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R Z7296 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3707,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z936,(R (R (R Z5171 u63 63) u78 78) u127 127),Z936,Z936⟩,⟨Z1859,Z6660,Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z7476,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,(R Z4148 u78 78),Z331,Z331⟩,⟨(R u23 Z1164 23),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2017,(R Z6841 u92 92),Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R Z7750 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z477,(R (R Z4731 u63 63) u127 127),Z477,Z477⟩,⟨Z1368,Z5769,Z1368,Z1368⟩,⟨Z2195,(R Z7055 u16 16),Z2195,Z2195⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z751,(R (R Z5020 u63 63) u127 127),Z751,Z751⟩,⟨Z1630,(R (R Z6254 u16 16) u92 92),Z1630,Z1630⟩,⟨(R u109 Z2360 109),(R Z7335 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1034 84),Z5236,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1887,Z6719,Z1887,Z1887⟩,⟨(R u49 Z2576 49),Z7570,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z4234,Z360,Z360⟩,⟨(R u84 Z1244 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2048,Z6875,Z2048,Z2048⟩,⟨(R u56 Z2846 56),Z7812,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4808 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1416,(R (R Z5837 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u107 Z2228 107),Z7102,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u30 Z3165 30)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,(R (R Z5092 u22 22) u78 78),Z811,Z811⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨(R u128 Z2475 128),(R (R Z7359 u16 16) u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z249,Z3826,Z249,Z249⟩,⟨(R Z1094 u87 87),(R (R Z5276 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,Z6745,Z1956,Z1956⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7640,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z386,(R (R Z4511 u63 63) u127 127),Z386,Z386⟩,⟨Z1302,(R (R Z5671 u63 63) u127 127),Z1302,Z1302⟩,⟨Z2064,(R Z6924 u16 16),Z2064,Z2064⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),Z4874,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1505,(R Z5992 u92 92),Z1505,Z1505⟩,⟨(R u43 Z2247 43),Z7158,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5133 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z6478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R Z7424 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),(R Z5459 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1980,Z6803,Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z7675,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z402,(R (R Z4587 u63 63) u127 127),Z402,Z402⟩,⟨(R u30 Z1324 30),(R (R Z5724 u63 63) u127 127),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2096 u120 120),Z6979,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u124 Z2983 124)⟩,⟨⟨Z606,(R Z4911 u78 78),Z606,Z606⟩,⟨(R u30 Z1531 30),(R Z6064 u92 92),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2309 45),Z7200,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z4989,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R Z6170 u16 16),Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R Z7305 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,Z3715,Z180,Z180⟩,⟨(R u84 Z972 84),(R Z5178 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1869,Z6674,Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z7506,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z344,(R Z4168 u78 78),Z344,Z344⟩,⟨(R u23 Z1168 23),Z5603,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2025,(R Z6845 u92 92),Z2025,Z2025⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7757 u92 92),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z485,(R Z4755 u78 78),Z485,Z485⟩,⟨Z1398,Z5781,Z1398,Z1398⟩,⟨Z2200,(R Z7063 u16 16),Z2200,Z2200⟩,(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z756,(R (R Z5035 u63 63) u127 127),Z756,Z756⟩,⟨(R u128 Z1660 128),(R Z6272 u16 16),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7339 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5246 u63 63) u127 127),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u45 Z1892 45),Z6726,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z7606,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,(R (R (R Z4368 u22 22) u63 63) u127 127),Z369,Z369⟩,⟨Z1278,Z5645,Z1278,Z1278⟩,⟨(R u56 Z2052 56),Z6888,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),Z7833,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4837 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5855,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u107 Z2233 107),Z7111,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z822,(R Z5115 u78 78),Z822,Z822⟩,⟨Z1770,Z6404,Z1770,Z1770⟩,⟨(R u128 Z2481 128),(R Z7372 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z268 u22 22),Z3830,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1127,(R (R Z5297 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1963,(R Z6767 u16 16),Z1963,Z1963⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7649 u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z390,Z4532,Z390,Z390⟩,⟨Z1307,Z5696,Z1307,Z1307⟩,⟨(R u56 Z2068 56),(R Z6929 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2946⟩,⟨⟨Z565,Z4881,Z565,Z565⟩,⟨Z1510,Z6007,Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z7163,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z5143 u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u107 Z1828 107),(R Z6540 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),Z7441,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,(R (R Z4048 u63 63) u127 127),Z300,Z300⟩,⟨(R u23 Z1152 23),(R Z5474 u22 22),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1985,Z6812,Z1985,Z1985⟩,⟨(R u56 Z2736 56),Z7682,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4646 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R (R Z5742 u63 63) u127 127),Z1342,Z1342⟩,⟨(R Z2101 u120 120),(R Z6997 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z614 u92 92),(R Z4916 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u30 (R Z1540 u22 22) 30),Z6084,(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u109 Z2313 109),Z7233,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z691 30),Z5002,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6220,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2335 45),(R Z7317 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3735,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1018 84),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1877,Z6690,Z1877,Z1877⟩,⟨(R u113 Z2552 113),Z7540,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4184 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1201,Z5610,Z1201,Z1201⟩,⟨Z2032,Z6858,Z2032,Z2032⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7764 u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z499,(R (R (R Z4767 u63 63) u78 78) u127 127),Z499,Z499⟩,⟨Z1403,(R (R Z5806 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2204,Z7076,Z2204,Z2204⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z772,Z5049,Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6284 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7345 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1067 u22 22),Z5259,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1930 109),Z6734,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),Z7620,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4467 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,Z5657,Z1284,Z1284⟩,⟨Z2056,Z6896,Z2056,Z2056⟩,⟨(R (R u56 Z2864 56) u64 64),Z7843,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4858 u63 63) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1467 30),Z5956,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2237 107),Z7115,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R Z826 u78 78),(R Z5122 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1775,Z6436,Z1775,Z1775⟩,⟨(R u49 Z2496 49),(R Z7380 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3843,Z276,Z276⟩,⟨Z1134,(R (R Z5312 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1967,(R Z6775 u16 16),Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z7663,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z394,(R (R Z4550 u63 63) u127 127),Z394,Z394⟩,⟨(R u30 Z1312 30),(R (R Z5707 u63 63) u127 127),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2079,Z6956,Z2079,Z2079⟩,Z2971⟩,⟨⟨(R Z588 u16 16),(R (R Z4893 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1516 u94 94),Z6032,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7177 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3327⟩⟩,⟨⟨⟨Z148,Z3672,Z148,Z148⟩,⟨(R u84 Z920 84),(R Z5151 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1840,Z6606,Z1840,Z1840⟩,⟨(R u113 Z2518 113),(R Z7449 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨(R u23 Z1156 23),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1989,Z6822,Z1989,Z1989⟩,⟨Z2769,Z7709,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5753,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7022,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2991⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨Z1572,(R Z6108 u16 16),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z7246,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z5013,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6244 u16 16),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2339 45),(R Z7326 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨(R u84 Z1025 84),(R Z5216 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1882,Z6713,Z1882,Z1882⟩,⟨(R u113 Z2556 113),Z7555,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,(R (R (R Z4188 u63 63) u78 78) u127 127),Z354,Z354⟩,⟨(R u56 Z1221 56),(R (R Z5616 u63 63) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2043,Z6869,Z2043,Z2043⟩,⟨(R (R Z2839 u87 87) u127 127),Z7804,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4801 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1409 u92 92),(R (R Z5822 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2223 43),Z7090,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,(R Z5066 u78 78),Z776,Z776⟩,⟨Z1731,Z6306,Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R (R Z7355 u16 16) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1088,(R (R Z5267 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1949,Z6740,Z1949,Z1949⟩,⟨Z2628,Z7627,Z2628,Z2628⟩⟩,⟨⟨Z381,Z4475,Z381,Z381⟩,⟨Z1292,Z5665,Z1292,Z1292⟩,⟨Z2060,(R Z6917 u16 16),Z2060,Z2060⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z547 107),Z4863,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1474 30),Z5984,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2241 107),Z7149,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R Z6456 u92 92),Z1781,Z1781⟩,⟨(R u49 Z2505 49),(R Z7386 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R Z1143 u94 94),(R (R (R Z5442 u22 22) u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1973,Z6787,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z7669,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,Z4582,Z398,Z398⟩,⟨(R u30 Z1319 30),Z5711,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2086,Z6975,Z2086,Z2086⟩,(R u124 Z2976 124)⟩,⟨⟨Z593,(R (R Z4906 u22 22) u78 78),Z593,Z593⟩,⟨(R u30 Z1523 30),Z6044,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7186 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3351⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3683,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z924 84),(R Z5157 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1851,Z6620,Z1851,Z1851⟩,⟨(R u49 Z2524 49),Z7465,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z318,(R Z4140 u78 78),Z318,Z318⟩,⟨(R u23 Z1160 23),(R Z5497 u22 22),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1993,Z6826,Z1993,Z1993⟩,⟨Z2779,(R Z7742 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z459,(R (R Z4706 u63 63) u127 127),Z459,Z459⟩,⟨Z1362,Z5761,Z1362,Z1362⟩,⟨Z2175,Z7028,Z2175,Z2175⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u45 Z628 45),(R Z4955 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u23 Z1577 23),Z6124,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2322 109),Z7283,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32977 ok32977)
