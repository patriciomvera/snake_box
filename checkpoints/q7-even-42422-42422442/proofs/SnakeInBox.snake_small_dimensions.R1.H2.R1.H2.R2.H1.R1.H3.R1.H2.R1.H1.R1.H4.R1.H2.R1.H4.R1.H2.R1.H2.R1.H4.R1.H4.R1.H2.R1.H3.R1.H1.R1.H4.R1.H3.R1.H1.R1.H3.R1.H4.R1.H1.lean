import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 1044916484390223892) (lf 57349)) (node (lf 7046766629) (lf 138550009159804) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1116987276863143976) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1071972721200316458) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 3227955) (lf 747687701318516772) (lf 110512261111941)) (node (lf 12550856883) (lf 1117002669690388552) (lf 12550856883) (lf 12550856883)) (node (lf 114912858316945) (lf 1116998272247857216) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127639725) (lf 666607515668217864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 3178857) (lf 1153049059365027882) (lf 10403094675)) (node (lf 1126004372998078618) (lf 918834389206007862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 9298023806540972556346) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919587536) (lf 8781587002582412951560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 855771900802187414) (lf 112159850332227) (lf 140753461166140) (lf 855771900802187414)) (node (lf 112713432342661) (lf 819749700785061918) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 9298276015816687157320) (lf 141302345375905) (lf 141302345375905)) (node (lf 1121531563521933528) (lf 1071984262045827084) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1204363) (lf 3293449) (lf 140748629737510) (lf 1204363)) (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 9297996775047603634216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 116011630624828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3408193) (lf 140748494700580) (lf 13624270987)) (node (lf 16375906452) (lf 1117009268907638868) (lf 16375906452) (lf 16375906452)) (node (lf 132506252353681) (lf 1080987067414872160) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298226494919463764140) (lf 8781388844198808289288) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253975) (lf 3457393) (lf 936856480001851440) (lf 253975)) (node (lf 12953575611) (lf 900825488254632000) (lf 12953575611) (lf 12953575611)) (node (lf 1117015867454554312) (lf 9150593969139103825978) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528306045013) (lf 738671705165299724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 352291) (lf 136352529252472) (lf 9003056050843736145988) (lf 352291)) (node (lf 6912794631) (lf 7379535385880762466334) (lf 6912794631) (lf 6912794631)) (node (lf 1990885) (lf 9298167936022699835476) (lf 1990885) (lf 1990885)) (node (lf 16846315707) (lf 738668407435853838) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 936846589766008882) (lf 10000343173)) (node (lf 11611226276) (lf 1008908582051905594) (lf 11611226276) (lf 11611226276)) (node (lf 44535523139599) (lf 9298077839840896450600) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150634525732254580904) (lf 1062963868517163088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1216014782356905990) (lf 3375437) (lf 1062940778772791334) (lf 1216014782356905990)) (node (lf 1107986125593821334) (lf 918821195066474526) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 64327135043605) (lf 7600923349557583544374) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958123) (lf 855758700152225800) (lf 1958123) (lf 1958123))) (node (node (lf 1269787) (lf 3391869) (lf 140753863868464) (lf 1269787)) (node (lf 1581121) (lf 954875280852942924) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 9150503900445091135552) (lf 2056347) (lf 2056347)) (node (lf 16712114405) (lf 91262686642188) (lf 16712114405) (lf 16712114405))) (node (node (lf 15369347237) (lf 927848736225869854) (lf 1153052362060709992) (lf 15369347237)) (node (lf 57729259970569) (lf 7600959365160463040542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1071972718918615048) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609204256988) (lf 140747018207246) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 1044942876427747396) (lf 10134610055)) (node (lf 104465014505614) (lf 1008913531800387648) (lf 104465014505614) (lf 104465014505614)) (node (lf 1071971074416623758) (lf 954863188104085558) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943787) (lf 936823494652559368) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892837519) (lf 3391835) (lf 1153019372550635562) (lf 13892837519)) (node (lf 34638710399003) (lf 1116985076229275688) (lf 34638710399003) (lf 34638710399003)) (node (lf 974919) (lf 8855364996966898057270) (lf 974919) (lf 974919)) (node (lf 13577312605488510992464) (lf 1062924286098374664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832378005) (lf 11544060048) (lf 1062957271447273532) (lf 14832378005)) (node (lf 614467) (lf 1135030261064368224) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 9298276011418640646208) (lf 16980353229) (lf 16980353229)) (node (lf 16577880247) (lf 17180262412) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322021408760414342) (lf 864783498371137576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 9298113863140357341214) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 950352989795991572) (lf 16443547845) (lf 16443547845)) (node (lf 17249050849) (lf 882793497827508244) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 8560226080294565445652) (lf 155655)) (node (lf 57727649128457) (lf 878304194132918326) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 8264961092519480180776) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 116011630624816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454313395251101828) (lf 3211577) (lf 8560036937906308562980) (lf 7379454313395251101828)) (node (lf 16308986035) (lf 954875284275494988) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353743) (lf 1008916279237279816) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057823917) (lf 8781316786604770230280) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 140749434142768) (lf 7748434236364146507923)) (node (lf 173727132655674) (lf 1080963975791640630) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510288969) (lf 9150485882748046737466) (lf 6510288969) (lf 6510288969)) (node (lf 1990771) (lf 8781695088973470040072) (lf 1990771) (lf 1990771))) (node (node (lf 10805829777) (lf 116557896908835) (lf 8560226103384309628990) (lf 10805829777)) (node (lf 117111747289221) (lf 1008900885134966814) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214430625952) (lf 8265096220299510841420) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8389615731) (lf 140753461166092) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 936842191719497770) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1135007172595253302) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871749) (lf 7822284270745919422504) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 129756532932668) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 147335430619140) (lf 3178821) (lf 8781532974780047196196) (lf 147335430619140)) (node (lf 7986405427) (lf 1117015863829921888) (lf 7986405427) (lf 7986405427)) (node (lf 8855446076609906966672) (lf 1135039059036438640) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856897103) (lf 7674593206973476683784) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3691175943) (lf 3228021) (lf 1044949469739221040) (lf 3691175943)) (node (lf 12953575583) (lf 1008911879311720512) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 9298276008120105762874) (lf 614427) (lf 614427)) (node (lf 13724936101522781798484) (lf 140747420631052) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1400995) (lf 878294296917508126) (lf 1153052359644790852) (lf 1400995)) (node (lf 13490512007) (lf 8855274911780210950174) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 9150666047623862812768) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 747675606690611214) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 114359947362364) (lf 13221666949)) (node (lf 129753983303844) (lf 1116994973108994106) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028197523471) (lf 8265096200508301541416) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 1099005866588143720) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 3490125) (lf 8560226090190170095654) (lf 87420906365063)) (node (lf 532535) (lf 1116979578671136798) (lf 532535) (lf 532535)) (node (lf 134704470204565) (lf 9150449851752004452406) (lf 134704470204565) (lf 134704470204565)) (node (lf 1958095) (lf 1062924286098276360) (lf 1958095) (lf 1958095))) (node (node (lf 3959644179) (lf 3506557) (lf 140749434224690) (lf 3959644179)) (node (lf 4362575921) (lf 1135019265948090444) (lf 4362575921) (lf 4362575921)) (node (lf 6510321741) (lf 8855365002464456196160) (lf 6510321741) (lf 6510321741)) (node (lf 16980549845) (lf 93461709930508) (lf 16980549845) (lf 16980549845))) (node (node (lf 10847144912192706764834) (lf 1080953531370700830) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135164195684672269221896) (lf 9150485867354883948574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 14160461836) (lf 7315693637) (lf 7315693637)) (node (lf 17249001711) (lf 1062927584633257998) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 1044949473497514064) (lf 13356032135)) (node (lf 130854635749518) (lf 1080971125838446656) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412365) (lf 1135007173199233078) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930667) (lf 6051171642093026263048) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114909770817679) (lf 3375457) (lf 1062942977796046890) (lf 114909770817679)) (node (lf 67624059232307) (lf 105564660170816) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777875) (lf 9150593966940080570422) (lf 1777875) (lf 1777875)) (node (lf 132507192107241) (lf 7231979435594699227144) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765260954) (lf 102264245534755) (lf 1044949469739221052) (lf 14765260954)) (node (lf 1613893) (lf 774711505487986718) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 9150503904843137646664) (lf 778319) (lf 778319)) (node (lf 2039929) (lf 127550328635404) (lf 2039929) (lf 2039929))) (node (node (lf 22542605918217) (lf 100067102187574) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 9150666011339979096094) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 950352990869733412) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 140748226986004) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1153035863748902932) (lf 1138821)) (node (lf 128104447402121) (lf 878307492667850806) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 7084387486198430908456) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 130856044576816) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 3506491) (lf 882795691481890852) (lf 1138699)) (node (lf 16443138213) (lf 1117004870861127756) (lf 16443138213) (lf 16443138213)) (node (lf 132505178579145) (lf 1008918478260535372) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 1062937482117349384) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243039678052057092) (lf 3260781) (lf 127550328635440) (lf 1243039678052057092)) (node (lf 1564735) (lf 900822189719748666) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 9150503897146556252218) (lf 729161) (lf 729161)) (node (lf 16577880243) (lf 1153055654153191432) (lf 16577880243) (lf 16577880243))) (node (node (lf 123708011454623) (lf 123156242235488) (lf 9003056047545201262654) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 7084369466302363254814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 9298167931624653324364) (lf 942181) (lf 942181)) (node (lf 8255266875) (lf 1153002877996924942) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 107762877497392) (lf 2483101701)) (node (lf 102815948431499) (lf 864793387533336634) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306960629957) (lf 9298023796645367906344) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 17181597756) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1207006482449645572) (lf 3342661) (lf 1153014974235623462) (lf 1207006482449645572)) (node (lf 105015642841255) (lf 1117024662070427760) (lf 105015642841255) (lf 105015642841255)) (node (lf 680003) (lf 7527109351664846848054) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 6567806576947399835656) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282224791) (lf 3277175) (lf 140751447654448) (lf 12282224791)) (node (lf 12819325111) (lf 918844284810657864) (lf 12819325111) (lf 12819325111)) (node (lf 1810635) (lf 8265042170506912530496) (lf 1810635) (lf 1810635)) (node (lf 16712114419) (lf 130852622024716) (lf 16712114419) (lf 16712114419))) (node (node (lf 10773348921001831055364) (lf 878301993499017246) (lf 9003056057440805912656) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 7527136360068471586846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 116007603634184) (lf 1925315) (lf 1925315)) (node (lf 14020088509751603462204) (lf 8560054940210190172174) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 17181179964) (lf 1006706695)) (node (lf 16040419495) (lf 900827140743299136) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 9298167911833444024360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266859) (lf 639585914816921608) (lf 8255266859) (lf 8255266859))) (node (node (lf 113810124972175) (lf 3391829) (lf 9003074048749571244070) (lf 113810124972175)) (node (lf 532521) (lf 837761899331797032) (lf 532521) (lf 532521)) (node (lf 9002984002601856041108) (lf 8855337975369133785142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946225) (lf 801715504489578504) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269899) (lf 107215269134371) (lf 8781695112063214223410) (lf 1269899)) (node (lf 17181450430) (lf 1117005966950203470) (lf 17181450430) (lf 17181450430)) (node (lf 8389369933) (lf 8855392024062220468288) (lf 8389369933) (lf 8389369933)) (node (lf 8121147447) (lf 4026925068) (lf 8121147447) (lf 8121147447))) (node (node (lf 11342766215) (lf 1135014319085289502) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 8855355976573503766558) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 134154579509260) (lf 6778560549) (lf 6778560549)) (node (lf 16577847487) (lf 8781532962685419290638) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4899020805) (lf 3326251) (lf 140751448309840) (lf 4899020805)) (node (lf 167133284016168) (lf 1135014321366990912) (lf 167133284016168) (lf 167133284016168)) (node (lf 62128917192783) (lf 1116994973712973882) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 639585917903945736) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114358941237384) (lf 3490145) (lf 1153025969620500522) (lf 114358941237384)) (node (lf 94905178124558541550665754) (lf 116559776448596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 9298276005921082507318) (lf 1728711) (lf 1728711)) (node (lf 132507192074449) (lf 9002866866674037407752) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696870927) (lf 105562780467235) (lf 140751447654460) (lf 34636696870927)) (node (lf 46734143692805) (lf 7379454321087469649950) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 9150512912042392404040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164312) (lf 936853181466918924) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727649128487) (lf 105564660326464) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 837764099965665320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 116009617293350) (lf 16040927463) (lf 16040927463)) (node (lf 141304224751857) (lf 8560054943508725055508) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 882795697656070180) (lf 1138823)) (node (lf 1044928033423917192) (lf 927848737836482614) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 7822257249148155150376) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 1062965522482430002) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5033271307) (lf 3277117) (lf 140748494602276) (lf 5033271307)) (node (lf 16376021156) (lf 1117005970372755534) (lf 16376021156) (lf 16376021156)) (node (lf 132505178579089) (lf 1135020367338766414) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368016167116) (lf 738665109706276872) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295408773) (lf 3285391) (lf 882809985133166640) (lf 14295408773)) (node (lf 34638576148511) (lf 1008908580776837178) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885013) (lf 8265096210403906191418) (lf 16711885013) (lf 16711885013)) (node (lf 66528306159701) (lf 78068546912268) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 123708011454609) (lf 131951059927107) (lf 8560226106682844512324) (lf 123708011454609)) (node (lf 6912811079) (lf 8855256897381701435422) (lf 6912811079) (lf 6912811079)) (node (lf 942187) (lf 9150593980134220103758) (lf 942187) (lf 942187)) (node (lf 16980598971) (lf 1071944681774759950) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 130852622024752) (lf 4630618117)) (node (lf 15772115115) (lf 918836589504331834) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472298815690) (lf 9150485872852442087464) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835670185) (lf 1062957271447396420) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43432789794823) (lf 3424585) (lf 1044926379994775590) (lf 43432789794823)) (node (lf 135802505322663) (lf 94568604368926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 9150422830154240180278) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 8560054936911655288840) (lf 16175194319) (lf 16175194319))) (node (node (lf 188425) (lf 3506553) (lf 140753058463792) (lf 188425)) (node (lf 12819292319) (lf 1080973871396290632) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 7600977398250670227520) (lf 2056403) (lf 2056403)) (node (lf 139104933028069) (lf 882795691481792524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125905692598437) (lf 900809546275553310) (lf 1153052360450097232) (lf 125905692598437)) (node (lf 57729259986953) (lf 8855301933377975222302) (lf 57729259986953) (lf 57729259986953)) (node (lf 1597603) (lf 950357387037261832) (lf 1597603) (lf 1597603)) (node (lf 1153060609606975724) (lf 936826793187737614) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 1071961175657136190) (lf 9597689991)) (node (lf 12819161231) (lf 927848738507571264) (lf 12819161231) (lf 12819161231)) (node (lf 131405532684431) (lf 864791195556511798) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 74770012012552) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706443) (lf 3359063) (lf 936842186350526506) (lf 13892706443)) (node (lf 1405189058732671016) (lf 927833891879370792) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 680007) (lf 8265060179407863906358) (lf 680007) (lf 680007)) (node (lf 62129722695761) (lf 855758700152324104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550660251) (lf 86871082819614) (lf 1062953972912341052) (lf 12550660251)) (node (lf 17181450400) (lf 1117009265485086804) (lf 17181450400) (lf 17181450400)) (node (lf 1843421) (lf 9150593972437638709312) (lf 1843421) (lf 1843421)) (node (lf 2040055) (lf 127550328537100) (lf 2040055) (lf 2040055))) (node (node (lf 12282290311) (lf 837761893560287267) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 8855364983772758523934) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 116008006680590) (lf 15638241445) (lf 15638241445)) (node (lf 140753999085758) (lf 1153035863346249742) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 110510650499207) (lf 3309873) (lf 1071986464424575084) (lf 110510650499207)) (node (lf 32439284424723) (lf 1008916278633300040) (lf 32439284424723) (lf 32439284424723)) (node (lf 62128917192777) (lf 927847087897952320) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788193594314358860) (lf 1152999579059339272) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1204243) (lf 3228003) (lf 8560226092389193351210) (lf 1204243)) (node (lf 138001528610987) (lf 138550009004156) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 7822284280641524072506) (lf 1630359) (lf 1630359)) (node (lf 141303419347153) (lf 8781532959386884407304) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777367054) (lf 109962102702152) (lf 140753058463804) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 8264898036627138740254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 9150593976835685220424) (lf 123709890896033) (lf 123709890896033)) (node (lf 141303956185305) (lf 140750642249740) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288670245) (lf 116561320181844) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 927836092513239080) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 950357389318963242) (lf 16040911015) (lf 16040911015)) (node (lf 141304224686273) (lf 140747420860436) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 1062930883168141332) (lf 90117)) (node (lf 57727112224777) (lf 138551552737404) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 1135001675372658728) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642343) (lf 1098994318964588586) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110512261177481) (lf 3277107) (lf 7010510435711887654948) (lf 110512261177481)) (node (lf 12282388627) (lf 1117002671837872200) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1135012670757371968) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307900154029) (lf 7010429355525432049672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 3211625) (lf 97860561813552) (lf 12013707411)) (node (lf 1126004372998013082) (lf 927841588460765238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 7600959380553625829434) (lf 5973385289) (lf 5973385289)) (node (lf 1153054011731837136) (lf 9002947931467330224136) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 855771900802187406) (lf 112163273441356) (lf 140753863868476) (lf 855771900802187406)) (node (lf 125908377215173) (lf 837764099294576670) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214430691536) (lf 8855365009061525962828) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1153058410315186392) (lf 140753058463756) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1335435) (lf 3326217) (lf 801734202898137130) (lf 1335435)) (node (lf 1342104577679573002) (lf 1080963977066709046) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100344827939109294114947084) (lf 7379562412976084877352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 116012436029500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3506497) (lf 7674701308757696561188) (lf 11476885643)) (node (lf 1499191) (lf 1135023667417153620) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 1117015864433901664) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298240007367613317292) (lf 1153011673687425032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 450583) (lf 3482023) (lf 1044942872669356080) (lf 450583)) (node (lf 12953575607) (lf 918839886764146752) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 9298167921729048674362) (lf 761931) (lf 761931)) (node (lf 68727329300565) (lf 81367081844748) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 417827) (lf 138549405024380) (lf 1153049061109858372) (lf 417827)) (node (lf 98531217785703672605851654) (lf 7527109338470707314718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 9150666041026793046100) (lf 1876163) (lf 1876163)) (node (lf 16846250171) (lf 7231862345302922264590) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 140749435043890) (lf 11074084997)) (node (lf 129753983303844) (lf 1008913531397734458) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 8265069178910537269288) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 1062965524495695952) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365067) (lf 3391821) (lf 1071947978161750054) (lf 87420906365067)) (node (lf 1107989974220062870) (lf 954849992085504030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632900) (lf 7822284278442500816950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 882780298319101960) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080595987) (lf 3416479) (lf 1044932977064640562) (lf 2080595987)) (node (lf 4362592317) (lf 1008918476381487180) (lf 4362592317) (lf 4362592317)) (node (lf 1126020867216195738) (lf 9298077853035035983936) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16712114389) (lf 91263491948556) (lf 16712114389) (lf 16712114389))) (node (node (lf 8412490009117514285188) (lf 954870333990141982) (lf 1153055660595642472) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 7822320294045380313118) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1098994316682887176) (lf 7047258181) (lf 7047258181)) (node (lf 17249034487) (lf 7674647253467540111374) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 1062957274937262148) (lf 11208351879)) (node (lf 130854635782310) (lf 1080969471201902627) (lf 130854635782310) (lf 130854635782310)) (node (lf 1071970524325265550) (lf 1008906383632629814) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15772246187) (lf 1044909887320064008) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 3440987) (lf 882798990016872490) (lf 7600770206283894702214)) (node (lf 67624193466427) (lf 1134999474738790440) (lf 67624193466427) (lf 67624193466427)) (node (lf 581655) (lf 8265096208204882935862) (lf 581655) (lf 581655)) (node (lf 13577312605488510795824) (lf 1071931485487333384) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10738679956) (lf 13087637648) (lf 1071964470836232252) (lf 10738679956)) (node (lf 1614019) (lf 1117024658647875696) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 7600977402648716738632) (lf 1810637) (lf 1810637)) (node (lf 2023655) (lf 104457765879820) (lf 2023655) (lf 2023655))) (node (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 8855446048566051340318) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 936830091924209684) (lf 16443547813) (lf 16443547813)) (node (lf 17249050817) (lf 936836693356052500) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8707800032884510294036) (lf 155659)) (node (lf 7046766601) (lf 864791188308672547) (lf 7046766601) (lf 7046766601)) (node (lf 44535388921925) (lf 8855256902879259574312) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 114354779979824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812293645844612) (lf 3277113) (lf 1153012775078117412) (lf 900812293645844612)) (node (lf 16308920467) (lf 1008918477656555596) (lf 16308920467) (lf 16308920467)) (node (lf 123709085573265) (lf 1135017068803883080) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091597) (lf 87970057420808) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3178861) (lf 104457765879856) (lf 1220629)) (node (lf 1423205656265465914) (lf 1116992772810670134) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8120967257) (lf 9298059835337991585850) (lf 8120967257) (lf 8120967257)) (node (lf 7986913395) (lf 1153051256106614792) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953329823) (lf 116559172468820) (lf 1153035866567475262) (lf 12953329823)) (node (lf 8412670172896167502018) (lf 1116987276192055326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214162190496) (lf 9150539935839179931724) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 8389615723) (lf 6272559595874242691086) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 3260685) (lf 1098971778305130538) (lf 1089541)) (node (lf 12550774955) (lf 1135014320695902262) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 8265006128515753967656) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 129749620613180) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1207006482449645572) (lf 3195205) (lf 8560226089090658467876) (lf 1207006482449645572)) (node (lf 4228309031) (lf 1117015865977405536) (lf 4228309031) (lf 4228309031)) (node (lf 8855446076609906933904) (lf 1135043457082949752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1648379043718709350) (lf 8560036922513145774088) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 10671546515) (lf 3277173) (lf 1062963868517138480) (lf 10671546515)) (node (lf 1581247) (lf 1080969473349779520) (lf 1581247) (lf 1581247)) (node (lf 1007643) (lf 7527172407557188288576) (lf 1007643) (lf 1007643)) (node (lf 13724936103172250566740) (lf 90170691190796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1466531) (lf 94568940027934) (lf 1153055658179723332) (lf 1466531)) (node (lf 15503843527) (lf 9150422816960100646942) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 9298240000213807661152) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 747675607495917582) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 127554087092284) (lf 13221798021)) (node (lf 15839109284) (lf 1116999922454822970) (lf 15839109284) (lf 15839109284)) (node (lf 100949364644900102929465414) (lf 8855392010868080934952) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742795) (lf 1099008059235991635) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3359055) (lf 1153035864956862502) (lf 9731956871)) (node (lf 8120705079) (lf 1134993977180651550) (lf 8120705079) (lf 8120705079)) (node (lf 9003002018649834406084) (lf 9298023804341949300790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 1071931485487235080) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 3383707) (lf 8707718984583891894322) (lf 3959644171)) (node (lf 1441187619047702576) (lf 954876380364570702) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389402717) (lf 9150512907644345892928) (lf 8389402717) (lf 8389402717)) (node (lf 16443547861) (lf 93462515236876) (lf 16443547861) (lf 16443547861))) (node (node (lf 10847144904496058220550) (lf 1080971123556745246) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754491495030974873608) (lf 9298059819944828796958) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693605) (lf 116011630624780) (lf 7315693605) (lf 7315693605)) (node (lf 17249001663) (lf 140747018305550) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 1062963872007028816) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 1116998271643877440) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434573) (lf 864793394579767354) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722712141) (lf 6124958618387998687240) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 114909770817673) (lf 3408225) (lf 140748897353770) (lf 114909770817673)) (node (lf 67624059232299) (lf 109962706681928) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777863) (lf 9298167919530025418806) (lf 1777863) (lf 1777863)) (node (lf 141303419363565) (lf 7674701293364533772296) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14765211796) (lf 102265521307706) (lf 1062963868517138492) (lf 14765211796)) (node (lf 46734412161093) (lf 6715371534432717832222) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 7822347338732888768584) (lf 778271) (lf 778271)) (node (lf 8121147509) (lf 129749620326412) (lf 8121147509) (lf 8121147509))) (node (node (lf 57727112241189) (lf 107214598930486) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 9298239963929923944478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 950352991003951142) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 7231862348601457147924) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 8781695095570539806740) (lf 1204357)) (node (lf 128104447385737) (lf 900819991971561526) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 7379535391378320605224) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820840) (lf 134154579509296) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 3178813) (lf 936838887815643172) (lf 1006739467)) (node (lf 16443138197) (lf 1135019269370642508) (lf 16443138197) (lf 16443138197)) (node (lf 114912724066449) (lf 1080976072298594380) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127590573) (lf 140748226887688) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220755) (lf 3309933) (lf 129749620326448) (lf 1220755)) (node (lf 35738356244535) (lf 918836588229263418) (lf 35738356244535) (lf 35738356244535)) (node (lf 991321) (lf 8265069188806141919290) (lf 991321) (lf 991321)) (node (lf 9224480056519836713138) (lf 87970459795468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953329809) (lf 123154966773827) (lf 1153049060707205182) (lf 12953329809)) (node (lf 8412670172895966150788) (lf 7379517371482252951582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827427) (lf 9150666036628746534988) (lf 827427) (lf 827427)) (node (lf 2072827) (lf 738678309348737038) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 114359947362352) (lf 4630585349)) (node (lf 129205167038635) (lf 878307492936286266) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 7527172394363048755240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 17180647484) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 147339658502148) (lf 3162439) (lf 91263492030502) (lf 147339658502148)) (node (lf 100617327796375) (lf 1135039060579942512) (lf 100617327796375) (lf 100617327796375)) (node (lf 942163) (lf 7822257256844736544822) (lf 942163) (lf 942163)) (node (lf 16175194343) (lf 765686707470549000) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159239) (lf 3408249) (lf 1062977062656868400) (lf 12282159239)) (node (lf 12819325087) (lf 927851484065415240) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 8855337980866691924032) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 17181179916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1315106069256880132) (lf 878304192522305566) (lf 1153049061915164752) (lf 1315106069256880132)) (node (lf 1646665) (lf 7600923336363444011038) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 950350789967396872) (lf 1925283) (lf 1925283)) (node (lf 141304224768237) (lf 9002776797980024717326) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 936853186835775550) (lf 2617319431)) (node (lf 12819193999) (lf 918839888039215168) (lf 12819193999) (lf 12819193999)) (node (lf 114912858267791) (lf 9298239969427482083368) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 87970057125896) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3424597) (lf 1153051258119880742) (lf 13892722831)) (node (lf 8120705065) (lf 864783497096069160) (lf 8120705065) (lf 8120705065)) (node (lf 9003002017000365523092) (lf 9150485880549023481910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913489) (lf 7010564463514253410312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1532059) (lf 136352529055779) (lf 882809985133166652) (lf 1532059)) (node (lf 140750441922720) (lf 1135020365459718222) (lf 140750441922720) (lf 140750441922720)) (node (lf 15101305045) (lf 9150539929242110165056) (lf 15101305045) (lf 15101305045)) (node (lf 7986798647) (lf 104457765781516) (lf 7986798647) (lf 7986798647))) (node (node (lf 15503532199) (lf 94569275613224) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 9150503881753393463326) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 17181597708) (lf 15906709733) (lf 15906709733)) (node (lf 140754267586798) (lf 1153029266276384782) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 4899282953) (lf 3178801) (lf 1062977066146562152) (lf 4899282953)) (node (lf 1369155863667154984) (lf 918844288233209928) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750395977) (lf 1135009372222488634) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429788193594314408036) (lf 7231763262812585050120) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114359947894926) (lf 3514795) (lf 7674728333653995716650) (lf 114359947894926)) (node (lf 94905178124558541550600218) (lf 123156846215264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 7379562422871689527354) (lf 2023635) (lf 2023635)) (node (lf 141303419363537) (lf 1153025967338799112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960965571011592206) (lf 105564056191040) (lf 1062977062656868412) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 7527028273677414498334) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 9298086864632337252424) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956300009) (lf 1044939574134423564) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2751782921) (lf 105564659540032) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 864785697729937448) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1062965521677123622) (lf 16577798375) (lf 16577798375)) (node (lf 141304224751841) (lf 882786895388868628) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 936838893184614436) (lf 1204359)) (node (lf 1044928033423917192) (lf 954863187500105782) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132458639373) (lf 8264979106917989695528) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751488355205353373736) (lf 1071972721737187378) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885804043) (lf 3326269) (lf 936838887815741476) (lf 2885804043)) (node (lf 16376021140) (lf 1135020368882270286) (lf 16376021140) (lf 16376021140)) (node (lf 132506252353737) (lf 1008922876307046484) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167084) (lf 7231862342004387381256) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1745045) (lf 3342703) (lf 1044939574134423600) (lf 1745045)) (node (lf 106115691405495) (lf 1080966174814896186) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 9150539925943575281722) (lf 15101272265) (lf 15101272265)) (node (lf 68727329415253) (lf 78069352218636) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1008911880453079184) (lf 131954482741360) (lf 8781587035567761784900) (lf 1008911880453079184)) (node (lf 4899528711) (lf 9150404802561591132190) (lf 4899528711) (lf 4899528711)) (node (lf 106994141370981130044981282) (lf 9298167932724164952142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056435) (lf 1098966279539032078) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 17181179952) (lf 2483200005)) (node (lf 15771984011) (lf 918841538850160698) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097464516) (lf 9298059825442386935848) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579048063176) (lf 1062965523690389572) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1215988393071165446) (lf 3457353) (lf 140748628820006) (lf 1215988393071165446)) (node (lf 855784546461073558) (lf 819742003264143390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990867) (lf 9297996782744185028662) (lf 1990867) (lf 1990867)) (node (lf 1974511) (lf 9002776794681489833992) (lf 1974511) (lf 1974511))) (node (node (lf 172041) (lf 3187075) (lf 1071986461069115440) (lf 172041)) (node (lf 1564855) (lf 1117002668415320136) (lf 1564855) (lf 1564855)) (node (lf 1728667) (lf 7822338327135587500096) (lf 1728667) (lf 1728667)) (node (lf 139104933028053) (lf 936838887815544844) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11342749829) (lf 900827138461597726) (lf 8781713156148537688168) (lf 11342749829)) (node (lf 57729796874309) (lf 9150449838557864919070) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 116007604027400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975708) (lf 1044913185855242254) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1098982773421408318) (lf 10134560903)) (node (lf 16040583335) (lf 954868685058244672) (lf 16040583335) (lf 16040583335)) (node (lf 1071971074416656582) (lf 900819992575541302) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906726059) (lf 74770817318920) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 3424599) (lf 1044928579018031146) (lf 10671480967)) (node (lf 1531963) (lf 954855489643642920) (lf 1531963) (lf 1531963)) (node (lf 974931) (lf 8855355989767643299894) (lf 974931) (lf 974931)) (node (lf 62129722695729) (lf 882780298319200264) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627475) (lf 107212988088350) (lf 140750239547452) (lf 12550627475)) (node (lf 1597507) (lf 1135023663994601556) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 9298167925027583557696) (lf 14832804045) (lf 14832804045)) (node (lf 16712130791) (lf 129749620228108) (lf 16712130791) (lf 16712130791))) (node (node (lf 15503646887) (lf 837761900606865448) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 9298086841542593069086) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 936826793389326350) (lf 16443613413) (lf 16443613413)) (node (lf 137455464202430) (lf 8781695092272004923406) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 110512261111943) (lf 3326257) (lf 1099008062188847212) (lf 110512261111943)) (node (lf 11289668611578869858322) (lf 1008916280780783688) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858317001) (lf 954868685662224448) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091627) (lf 720657313366704136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 3260771) (lf 1153035865225297962) (lf 3422724115)) (node (lf 138001260109995) (lf 837769595913191478) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 8265006138411358617658) (lf 2023575) (lf 2023575)) (node (lf 141303419314385) (lf 1153029265873731592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86441664369572064459407374) (lf 109960827043907) (lf 1071986461069115452) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 8855193846986918133790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441489) (lf 9298167929425630068808) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445854497302812360920) (lf 1044949469739221004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 26940786647049) (lf 123156846370912) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 954857690277511208) (lf 7181295691) (lf 7181295691)) (node (lf 16577781927) (lf 116009885728810) (lf 16577781927) (lf 16577781927)) (node (lf 141304224555201) (lf 7674647256766074994708) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 140747420958740) (lf 155653)) (node (lf 3288670217) (lf 837769590141796387) (lf 3288670217) (lf 3288670217)) (node (lf 13893197963) (lf 6863008542915004121128) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 116010422517808) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 756683911430455428) (lf 3309875) (lf 7231871364596804927524) (lf 756683911430455428)) (node (lf 16308953267) (lf 1135017070347386952) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595529) (lf 918844286689706056) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091621) (lf 7231790284410349322248) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3228009) (lf 855781789896425520) (lf 12013723795)) (node (lf 1126002723126591642) (lf 954863186225037366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901717) (lf 8265042167208377647162) (lf 8120901717) (lf 8120901717)) (node (lf 1153054011731804368) (lf 1153035862943596552) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 855771900802154638) (lf 113259361976387) (lf 7674728344649111994430) (lf 855771900802154638)) (node (lf 117111478853765) (lf 864785697058848798) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013430876934635680) (lf 9150512914241415659596) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1153058410180968664) (lf 1099008059235991564) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1597579) (lf 3178765) (lf 93469226270762) (lf 1597579)) (node (lf 1342130966965346338) (lf 1080971125167358006) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100344827939109294114897932) (lf 7527136365566029725736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 127557509644348) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624500363) (lf 3522881) (lf 8560145024297365651492) (lf 13624500363)) (node (lf 4228309043) (lf 1080987066810892384) (lf 4228309043) (lf 4228309043)) (node (lf 8265082710607389065360) (lf 1135030262943416416) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1957999) (lf 747672308155727880) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 3506545) (lf 1062957271447273520) (lf 3691175955)) (node (lf 106115691372703) (lf 927847086018904128) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007709) (lf 9150666026733141884986) (lf 1007709) (lf 1007709)) (node (lf 13724936103172250681444) (lf 882786895388639244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1351843) (lf 138548129792067) (lf 9003074065242245660740) (lf 1351843)) (node (lf 13893181639) (lf 7822257243650597011486) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 9298239993616737894484) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 7674584203072756809742) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 104464342564924) (lf 13221568645)) (node (lf 129753983303844) (lf 1080966176089964602) (lf 129753983303844) (lf 129753983303844)) (node (lf 43435743043599) (lf 8855364989270316662824) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 1062977069569114216) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956875) (lf 3440973) (lf 140748628918310) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 1008893187614048286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958119) (lf 936823494652854280) (lf 1958119) (lf 1958119))) (node (node (lf 2080595979) (lf 3441021) (lf 1062947375842558002) (lf 2080595979)) (node (lf 35738356260913) (lf 1080976070419546188) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810525) (lf 7822347334334842257472) (lf 1810525) (lf 1810525)) (node (lf 139104664461525) (lf 855775192826560524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 1008895937332641822) (lf 1153052362329145452) (lf 1368103)) (node (lf 57730333745161) (lf 8265042151815214858270) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 116009885581324) (lf 7047258149) (lf 7047258149)) (node (lf 17249034479) (lf 882783596854083598) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 1071964474192019524) (lf 13355835527)) (node (lf 130853293572238) (lf 1080969474624847936) (lf 130853293572238) (lf 130853293572238)) (node (lf 1712209) (lf 1080963977670688822) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1071931485486940168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520417992841) (lf 3490139) (lf 936842186350624810) (lf 88520417992841)) (node (lf 33539064487979) (lf 100067102031926) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 8855392018564662329398) (lf 974871) (lf 974871)) (node (lf 13577312605488242360368) (lf 1098953083654209544) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 120957017735316) (lf 100065222352950) (lf 1098986069003108412) (lf 120957017735316)) (node (lf 1630403) (lf 1135039057157390448) (lf 1630403) (lf 1630403)) (node (lf 2072797) (lf 8265060189303468556360) (lf 2072797) (lf 2072797)) (node (lf 2023607) (lf 107756703416332) (lf 2023607) (lf 2023607))) (node (node (lf 26940786663461) (lf 1116999921246863400) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 9150593953745941037086) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 116009886548010) (lf 15369543845) (lf 15369543845)) (node (lf 17249018097) (lf 1044923084413141012) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 8781587009179482718228) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 864791194952532022) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 9150404808059149271080) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 116012436029488) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294115631238) (lf 3359035) (lf 90163980402724) (lf 900812294115631238)) (node (lf 8929061901273685835922) (lf 1008918479804039244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595473) (lf 927853684967718988) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104396091565) (lf 87970057519112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704425491) (lf 3195245) (lf 107756703416368) (lf 5704425491)) (node (lf 173731159187514) (lf 1135007171320184886) (lf 173731159187514) (lf 173731159187514)) (node (lf 794713) (lf 7822338323837052616762) (lf 794713) (lf 794713)) (node (lf 7852679219) (lf 9003083039456151584776) (lf 7852679219) (lf 7852679219))) (node (node (lf 15100813471) (lf 116557896908867) (lf 8707908142365311565886) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 1135001674701570078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 9298113888429124780108) (lf 843877) (lf 843877)) (node (lf 8389615675) (lf 666610813397794830) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3293453) (lf 10737909808) (lf 872488965)) (node (lf 11611234443) (lf 864793387331960867) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 8855301938875533361192) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 130856044576828) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1207006482449645572) (lf 3227973) (lf 8781587017975575740452) (lf 1207006482449645572)) (node (lf 4228309015) (lf 1135030264486920288) (lf 4228309015) (lf 4228309015)) (node (lf 8855446076609772716176) (lf 7084387493895012302902) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1648379043718709326) (lf 1153012773199069192) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 12282159251) (lf 3342709) (lf 1071971067906097200) (lf 12282159251)) (node (lf 12953575583) (lf 1116998270368809024) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825608356753915930) (lf 7600959383852160712768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028083) (lf 10737811468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1315073083908046852) (lf 107213927727134) (lf 8707908152260916215888) (lf 1315073083908046852)) (node (lf 13893165191) (lf 9297996769550045495326) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 9298276029010826690656) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675216444) (lf 7674593210272011567118) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 882795696851320965) (lf 3490079) (lf 129753110380604) (lf 882795696851320965)) (node (lf 12819194023) (lf 1135014320964337722) (lf 12819194023) (lf 12819194023)) (node (lf 100948774286038799349235726) (lf 8855446054063609479208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 140753327775852) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431687) (lf 3457359) (lf 8781695105466144456742) (lf 113809185431687)) (node (lf 450601) (lf 94569275457576) (lf 450601) (lf 450601)) (node (lf 8117540287063797563540) (lf 7527172402059630149686) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 1098953083654111240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302683) (lf 10939924547) (lf 1153025970157371442) (lf 1302683)) (node (lf 141300197744801) (lf 1008919575893114958) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 9298086860234290741312) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513108) (lf 1044928579017981964) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120682653817520134) (lf 1116999920575774750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7822338308443889827870) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 116012436029452) (lf 7852564549) (lf 7852564549)) (node (lf 17248936127) (lf 8560145012202737745934) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1122313) (lf 3260715) (lf 1071971071261786192) (lf 1122313)) (node (lf 167130062790696) (lf 1116999922857476160) (lf 167130062790696) (lf 167130062790696)) (node (lf 53331750412361) (lf 954865387127341114) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478797) (lf 6272532570977943535624) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87970662170760) (lf 3440993) (lf 8560145027595900534826) (lf 87970662170760)) (node (lf 34638576115755) (lf 112161729937484) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 9150666024534118629430) (lf 2023641) (lf 2023641)) (node (lf 132507192107217) (lf 8560145008904202862600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14765260948) (lf 102264245608506) (lf 1071971067906097212) (lf 14765260948)) (node (lf 42336097181701) (lf 6862945487022662680606) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 8265069196502723313736) (lf 1843297) (lf 1843297)) (node (lf 8121147497) (lf 130849266171916) (lf 8121147497) (lf 8121147497))) (node (node (lf 3288670247) (lf 102266125443130) (lf 3288670247) (lf 3288670247)) (node (lf 8560262138234951729288) (lf 9298275992726942973982) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927751) (lf 116009617195046) (lf 7449927751) (lf 7449927751)) (node (lf 17248952513) (lf 7674584206371291693076) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 747687708834709540) (lf 1335429)) (node (lf 92919873962120) (lf 900827140072210486) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162629) (lf 7527109343968265453608) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 17181597744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812045835) (lf 3195197) (lf 1044925280483147812) (lf 1812045835)) (node (lf 16443023509) (lf 954876383787122766) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353741) (lf 1135019267827138636) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307497500845) (lf 6125057697579801018376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408787) (lf 3342701) (lf 130849266171952) (lf 14295408787)) (node (lf 35738356244511) (lf 927843787484020794) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 8855364999165921312826) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 738668406630367244) (lf 2007157) (lf 2007157))) (node (node (lf 15100813457) (lf 123158389719136) (lf 8781713133058793504830) (lf 15100813457)) (node (lf 1630279) (lf 7527091324072197799966) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 9298239989218691383372) (lf 876647) (lf 876647)) (node (lf 16980599027) (lf 87970460073998) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3358995) (lf 127554087092272) (lf 1409392645)) (node (lf 129204227498123) (lf 900822190994817082) (lf 129204227498123) (lf 129204227498123)) (node (lf 990906280989769924) (lf 8265042157312772997160) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 950373883738456132) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3375433) (lf 855775192826642470) (lf 1171471)) (node (lf 135801968418983) (lf 1135043458626453624) (lf 135801968418983) (lf 135801968418983)) (node (lf 679955) (lf 8264979114614571089974) (lf 679955) (lf 679955)) (node (lf 132507192058063) (lf 7231889363602151653384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 819742003734659206) (lf 3424633) (lf 1071984262045827120) (lf 819742003734659206)) (node (lf 1564859) (lf 954873081829687368) (lf 1564859) (lf 1564859)) (node (lf 1810587) (lf 9150485886046581620800) (lf 1810587) (lf 1810587)) (node (lf 16980549875) (lf 747687700647411724) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611218085) (lf 864780749256523806) (lf 8781713142954398154832) (lf 11611218085)) (node (lf 57729259987013) (lf 7822284265248361283614) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 950352988990685192) (lf 1990851) (lf 1990851)) (node (lf 139105067245805) (lf 78069352497166) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 1044939577892864062) (lf 4764803079)) (node (lf 16040583339) (lf 918841539252813888) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 9298275998224501112872) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 738665108095467528) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 3473749) (lf 1153052357631524902) (lf 10671480971)) (node (lf 991297) (lf 900812294115098664) (lf 991297) (lf 991297)) (node (lf 729159) (lf 9298059833138968330294) (lf 729159) (lf 729159)) (node (lf 62129856913457) (lf 7674647250169005228040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579283) (lf 138551552344099) (lf 936853181466918972) (lf 10671579283)) (node (lf 140750441922720) (lf 1008922874427998292) (lf 140750441922720) (lf 140750441922720)) (node (lf 15101305037) (lf 9298113881832055013440) (lf 15101305037) (lf 15101305037)) (node (lf 13798705064518622167094) (lf 107756703318028) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 100616656707719) (lf 107213927809064) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 9298077834343338311710) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 116008006582286) (lf 16443580645) (lf 16443580645)) (node (lf 140754267586750) (lf 8560226076996030562318) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 1071984265401319528) (lf 9740205152082650513412)) (node (lf 1369155863667154984) (lf 927851485340483656) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843418185) (lf 900825490133680192) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429734148749317144652) (lf 7674485120582419595272) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936836693155233928) (lf 3539297) (lf 8560172049193664806954) (lf 936836693155233928)) (node (lf 105015911276715) (lf 131952939237488) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 7527136375461634375738) (lf 1728663) (lf 1728663)) (node (lf 141303419347177) (lf 7674728314962298044424) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960982613777399830) (lf 105562780491840) (lf 1071984262045827132) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 7600815249972386922526) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 8265096218100487585864) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283625) (lf 936856480001851404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7046766631) (lf 107215270019136) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 900814494748966952) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1098994318696153126) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751809) (lf 936830091722620948) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1071946882005975076) (lf 1335431)) (node (lf 127554691580040) (lf 954870335600754742) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551661581) (lf 8855274917277769089064) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 1098994319501459506) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403045515) (lf 3350935) (lf 1044925280483246116) (lf 10403045515)) (node (lf 134152365310100) (lf 1008922877850550356) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085524113) (lf 1117009267364134996) (lf 123709085524113) (lf 123709085524113)) (node (lf 8855504637150434525356) (lf 7674584199774221926408) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 3375473) (lf 1062953972912341040) (lf 14295408773)) (node (lf 12953575611) (lf 1116994971833925690) (lf 12953575611) (lf 12953575611)) (node (lf 16711950553) (lf 9298113878533520130106) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867109) (lf 936826793187459084) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 303139) (lf 136350381768824) (lf 1153035866970128452) (lf 303139)) (node (lf 6912860231) (lf 9297978755151535980574) (lf 6912860231) (lf 6912860231)) (node (lf 1892581) (lf 8855446078252865290324) (lf 1892581) (lf 1892581)) (node (lf 2056427) (lf 140748226936846) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 97867272781874) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 927848738104918074) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472298815684) (lf 8265060171711282511912) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150666052579048063144) (lf 1098994320709419076) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1216014781350232070) (lf 3490121) (lf 936839987327369254) (lf 1216014781350232070)) (node (lf 1107989974220161190) (lf 837756401773658142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728659) (lf 7379562420672666271798) (lf 1728659) (lf 1728659)) (node (lf 16175194319) (lf 1153014972222357512) (lf 16175194319) (lf 16175194319))) (node (node (lf 729097) (lf 3219847) (lf 140753326932016) (lf 729097)) (node (lf 12819292319) (lf 1135017066924834888) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 8265060184905422045248) (lf 2056395) (lf 2056395)) (node (lf 16980582645) (lf 1044925280483049484) (lf 16980582645) (lf 16980582645))) (node (node (lf 15369314469) (lf 918823944785068062) (lf 1153051262549065832) (lf 15369314469)) (node (lf 44535120437257) (lf 9298023791147809767454) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 950367282642059272) (lf 1876069) (lf 1876069)) (node (lf 1153060609606910172) (lf 1062927584633159694) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 140750240350270) (lf 11208302727)) (node (lf 16040386703) (lf 954870336271843392) (lf 16040386703) (lf 16040386703)) (node (lf 936862535504150670) (lf 918834391085056054) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846282987) (lf 855758700151930888) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 3473751) (lf 140748897255466) (lf 113810124955783)) (node (lf 34638710399027) (lf 1008898685172187176) (lf 34638710399027) (lf 34638710399027)) (node (lf 679959) (lf 9150503894947532996662) (lf 679959) (lf 679959)) (node (lf 62129722499121) (lf 936823494652952584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627467) (lf 92369916657704) (lf 936856480001851452) (lf 12550627467)) (node (lf 565315) (lf 1080987065535823968) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 9150666030031676768320) (lf 16980353237) (lf 16980353237)) (node (lf 16712130743) (lf 130849266073612) (lf 16712130743) (lf 16712130743))) (node (node (lf 15503515783) (lf 837761894164414504) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906181) (lf 8265096195010743402526) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 936826794194632718) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 1153049057485979662) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 92918464454789) (lf 3162419) (lf 140753327358060) (lf 92918464454789)) (node (lf 11289920815357227327522) (lf 1080973872671359048) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573325) (lf 1008911881190768704) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057873069) (lf 6272559592575707807752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 8781695107665167712298) (lf 82814444134824463330082835)) (node (lf 855786745484361882) (lf 864791193677463606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108004269683425430) (lf 8855301948771138011194) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445818464107210014928) (lf 8560226073697495678984) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 105014166282383) (lf 109964250185800) (lf 1099008059235991612) (lf 105014166282383)) (node (lf 117111747322053) (lf 9150341752166807830558) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 9150666034429723279432) (lf 123709622460577) (lf 123709622460577)) (node (lf 1153058410315284712) (lf 1071971067906097164) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57727649128485) (lf 123158389948512) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 1008900885806055464) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 950363986388828202) (lf 15503777959) (lf 15503777959)) (node (lf 141303956250849) (lf 882786895388966932) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 8560145015501272629268) (lf 90119)) (node (lf 7046832169) (lf 837769590745808950) (lf 7046832169) (lf 7046832169)) (node (lf 8634004080183119200394) (lf 7084369471799921393704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 57731273269289) (lf 14160461872) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 900799099506311300) (lf 3178809) (lf 7674593222366639472676) (lf 900799099506311300)) (node (lf 12550824083) (lf 954875282128011340) (lf 12550824083) (lf 12550824083)) (node (lf 114912858284177) (lf 927851485944463432) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057823949) (lf 7674512142180183867400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 3309929) (lf 936846584397054000) (lf 12013756563)) (node (lf 68723839311931) (lf 1008906381753581622) (lf 68723839311931) (lf 68723839311931)) (node (lf 729173) (lf 8855337977568157040698) (lf 729173) (lf 729173)) (node (lf 1153054011597586640) (lf 8707908112678497615880) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 855771350710796430) (lf 113262785069134) (lf 8560172060188781084734) (lf 855771350710796430)) (node (lf 125908377247941) (lf 954857689606422558) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214430691488) (lf 9298086866831360507980) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 2056315) (lf 140753326931980) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3195149) (lf 855777398426681386) (lf 1597587)) (node (lf 1342130965958639626) (lf 1116999922186387510) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323595) (lf 7600923341861002149928) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608430249) (lf 129749620514876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 909820593553129611) (lf 3547567) (lf 7674728330355460833316) (lf 909820593553129611)) (node (lf 3691405351) (lf 1080987068958376032) (lf 3691405351) (lf 3691405351)) (node (lf 8855378520966094717072) (lf 1117024660526923888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856929871) (lf 747672308961034248) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3691241495) (lf 3178869) (lf 140750642249776) (lf 3691241495)) (node (lf 12953575607) (lf 954868683783176256) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 9298239979323086733370) (lf 1007691) (lf 1007691)) (node (lf 13724918087124272316500) (lf 1044916484389896204) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1368227) (lf 138551552508028) (lf 1153051260133146692) (lf 1368227)) (node (lf 15503794375) (lf 8264979101420431556638) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 9298276022413756923988) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 8781388847497343172622) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 107762877497404) (lf 11074183301)) (node (lf 15839109290) (lf 1080971125435793466) (lf 15839109290) (lf 15839109290)) (node (lf 61028197556239) (lf 9150512894450206359592) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925227) (lf 1071984268823871592) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431691) (lf 3457357) (lf 8560145025396877279270) (lf 113809185431691)) (node (lf 4362526761) (lf 1080950781652107294) (lf 4362526761) (lf 4362526761)) (node (lf 102762974726248130400632852) (lf 8855301946572114755638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911055) (lf 1044909887320358920) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959676955) (lf 3473789) (lf 1071954575231516722) (lf 3959676955)) (node (lf 4362592305) (lf 1117004867438575692) (lf 4362592305) (lf 4362592305)) (node (lf 6510321749) (lf 8265069192104676802624) (lf 6510321749) (lf 6510321749)) (node (lf 16980549861) (lf 140748628738060) (lf 16980549861) (lf 16980549861))) (node (node (lf 10846928731713944436742) (lf 1008913529518686238) (lf 1153055660864077932) (lf 10846928731713944436742)) (node (lf 99135754527527676485877828) (lf 8855337962174994251806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 14160363532) (lf 7852630117) (lf 7852630117)) (node (lf 17249034431) (lf 1044913185855340558) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 140750643003460) (lf 11208417415)) (node (lf 130854635782286) (lf 1080969471201927232) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535523156041) (lf 1116992774689718326) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 140746615259144) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 3318163) (lf 1044928579018129450) (lf 114908697059465)) (node (lf 33539064487963) (lf 102266125287482) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038938879508502) (lf 8855446061760190873654) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312604388730732592) (lf 140746615652360) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120957017735316) (lf 107214598701110) (lf 140750642249788) (lf 120957017735316)) (node (lf 1663171) (lf 1135043455203901560) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 8855355999663247949896) (lf 794719) (lf 794719)) (node (lf 16577781943) (lf 114354578489356) (lf 16577781943) (lf 16577781943))) (node (node (lf 2751782949) (lf 1135014319756378152) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 9298167906335885885470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 17181179987) (lf 7449944167) (lf 7449944167)) (node (lf 17249018081) (lf 1062937482922655764) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 9002947938064399990804) (lf 1106053)) (node (lf 128104447402149) (lf 864791188510081078) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 9297978760649094119464) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 129756532932656) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294115631236) (lf 3391803) (lf 855774093315014692) (lf 900812294115631236)) (node (lf 12013838485) (lf 1080976073842098252) (lf 12013838485) (lf 12013838485)) (node (lf 123709085556937) (lf 954875282731991116) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 936836692550746120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425477) (lf 3244397) (lf 114354578489392) (lf 5704425477)) (node (lf 173731159212093) (lf 864793392700719162) (lf 173731159212093) (lf 173731159212093)) (node (lf 8120901705) (lf 8265060181606887161914) (lf 8120901705) (lf 8120901705)) (node (lf 16443662515) (lf 1153052355618258952) (lf 16443662515) (lf 16443662515))) (node (node (lf 106113677910161) (lf 116561319952468) (lf 8781695118660283990078) (lf 106113677910161)) (node (lf 8412634141899923931268) (lf 6863008537417445982238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 9150593979034708475980) (lf 876645) (lf 876645)) (node (lf 8255332411) (lf 7674512145478718750734) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 104464342564912) (lf 1409359877)) (node (lf 15772000427) (lf 864793393975787578) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 9150449844055423057960) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899561) (lf 17180549180) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 147339658502154) (lf 3260741) (lf 1153035864822644772) (lf 147339658502154)) (node (lf 7986470967) (lf 1117024659922944112) (lf 7986470967) (lf 7986470967)) (node (lf 696403) (lf 7379535399074901999670) (lf 696403) (lf 696403)) (node (lf 1648379043718676558) (lf 765686706665242632) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 10671546503) (lf 3252619) (lf 1098992666072973360) (lf 10671546503)) (node (lf 12819325111) (lf 1135012668878323776) (lf 12819325111) (lf 12819325111)) (node (lf 1810643) (lf 7822320312737077985344) (lf 1810643) (lf 1810643)) (node (lf 136905641320661) (lf 114359947362316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1315106069458231330) (lf 819744752982736926) (lf 8781695128555888640080) (lf 1315106069458231330)) (node (lf 15503777927) (lf 7379562407478526738462) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 9298276037806919712880) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 7231889366900686536718) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3178789) (lf 130852622024764) (lf 1105927)) (node (lf 11476983951) (lf 900825489529700416) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 9150593959243499175976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 140753864646772) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 3375445) (lf 1153049059096592422) (lf 10671497359)) (node (lf 991287) (lf 819747500822282280) (lf 991287) (lf 991287)) (node (lf 9003002018649834406036) (lf 7600959378354602573878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 140746615554056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 107214866432035) (lf 1153035865762168882) (lf 1269907)) (node (lf 12953567392) (lf 1080977169931173966) (lf 12953567392) (lf 12953567392)) (node (lf 8389369941) (lf 8265096213702441074752) (lf 8389369941) (lf 8389369941)) (node (lf 2023543) (lf 140748897206284) (lf 2023543) (lf 2023543))) (node (node (lf 12282306727) (lf 1134996726899245086) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485861384) (lf 8265060166213724373022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 127557509644300) (lf 7852564517) (lf 7852564517)) (node (lf 16846282943) (lf 7674728318260832927758) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 4899020807) (lf 3309867) (lf 1098992669026058320) (lf 4899020807)) (node (lf 1369155863667154984) (lf 1135012670153392192) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434569) (lf 1008908582655885370) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930661) (lf 639585917098639368) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 936836693155233928) (lf 3473761) (lf 8707718980185845383210) (lf 936836693155233928)) (node (lf 34638576050203) (lf 113261241565262) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777815) (lf 9298239977124063477814) (lf 1777815) (lf 1777815)) (node (lf 141303419363561) (lf 8781505937789120135176) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302559) (lf 107214867136570) (lf 1098992666072973372) (lf 1302559)) (node (lf 55531042054213) (lf 7084306415907579953182) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 8855365006862502707272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8121131113) (lf 17180360716) (lf 8121131113) (lf 8121131113))) (node (node (lf 26940786663433) (lf 105564659515427) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 819749701456150568) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 950357389050527782) (lf 7449927719) (lf 7449927719)) (node (lf 17248821441) (lf 7674593213570546450452) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 90170691289124) (lf 1597573)) (node (lf 127554691580068) (lf 918841538581725238) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388872717) (lf 7600896320263237877800) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1044951123972915250) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 3244349) (lf 1071946878650023972) (lf 2885787659)) (node (lf 11946721428) (lf 1008919579315667022) (lf 11946721428) (lf 11946721428)) (node (lf 123709085556881) (lf 1008919577772163150) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127393965) (lf 738665108900970504) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220741) (lf 3162479) (lf 17180360752) (lf 1220741)) (node (lf 35738356211743) (lf 954865385248292922) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 9150512904345811009594) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867123) (lf 747675606019325964) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15101075617) (lf 131952335257712) (lf 1153051259730493502) (lf 15101075617)) (node (lf 5302198343) (lf 8264961087021922041886) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 9298276018015710412876) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 882793497424855054) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3424531) (lf 129753110380592) (lf 2483134469)) (node (lf 12550758539) (lf 900827140340645946) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 8855337967672552390696) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789159081) (lf 1044951125180874820) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789794827) (lf 3408201) (lf 936839987327270950) (lf 43432789794827)) (node (lf 105015642742935) (lf 756691608480841758) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 8855274924974350483510) (lf 1745107) (lf 1745107)) (node (lf 16175194343) (lf 7674611221371986198536) (lf 16175194343) (lf 16175194343))) (node (node (lf 188437) (lf 3449251) (lf 1099005860212703280) (lf 188437)) (node (lf 12819325087) (lf 1008916277358231624) (lf 12819325087) (lf 12819325087)) (node (lf 1728715) (lf 9298059838636526469184) (lf 1728715) (lf 1728715)) (node (lf 16443662549) (lf 90163174998028) (lf 16443662549) (lf 16443662549))) (node (node (lf 95119098552453) (lf 878307491057238046) (lf 1153051260938453072) (lf 95119098552453)) (node (lf 40136939708425) (lf 8265006123018195828766) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 116007603929096) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 882783596853985294) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 1062953976402378814) (lf 2617368583)) (node (lf 16040419471) (lf 927847087293972544) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717199) (lf 837769597792239670) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 765686706262343688) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 3490133) (lf 93462515286058) (lf 113810124955787)) (node (lf 991273) (lf 918826692624613416) (lf 991273) (lf 991273)) (node (lf 729111) (lf 7822338321638029361206) (lf 729111) (lf 729111)) (node (lf 62129856716849) (lf 8781451894593591590920) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579275) (lf 89620802043934) (lf 1044939574134423612) (lf 10671579275)) (node (lf 140750441922720) (lf 1080980468466057300) (lf 140750441922720) (lf 140750441922720)) (node (lf 16980386013) (lf 8855446067257749012544) (lf 16980386013) (lf 16980386013)) (node (lf 16712130803) (lf 114354578391052) (lf 16712130803) (lf 16712130803))) (node (node (lf 127005875314855) (lf 819747502097350696) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 8265069173412979130398) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 950357387439915022) (lf 15638241477) (lf 15638241477)) (node (lf 140754267521214) (lf 9002947934765865107470) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 140753058922600) (lf 92918464454791)) (node (lf 1466419) (lf 954873085252239432) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 918839888643194944) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429788191944845590604) (lf 8781289765007005958152) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114359947894920) (lf 3162467) (lf 1153029268155433002) (lf 114359947894920)) (node (lf 105015911211163) (lf 136350985748600) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 7600923351756606799930) (lf 2023623) (lf 2023623)) (node (lf 132507057856721) (lf 8560172030501967134728) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399822) (lf 107215269789760) (lf 1099005860212703292) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 7822176178857304195102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 9298113886230101524552) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956283609) (lf 1071964470836232204) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 57727112241161) (lf 112163273670732) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 918828893258481704) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 116009885630506) (lf 15638257831) (lf 15638257831)) (node (lf 141304224686305) (lf 1044916484390125588) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 936839992696242214) (lf 1597575)) (node (lf 127554691563656) (lf 1008906383028650038) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114947140) (lf 9150422822457658785832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 116011227922492) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3375425) (lf 1062939679261163556) (lf 11476787339)) (node (lf 134152365310100) (lf 1080980471888609364) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178546321) (lf 1135023665873649748) (lf 132505178546321) (lf 132505178546321)) (node (lf 9298240007368015970476) (lf 8560027915313891016712) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 3441009) (lf 1071961172301299760) (lf 1237015)) (node (lf 106115691405471) (lf 1135009370343440442) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885001) (lf 8855446063959214129210) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867093) (lf 1071934784021839884) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 319523) (lf 136349106503747) (lf 8781695121958818873412) (lf 319523)) (node (lf 5302181895) (lf 7084387480700872769566) (lf 5302181895) (lf 5302181895)) (node (lf 1925349) (lf 9150593983432754987092) (lf 1925349) (lf 1925349)) (node (lf 2056379) (lf 6125057700878335901710) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 855781796473192498) (lf 4630814725)) (node (lf 130303739125925) (lf 954870335869190202) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 9150503887250951602216) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 140751649931332) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1216014782356905994) (lf 3539273) (lf 1044926379994873894) (lf 1216014782356905994)) (node (lf 1107989974220161174) (lf 864777999537930270) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1744981) (lf 7527136373262611120182) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 74770817613832) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261056275651919880) (lf 3375485) (lf 140753461166128) (lf 1261056275651919880)) (node (lf 1564831) (lf 927853683088670796) (lf 1564831) (lf 1564831)) (node (lf 1663131) (lf 8855355995265201438784) (lf 1663131) (lf 1663131)) (node (lf 136905641205973) (lf 1071946878649925644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11611185285) (lf 918841536971112478) (lf 9003083092232709718120) (lf 11611185285)) (node (lf 57730333745221) (lf 7527172388865490616350) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 950373879711924232) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 1098956382188994574) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 936856485370658884) (lf 13355786375)) (node (lf 16040583311) (lf 1008911880586788928) (lf 16040583311) (lf 16040583311)) (node (lf 1071971074416656526) (lf 927841590339813430) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040943819) (lf 882780298318807048) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 3359067) (lf 8707664936990316838954) (lf 13892706439)) (node (lf 34638710399019) (lf 1080956279210246184) (lf 34638710399019) (lf 34638710399019)) (node (lf 778311) (lf 9298077847537477845046) (lf 778311) (lf 778311)) (node (lf 62129454063665) (lf 1044909887320457224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805797013) (lf 107213659177000) (lf 1044942872669356092) (lf 10805797013)) (node (lf 581699) (lf 1117015862554853472) (lf 581699) (lf 581699)) (node (lf 1810645) (lf 9298239982621621616704) (lf 1810645) (lf 1810645)) (node (lf 2023667) (lf 134148203610124) (lf 2023667) (lf 2023667))) (node (node (lf 127005875298439) (lf 878304193193394216) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502109321) (lf 8855392005370522796062) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 87970863013908) (lf 15906676901) (lf 15906676901)) (node (lf 17249050865) (lf 1153051256509267982) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 110510650499205) (lf 3195187) (lf 140753864228980) (lf 110510650499205)) (node (lf 11289920813158002606098) (lf 1080973874818842696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595533) (lf 1080969475228827712) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639757) (lf 666607514862911496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 3342691) (lf 9003056036550084984874) (lf 10134659219)) (node (lf 1126004372998078634) (lf 900819990696493110) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 9150449853951027707962) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837160) (lf 8707800026287440527368) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720663361889681550) (lf 112161125957708) (lf 140753326932028) (lf 720663361889681550)) (node (lf 125907840344261) (lf 9297915704756752678942) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441441) (lf 9298239987019668127816) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153058410315284696) (lf 140751447654412) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2751766537) (lf 136352529481848) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 1080958479844114472) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1044951123436044330) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 936830091722719252) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p38364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b54172827d1e0a0a8c15386f524623aa207dce61012e00d4054402b8cee48347818ec51b7e3c143fc804b008e3bd474384c109a23bf437a8dbf1d8a483478187f9008e3a1c0258ef50982134477e8edd06ba00ac00b87291e0a1e9433b85df0692069448881ed1d5248c42fb863f0c7a0ecc3b48379115a22bc07d880f10223b5444b892b05620c243938eeb0e120b7c2dd865b1d6d2446023804b037e2fec34f855b09a51346023804b040e1dbc0df84d08ff33b749068f031e0a19dc2ef8ec5069206946df87f9047e3adc0d08911051e3b5438682e5249e219c4358807101e21cc440827d05460a9c754892924623bf4103826ca46317dc0f0863d00ce01a43bc877309f9244673086770ff208fc75b809703423b7476283491d0e00d491e82df122248da915c867100e4992494c6cb0dea09bc1038efc92233bac782864f24611ca633b85df1cc23b1476e8349241a3c0c488922b0ff208fc1478eb71d0e068404b8035061e224c44b8899100e203c4088867125220ac11380b10b32102439484bf09823bd41c9c363072548ae33b8ec51dba0d249068f030056012c0238ef51d0e0d74260830f112e203c456892906f21cac1d987690ede3bf478286f50c8524469068ed512221fe4023829a9223068c33b8ec51dba0d2411f923b1d6d243e03484fc8cef243c02583631d8a3b741a4920d1e063bfc3d3922b0382171c33b8409072648cc25f851712220a3c76a870d24721ca2488cdbf243d19de7628edd069248347818eff0f4e48ac0e085c7061e225c44c880f102224a448886770cf21664938525f8f361c4a487cec51dba0d249068f031dfe1e9c91581c10b8e398477a835d0072107492f8e87051e3b54386890f06ee0ecc9398811122219e436586db239e3bf493ac5f10c7d49ce77a835d1cc200e477f841d241a3c0c2e38ec51dba0d243d3922b0382497c743828f1daa1c344878377076610dc44c892b06161c9416e87690ede3bac7478efd1e0a19041a685f7184a07b4754490fa41a3c0c76e8eff0f4e171c76288ad115e203c408890f125619e4938c7250d961b6c8e787691dfa49be2f8863ca4db22bc935c9191255497e20e803906ba1e9c2e384c1061e0dec90d8896a457483478192190ff23bd40238e87098248aa91dc2e5249e48ec18552399252203c44b830e921b19cc137926712191fe67628edd0692483478181a5038617642ef8efd1dfe1b6c10387a717fe2fcc60187f90e0d13465fd84d1180103ee07d870d034622a44578807102221f4495827f059e1c9a906cedd2472178c906823f24be49ac762829505223a1c76a834903460c244498895100e202c43e8875248a0b34137526ba4723b141488ed506920b747758253049a03c475481ed054e2b3c1918ad2a4d3209c933c93d10e9483691c85e31d8a069490c81c3052a0a440088e871daa0d249338e611dea069416d82dd047a3bac32d82531dfe10dc906526783460c24449880710fa491415282cd1dd62fc418e8bf2a4733adc0d08ec51dba48e49278867100e224c1a48308a4733adc1729238a4cb209405452639e02097c73a4915902e2452930c93b10b5483620e920ca4bf3bfc76286cb0db6473c77e8f0524bb17c43ba863ca4b7102405852598dd63c1242fc80f10bd23fe2cd881711fd495e34c86570cb2150a92ac85b127621ca0efc5bb0052077c2dd80290ece494e09982c2a4a321cc138524f9cc2493604b8222a4972174924c93d10d1491e16f8edca48b03ec13d524391260c22441c811110549060a98300a47f398491ec0970612088c91dd229112548e61488ed4a46f02a41139235a4522092919c363009617941c752318f9a3c02917c363009617941c844d18a321342916c19f039148ae7308ef51b7e3bfc21b841d191e157c2694927924e48a649d8866a44f24f443f400983460024027827f0546078221ec4ef058510de21e8531086d48968f8816aa447244c416c8e71059488628b921f8abe133a90ec829243724bc4565219834a012c2f281c2a42f243c90ac92f10a5484e33180a5047923e640788f90b35484633a88671276242a907c5e70c2548360788aec8d47154c28a85848d3f1a7c2cf86a2a417068402b81ca969f252c4224b3fa4162cfc23a8467169d482e59f8b3908d62cca783cef71e0e10747314b3f967e2d142378b30a413014c2f581caa40f087410a85d90c7548160df81170541480e0a89201814a150a2bfc70f0baa1d322bec57f0afa1f4c29e845a9177248c45d51ff8a3612742c24645819247d2321c6450b3a190a8fec4b70a2a13f28fdc1f103ca3a7a8fcc47d23ef0ff422e51f5829a05fa1e8c3dd07a213f28f9c3050f471e8c3d085ba82ab05540c383f182ae00a21f5c3f109d60faa32fc65f0cba150a8f8c14f02a200a28f7c8eb0c37250c46846198c36163430c51ed928623aa10dc1a5034e086a8f5c3a507fa11ec22e51e984560c0a8f3c3a508c147961d2848308b9478e3cf87d6a3c31d943cf87db04ae0c0a8efcea503ea3b1a17fc56502d90bf617f854105f905560958155030d47762ea863a8d2319fc34885baa3b71a0434985baa3b305640c051d7862e47428eac5670a02151c2b951d3829a06028e8c12702e9473e7808eff0da23b128e6c50d0add472e0ce81b0a393472401b80311cbd472679c802d1d35) (ReplayFast.packedGroup 6 0x2fbc198926785020c0292cd2670eb21c544e989d5095e496428092850282051c5f8927f0f3e300c8ea88eb0e621d044a188d11282131c3d4810b02ce158c5fb867117fe1f943e986b18d621acc2dd52858ace4754941c8e912962114940c12102e949fe3ac89d313aa1e4c3ee85650f7a1f4c32a86c51da949f64a588e8864b0c9409881808c8b04bc322527b97f61cec601415782ae030c0bf5279832a2b3293bc8f3114549ce28f86330f051ffe28e87fea4e3158434587bc8fff065c3ff52678e862fea931c50d0ae549662a7854718061fcc5fe524f8ab2161a923c3a507dd48fe4a18940a47715ac18a814702e91ffe2ac87ff0b0d48e61e788b791a2250c45b52378e7a300a469c93711a548c62578501098e483e8f791d4907b23444a1883ca41b0cd43ea51ed8f3e1d643f483210fa91fce28e87f2a39f17c43e94f03a3da250277fc7590c3a16ec3ce86b10fa53bf614082be9dab1cb439c85ba9d5323cc42647f38aae1fcc2c3493991e223cc49c429d853a1e040218e9d8bb2070a743c5190efd06c601f81b09ceb145c2af84cc9b7f156c1be84cc90b701d442d893b103517f62fe85fb09f921a63cf88678eca1f52034c1a70bfa01a2429c22f0b75210647988408f43174c31e459380563a740ce8ec503f2214c427893b10b6219c7548e871dd61e8475b82530b2639d23d0ce871dd6219c7548853109e24ec0158e9d1d8a07e43d0886924c5219e7438eeb10a6213c49d886700563a740ce824d04b609646df8eb69d0f214c428893d10ea00ac74e8ec503f20d1c136487d84da499c428485380563a7476281f9100d028e0518542901f21f442942b583561c4415a880f03c136fe7808e75115f193c496480780563a740ce880690d3015c0ce8869039616342ca81af115e24b2434c19d10b6217449d893d109e21a40d7858f1259201e40381ac80c3018427e457d89d613b42be4899923222624f5c7930f7524b604d822692571d74494c51f0c721e02486c5650f7524161ae841d06f522be914884e9137498442741b3833a06ca268c6cd09a121fe1d48028902f0d742608378901f006c146480780563a7401b8e608f4317bc32789ea8f0b024c054430b8d961a620e4c51709f90576374863e80d301a40f0402b805606d476e87a11d6e05743268eff0bbe193c78086470b32163c01581c9041e3bf476283490f0a3bac16f92590d363c143d287b706163c0c44d876f0e4a205c496478583921e8475b815d0c9e096c780415d805607241078efd100e179c7808edd02ba203c775477d8efa13b43c248079dba00ac0e4820f1dfa078c7628349100e0a4478185c10ede0574775880f1e021b541378613103321dc408c92f1209203e12d81c882bb1e8475b924702b9201e3d08eb71daa0b940aec02b037a3b140e48349041e3bf43d08eb70342078c1128867100e21cc449826f06161b2c36a86db0f4a3c0477f86550d35056e0ae815b0051202e0d082df068a48f20e4c7a11d523adc0d0802b03c620444078ed5054e072442e880b10d221fc76e82e512561664112480f90221e847548eb7034200ac0f1880f1dd60aac0e4885d101621a4923924e901f3b1440788110f423aa475b802b03c63b741488f03115e3bfc32687a7103227aa457c02b043a176445786550dd224a434d87cf0d3a15843e687ba915f204401587a11d523adc0f18ec51e02193c48688af13d7068442d88670396001c113490d901e3b12421c26d24d202a2413c93d104d204676e8ea90bde3c043d08eb71022491c78287cd1dd520664038893061d204676283490f423adc0d0923e900b201400647a19d8a1e84407c3491db91e863d08eeb10221e8477589290056078c76281a5101e0a9c76a82f505223b747818819047a0954323865b1dfe473c2e387a7121920660cf802b03c63b1404f8e7504da49542c9480f8f423bac494880f013e03c4574832315c9203e0cf87a11dd600ac0f18ec504aa094c73a859310b6201c439889304de1b2c6df91ce8f4300ac0f18e87100e216c3d088431d511e863d0824f0056083c77e89291d8a03c457a82510daa3c023d0ce87100e216c494802b03c61e8404f80f115d2210c754820f04a21fb438247a19d0e201c42d920d0d960c4401581bd037624a40f18ec5034a08f416d884304de3aa443a8877041e07440e7825103a6202c4078efd0e02225448287a1054a3b541488edd1e060c2c2e088188f4327ac01485bb050e1e82906c02b03c6196c3308f010e02083c754819f055617bc0e44e8790e63a1a6dfc02b037a24a40d2865b047a1a6c16d87a51b7d3a1e01581e304da3b126dfc30b1db91e862da87a10052056c180492b833e0a9c13e4929836a00aa2c9c84300ae3bac2c981ca9223216c457c93b10e609b2404c809001922b62ef869a90fb24bc44b45938bde164a421c19f055607240e385ef00ae3c0412b8e7490331e9434d8f050d961bac37a8f011dfa1dbc9074811849a3aa23fcd25504e51ee61ae85cd09820dea218c4310852150a394c93b10f919de1a282df061119ce40c88428b27095478045918a7a10e2268c6490bce19cc2cd890b127623da07dc7b90a661f02015cedd241a3c0c0d28dbf1cc219dc2ef802b0b1e16442c985c10b9a3bf477a9219047e3adc04b822710ce21ac403880f104a220407d8e87051e)) (q (ReplayFast.packedGroup 6 0x155423e8432a50315ac940532f88da4c52996c7970f2a16ea995c5410f7d4ca649b88b8a64f1f7c3c99294a64b119c64853238f260cfc9814881925e2202990c7f10f261d6494a531f8eca1a9498ec33b0fb54a4e370844b0cce4a4a98dc6b90fa613dc0699296a0af0e94243905690cf0cf44335319867e060298bc4af09894c561cb83cc923f24dc48f51d98a324762989c7590efd4c461b583c6a61f11dc23c847118ee31d48f58c78a6130a64984829a902700344738812a3a315ac8e8530d8ba616ea970c32f25c14c2e257810b098d4c2602381c2a60f0e9493e48d791e6235a465c94b11954c161358af4a3b312dc8ec48a1896e22826dfc4b71b7d4c0e3ef86bb0fad24864918920a51f13bc27d877ea3bf1f743ac87d4a3b31cec8ec4befa172082c8ef42bd857a2502265c4cb251e2fba980d2fd05361cdc97fc74b0b754bf608e8bf0a5f7182c1e652f989f213dc15f52f787fa150a97ac79f25e74bb43ed52f186d20e5c30583c6a5df054c93352ed8d76200a975c7ef06a50af64a1893285770aec27d82bc97df2fbc26592e9864e0d3a973c76525bd4b960a9828125c71e7c18052e18f32499a96fc7e3256d4b76299853506013006257871f098d2fce3a484ce8997132c60082d517e54b6e3f0858890d30cc443452d982a6059a96bc10b02d94b560a98168a5a71b343d452d1a3e20592910c4b724414b3e195834ea59b15644ea87ef09de161a5f7c4cb18020b3c5f7488f9286223a965c4af06d6130a964c6c125854b1e195905ca58b0e5c46cc94b11b2139a961c75f0ec616ea960c7bb0f7a19542ed869c93d715944f5521f896e487a453c49b0a36160a452c8a711494afe2b28166919b248c46652bd816a0cfc0c152bb8ac61a2c95cc49908714ade3c987d4a56b1d242ae87baa56712842c452b18c1619c48b952af8fc24ab62ab85869d3b0a0414d8299022e3a72955c18d25394a8e18d834e864b0534192456f8a1211e42b7529f8bee18fa94ec1310672474a94bc48d08c14a0e2aa84950b05498e271813ea4bf0dac82f51d98aba133a8e8d28324c547362aa84970b092ffe2a087ba97fb23b45fdc937107d2fe633891c697ef1d6c3ab85ba97eb156477e4bf1822a00a25b4c5650f321eea2bac33323b1132e8e887590aea2fcc3f491ed17e2132c5fb877f09d613bc28c851d0a3e2fec5fe8bf50a8e2fe4947856724be49dc5b48147024205d44e991cc97f3119423c846d17fe2fe41fe927d8d72116a93bc31106ad497e19681810a821f524eac32d23a5274e93e8844899715d45f987ff17fa15243f4875923a2274c4ea832b09961f543ec8bf50d8a147c601862d0ef5300e3ce879b0b75230625d925e899715d45f987e90eb2474419587d50fb214cc29c87930d4a1aec3648c0317fe2fe433884750ad20fd41cb844b1196252c460841f06d20dac5fd8519099521364269277069541663cf83370fb5415e068845c959b12dc2ad84ce8aeb1d642ba8acd253a1f9c5fe818916d204843ee8c030a96228c474894b108a48ec5f8879f066a4a5c3ed505582a640be2b1816a9dfb12dc2674575a53a1f743f38bfd0fca2b343ac8efd0ae922861be84ca8aeb15d445048a38ace498a2bacc030aea0c1c94f489f8ac612041fe84348aeb4a7c1888bff0f1a0cec5f78575129621149518127247515d62a58567113e23a449f834b0aea1b743d748a197fe300c3ed87870f3e1e745f883072556152c2b39059205e0d2c45088a3128623cc4a088f10f5e1b3c2ba502f8da21b5482b90550ba61a6a77ed29d0fba300c3e287cd1dfa0c1c5f8815306060c0412b828103062fbc5b48317205d3bf694e87e717fa159c3ee8c030a961f945ff8acd0f9a1b245fc84710aea23c4479892511d6250c4a088e91296232c36286a50eb2474477e834720a64ab43c090550a3e1b6c5fa87af072e149c22552ad97fe180437086670ce22fdc2b1849317ea18fc1cb85d708964a4e1f9843a9dfb4a743f38bfd0ace1f74601854b0aea23c4479892511461f945ff8acd0eb247441a586e50c021e04277929316d20b2418a8bef1dfa2fc2955c31506262da45f792a982624a4a953c4b709954a763ac91d1253a1dfa952c8f311e14a860ca8586a53b1d6456684ef0a322fec28e8bfd23aa23a44a58845253a4a84951c33f16d14a86090923b253f0cd45f8529d8faa1e7c5f8929316d24a6e090923aa52706248e95291867e023e35d87d8811b0234007808ea4f70cfc3ea4eff8c523bfa0aec5f10ba6057293cc33b0fb60b0c2fe86c10b7548de36086c50b75474691b8bfd24f2474291bd2370a8e152c93d52378a1a159c2b988eb1286250491b929117e61d6438a9293250e2fc419a87db0e2a4a445f99293250e2fc419a89d313aa054c18186610d8a4a6639887410b754a5e1648bef05020af412882fca52b1aec3e952938f0e1e7c3d6830717e14a468e8928f83262b328e8d1d117fa493e28e87e7249d4a1614082fca3a34744188928517e64a363f48354a50b4a148e8928b868e40b2944c15903054a161a191d1a3a22da492c8bf30e2a1cf43a18c0317f6152c8ea88eb12862504942833717e24a1e3c683070f594a1692c8bf324ff4114817c349205d49663f4832d06a5474691b92590f0e14ac2b3878d17e2054c3a18bfb23aa23a44a5884523a2) (q (ReplayFast.packedGroup 6 0x1bc03883971246236405b813b262e131c1b4836f07821c2c49792458d521a9c2cd875511ba0abc409923d82864a0249ec93d098a201e0ca8c7d0a1a06245c2812102fe27cc4f78c7b0a8e4b9c476932917f604fc085810d021e201c63b859301ca01f4041838d18ea0dac1e48f751f9e48c61cd878501262034414480783c627c44fa84090ac6201c904c0771cc301f49124807900e39848fdc857105a02ca49ec19518fa06245c284c5127947863ae8780927b143463d854725ce23a44758b4f1196186c49e8c75128631dc77fc36b02764c5a4a5d2330541250e49e8c7500da048409d931706d20edc44f8c79124602d4078493d80da04840bf81e313e627bc1d9851f0c724d9c1f783eb18f20e541b48923262e02dc05c8809805e043403a8809103924ee0208045099924de02f84fc926b1a7c338906a926304b4014492f8ad24a4a496c7e52669248e2b493688013069c004491b834248f248cc7e51dfd245e2a3923092130cbc8f04905890a4c1a0d8c5d1036123f60cf892c91f7172448248f783de47ea0d1c1a3248923ce0fb920891cf068492641778ad605da0e3c19f038d15de2b3857684ff068c13f427d834609f213dc1a304f5072e0cf81ca844f068411342238342088a112c1a1044908a60d0822886ef0d741bb437986ba0de21bdc35d06f506be0ce81ae889b15a422644c7895e131a261c4af098505ee2b5817a82e715ac0b941798ad605e2228c56908a1112e2b4844a889f15a422741ad833a06b246dc8f311b522f647988bc901b24bc406481f925e207a404c93d101122ae49e88aa912b24f444a4851927a2142463c923118d20d649b883481fb24dc07e48e5926e24d241bc943106d230e4a188c29167252c459481592962052446c94b1119227644e891a91c7227448448b1913a22c2419c8e71065208647388208eab24643aa488b9232222a41cc9191071237e49d88de874724ec1d1480592762012470c93b122d20c649d88308eab24c43aa459b91f6166a46fc8f70b35237647e859a8a5b238c29648db91ca14b2459c8df0a5920de470852c89cf2374273483591b6139a1d1c8b3074503f641b80fc902b20d407e400d902a0032406c80d00194c0e2f581cd833e07322b7c5670add4bbe09381758ad605d2973c50d0ae3159c2b848a18a2e156c45051d78ad6475a73ac793260527560c589d48bf712dc73a42b58bf60ad23dcc03d0f7122be0d088ae87170d8c1c5439186c60e42389c4bb0e25042625e8108838706940e141e1834e0782269c4b709a5133625b84cc880f0d9c203438d86c60e321c7c363071d0ec61b283b0847b06a411e428d83560a3293cc51b267d0c960c58324a3bf1e4c8ef5213864e4b9a460c75f118147e60d4921291734d9463f417f917205fa74ec559032a4aca478c559032a12843f5858891a3034c8fc48b9a69220fc5744845808a10d241fc51d0ab21f9c950417fa69205fc57446b38f3a1e6c3598eff25321df214ec1310672061a0bfcc7d053a31d426784cb117231fc039850d0a8e475447488eb11da252c4a1893711a220fc74e82cd18b21d744228b85029a0624098817f1d2603440738c7908da41c2422c845099601cc090813f021623c4635814725020c440474e9d899622e43f28c7e91e312bc0a98281053605ac38a8563267a130a45cc0730a1a159c23c860f0aee23b449b88b9079a0f3c1cb836918f2227c63b836b099f31ec262c519099d0a76265851f053a18cc3f287830eba131214ec29d11e125060a38311250123c628f89f113ea1d643bf87830baa188c94c8c030d821f4a14ec51f053a31ec267c55f096e046c267429d89960a745c29355098b0b3462c429d853a1f74641429d98fe31f43d2829d08ca11c423b8c7918ee0e941fe85630872116c21a85dd0d7e1a6a14ec12123aa23b449b883f11d6250c4a088d1118623a44a588450a8e31fc28684cb098a04fc166810b18b20a74249848718ee31e433883f5083e13043d4852b0f0e1e349408c6b06224bba14ec7590a8e147c28689f113ea23c4311862d0eea3a746018c6b028e4a0418885930fb60a7436082850b7523c63ac84af0a3e27c44fa87810e2a1d0439884c306d20f9c27c84f1074e300c93c44c598fe131426591d511e223cc4928c7f092631dc338820b2665131626591d511e223cc49288eb128623442a384af0a1a04ec1058205098a1b9c1b486670ce210dc63b53738242048c5c2935518b14dc6246849918f231dc1cb936f86d60f229b6c56302c94dae63f8c831e0a124c63b869f0ce23c2a9b4c1730a5211329b3c3a5090e0fba9b2c471261e034c63c53638ce241f29b0c3f5083d133e3a184cea6bf0ff421c535d8c661dea9adc15700514d662b2873d0f261f743dd5357819e0564199818903054d4638f8c7b096e4d429aac33d25514d4e075808ca6a3157c38a811b099d473e3b191cea69f1f0433d87bca69b1cd4358534b8abe05a25f9c55f096e046c5f9534999024d1e16b84ca8cf719ec96147c18d0a1d1c3e05345874a13f29a1c7150f014d061eb84fca67f15542478584a67b0dac63b491f923e22e2464c94911e6232246bc8d712914cee35286e0a673176431f53378eb21f9490653358efe1e0c3988efea41b1e7c90640c9916e0f1a061c0c3019200a2999c2050dcd15ce2b38572a663) (ReplayFast.packedGroup 6 0x5fc2a3857111d623b430d8bfb098e4c5c38a8369111231d41b58c7726e604fc09c8275249a03b40678b84899f09d40bf89f113ea133c03b807d010647c463a816526da157c63b8c7b071a0dac7f044cf899e09d473d850d027205fc2a3857111d6186c26393170e2a0da44448c7506d631dc9b6814d249a2e12444c51f0c724ccc1f6413798fa320426781370276042c286813904ea05fc0f189f113ea12fc2a3810f0ae223a44768b4f26524dc463f888900ee01f404191f118ea4afc9b68c8318ee1a7c1c6867106d6418a444cc811d2622243ee8e90911310249b689351ca60b64059882711114dc624f937118e93a4663b8c8318fe1a7c3388e90a4bf047c09091f517093ffe0b98fe3816a03b249ac14102a605346358b85063205d209cc27502721a8c63d925f02fe3f8c49a8c81059e316449a8c810d4631ec0f189f113ea15642c284ed09de4ddc837871f0e421dbc8348fff112e485499e81af20354dde08b8293058207548f88168926b14743f991cd0b16320c63b87fd126a31fa747c06d027d04e674782751fc604e49b44e8f827231ec13a817f13e227d4085813b1d1e01dc03e93758abe4b424a1c283021104e613a8c7d0a1a497c4a1901113de05fc25785470ae223a4475861b262e131c3b5876f20d204e444b8fff861e412209cc50d0ace078c90a881f0362406c109820f1d1e407c09c803300a623641db8074928731f44a1925f0a8e143413a817f13e227d474785711fc601dc03e88ed17f604fc08f8123024231645c2815700520404783c33d0301250e6408c7d0a8e14342b8817f00da497c475861b262e3c1c63b88e911962d3c13a8fff12862e1292fc4bf04ea05fc4f889f5021604ec747807700fa020c8f88c7526da31dc1c6925ea6d714742ac8584a6d3046c63d525387ea1132904c0b502e547de2e291caa023151c38f900f8ae247bc2634fff91d223ac465861b262e0da4783880918ee31d42b1889f086a47dc0778c7907e602d4226494b9296134a174c2e911653fee3c987d69ff3204c46e4fef8772236241ec83d027d3fb63528f91839e09a277fc33d02a9378e0e782c2908707549294805a6d21dc21ccc6710dc109d64028c810a2605fc0f18189032a2e1463e812104ea03a4075839918f6157c9a488ed26522fec6f1813f059e042c62c8eff18fe210c3a48bf309a6145c1b48c751e53182c1e74eff893e123463a8c79072e0f343008efe9087200c73c8ecf1cce024c01a88429bc72014640819504ea0e6463d855f01d603a40bf813b059e316408d8de30e922fcc269851702d60a842a09233085a1efa6f1c1e31fda3fe47c88f29005a378a7f6c8030df63bfe0e7821c9bc71e14416880790f209b21ccc27501d603a40c48b850242065463e88051902144c0bf81e30a8e15c447488eb11da2d3c465861b17f6201c09f82cf021604340878c591dfe31dc1cc889598fa151c6408c830e3e130c1b58c75093e200c9b54807900a3204289819518fa151c2b888ef124223ac30d88e9095e09d40c48b85024215ac0bf81e313e627bc09d9317098e00cc3b587190e421dbc46c8055076e31d403a849f090e124c40d8c7f18f231dc335c39d11be19ac35386e0873315940b581410a82054c0a881750622073c13087650fb6198411e427582fe27c44fa88070abe09d408d92090b2509d64038189170a04842b5819518fa2014640851302fe078c4f889f500da04ec167811b269223a44758b4f11860e643a587370e92320c2a5901110061b2c3588ff504ea21dc43a9215112a378c63a8071035a3fb41488fff1ff60c2417382dd02e9378e28b85fb0c6e4d9c6df83690e0231e463b866726c10e6608d8de30abe32040f1900f1dfa1dac3b7851711b240248088c7500aa0e649ba87a51ffe0a84187820f112e3fbc42f81cca6eb32040f189f313de320c401871d0e2e1b2c37a86ef1fea402c80682750c9221ee47f887aa6d313841e35365969e23a42bb53498a2615da99fc7930fa5426e1fa844a900f06245c281210ad6065463e88051902144c0bf81e318f6201c257854700da15c447488eb0c3604ec98b84c706d200cc38f876b059e236462c839500aa0edc03a8c75103a0fac1f48851112a13b427781ad061e426c7ff933d851e083c160533585020aea999c4f70f0147de1ca839718f203448fb524586fa2022918c1cf05753c1e1b4836b101231d249ec4270a85202631c83ea900b05fc0f189f313de06240ca8b8518fa0484286893d01d203ac2628c7b1012151c97388e911d623b45a788cb0c364ca45fd813f021a043c77f8c772666201463a836b1cbe39cc91883c8900b31dc3b481e313e627bc1d9849f090e147c31c83ed18fe31e427b839507ea1e04491844b0e2a1cf405c80b70d52130c34f880506e63c1c48086169dff27cc4f784090926120463a8c79072e248c05c80b7100a209443980ab04da3962404c50d18f6151c97388e911d6186c9268c772666202477f8c749013232c5a784af024215ac3b4817f03c627cc4f783b3093e121c28f863907da31fc63c839507ea248c46c844b00a202dc4049317098e0dcc1ba870b24894cce0bf9293043e18e4983c5d707154a4e0de81bb072549362a392e711de2484475861b11d2232c5a784af0a1a04842b5876913e627bc2b184930902126463a8c7918fe)))) (q (q (ReplayFast.packedGroup 6 0x156c56684cd0e2a0da440253a791ca4ca4402524d8ce2493420f468592924a94973467b8d0a19ea9d2c3f511654e8e3ab8712a74314fc21c539f8bc20e429cec39721354e6e2a3850108e60dac09c46738ce6131a9ccc563113e0ff49cbc3910bba10e29cac1872727035406d8028a723158c0b6538fa3de1efa1fcc3f907ee3fe29c6c7e50eb21e0a94bc6bd252d4e2e0e8806aa713274c2b853878fba1e4c9c2c7590fa54e0e31785baa7031b24231537f8bca0e4a9bec2970afe0a829bdc4e308994de6234909aa6ef0a14460537586324dce0a392eea6e31804373536986221a943ed53678d8a1b0476a53638caa1a729a8c31110854cce47086aaa61f13dc231530b8f261f7c63e52e18d8a17fa96bc53d0f7d4b4645d884aa4730dac2a69239262d235e46b87a8a57f15640b4449b8936156428d85849e0f04c4783483d907a131a93dd3290791498e1e783cd0982498a92fc7590f01493629387a8a48b159408d816aa413144438a84d306d21dbc1e751ef8a7a10ea83ec1d70ece17fa7ffc765067a1f6a7f7c79324f53a460a987991d213f9e02c80869fcb0cfc7f0c79f0fa93bfe25f836b02ca469a748c7bd0f76150c2ed86590d3939ee38a930a9ca70ffc2dd4ddf8672378a641c761050a1c4a640c51517e531fe3f0879318fb1d9419d87d498f7054c9704c798082021a63bc5d523ba16a43a64c758d92117a62cc3cf116f22dc2614943825a250a574c66f0f5104de09b8ae897e34b0c3e94b858a1a182c1e783cd09c6138409f84c10ee1115e32f8457080d27d61d2845c93e7145c5f9493186d622223fec4010869133e1cb844c82cb01141c64137826e23c40b2413782ca04dc26787fd18ee31fc23a8c750ab247fa468cb4f241122fe09989308ffb059409b84650aaa133c2c487eb239a13ac93c8c7518fe11bc4688c78899f06540b2417f8a3a1ff42c14165826e11940bf8c7d117e31dc239846918ea31e4041816501a603d20b2c13718fa22fc63b847318ea11940bf8083099e18dc2348c7902ca320428683eb06d24d9c28b8c7b1112320c63b854903122e1407880b50ae604842b288e911d62d3c30d8173262e0504085816a93e30e4c2ee85e10f7d231e5a788e90ae522fe09b8c7d117e31d42368c79099e0594640846507fa14344f889f50ac6227c21c83690d16320c4448c7b071227cc06680c70052045491248bf82fe133c0b28c8118fa04dc23280830c6e0fac1b4837d18f614344448c830d161f7c38348b98e2a1efa444c5470e3e4754404d1ef0985133e63e88b9026d059663e813708ca05fc4448c7f0c6a059464187f10e0e1a2c63b847308d231d44048c7882cb05fc09b8c7d111231fc23289f113ea133c45f807700fa020c63a846d08e631e463b83fd0ac6227c8f8843901e6059434380c717e20e4245fc13708ca03da444c47908e231d463c80831111133e63e854b026e11940bf84cf18f222fc63f8635101231d42398c7707fa231c07289f38d72117a463cc7d0a96133c63c813708ca034c07848bfa61e11e40728c751113147c31c93669013020c28f9366899f143409b846502fe11b42348c7518ee020c404924506d231ec267887ba62e19ce30d88eb0ae5133e0bf8083026e119431c851f07de0ea4404838113e227d408584518ac6489213ac87b04d906061b59317083e231c46a4139a62e186c4758570826f04e413a817f13e227d409b849d0942122c63a8c7f18f214441cb84511902182c267806d00ee01f407383cd117e19cc0c0813f023e048c0908c591dfe2e120c0c9f113ea042c0c044cf827204dc2508c7f093a31d42288c810c16122c63c83970a22125c63b8275099e22240648c7b0a2a4aba064c54d06d6032498b488984ea04e409b8451099e128463f849d092e31dc641869f0ce241f47f3857b18fe31d4640860b20e6320c9a8907b0baa47742d4866b82361d32267c4a1092e133c09d8e90899f155c96b4451827204dc250849718ee09d43f9869f0fce31fc3f99363190506062ac92d0826f09d463e850d026e4d2447488ed11962fec2678181027e01b43354181823e138c091812118b22e1419e8765030a060405a80d10a8231e422887da8cd704dc63e850d02724d244768bfb099e04fc4748275111215943358b8513df05340b4466b826e31f42868139269223b45fd84cf04ea23a409f888911de2484475861b11962d3c2b3817f03c627cc4f78e5318ee15246ef811b18f612bc26393170e321c843b5876f00660dac46c8c7500aa127c243807518fe31e4335881a9bbf159413a816c91131da463e85671906404463d811b1bbe3fa440186fb093e3f9463a876d1fdd133e09b813904ea05fc267806d00ee01f40418c7d0a1a4d244769329021631d43b489f113ea47c49ba936d257e31ec1c68c7726e20dac4019066899f4dcc0858275099e31ec2af8889170a31ae0a68164912b04ac0144889899e31ec2af810b18fa04dc9a488e9169e09d496c8c6b028e3ffa267c137059e316426793551709133e13a8c7d026e04e49a488e9169e042c4658e5305fe31dc63e8139026e4d24475861b0ed2143409d8894826f31f46408137099d11463528450899f04e449a88ed17f6143413a84cf00da039c92f813e899f133c44493689ca7124c2408c7518f20e5c7f18922926b14342bb48898a1a) (q (ReplayFast.packedGroup 6 0x11fc3438387086552f61f085d7008a0e42a5dc5d30bb61dea080c50908da15c204ec101013a00a2a3ec50928f9274e284857689a316fc268478f89aa138c2b889d302e9137e26c84df0f1e051c45954b98a1e182c9d354b78c5e1e0283cc0450bae0f841c750758cb6177c11f869ca07341e481c86db20e952d60758434a56b1e4c3f192b4a967248447754b18352069412054af876618eaa4bc5dd0bc203ea752cea503fa07c41048e949d4b525c10181eb1d49525ea4b8e96a95b010404554ab854252a6081828ca94f1ba43d054a581020d52a51caab0c1629eaa50c01d003e4b0aa4fc15f0a85423e0f581f1211d527601d803f006e3c92878c2e521e1403e280900ea9371f8c1a850eda1da0bb416e90e6a1db455c17290eca8271404a09549988fa160aa4bc1f721015256a1991ca8aa7154c28a8586a927062c4f7421b8dd2086aa48c5230ae1523e2769290a91b1f5c3ec87631805522e2a48570a9130cb406140dd8a9211dc2b840d781ba035c01454878e0e115437f5485808e012c26654838abe4a9aa40c15302d551fe96185bb0d8a1f4aa13d42711d551f62a58570a8f720e408854798d92478aa3bc5330a6a0c0aa3ac3a508aa0fbaa2fc405005136fe28b8dbe87e31964203416d8abe04640b6418580ee04be06580ec8187517c061945f030a060c09783f0a8e74b0c3ec5471818a032c014546f82a2053ca36c07d00ee00a20b1c1630a6a05b2a35c78d0f5951a60a68162a8cf300c964c7d525921f5aa00c4ef09f20fb2977d40125dd51961d680cd08b9518e2e291cb1137226c0e55431810650c2a30c257030d19ce2a38672a8bf04ac8e9545d8ac21a5c3de545b8c2a01d4a2cc821120d515e22a84a8a8ab11a4a29c3f5089d514634687bca89f08ac17e544d8a7a1f5a44ac12f1129512e0678182a88b1554a2252c58ad24b12a24c6bb0dfd162e28d849d0b15511e3059076a88b125c2c454438ce21e343d7544180da0fa2a1fc36b20cd50f60a784070a8550ee19587d891b7236c4a4543999b60fd46705437847a095ca1ac79d0fb550ce90a8828a86318dc24f83eaa85f1a34125542d81fe04d20bdcb4f01da02d40bd542b8a9a131aa14c5f50be613f26cfc50d1b3d509e4618422a80f1754a03480f88f610d2187c80f061d50961b59316a847026c111542189121622950c5592541507e28d8586a83b0f048335249a49221d2a0dc49301e150660a992e2a82f0aec1478214870b0e1408c85faa7ff4ffc1f35415922a19d2a09c9d312c1504628f863307cd1ace3ac87d50d661f627f6c0b51fd9503e24c80f0a81b48fc42341818a060602a05c09f005150262e68ff8a80f174c07d540587fa500e0708462a78309443ed48ad8cb622b2040c137032e0202496c765011d02060408137278224b29a6d34d0fa54f0619587930fc64f043eb53ff808a0e4a96fd3db0aca1f8c3c987bd0bb6054c19091e306064b7c32a81a909e64b0c9eec3670a8524b6496813701024f7409b81930eca0c9c57a87ed011d4f3635d91e2a7930da421a53c7863a0d42496c137010224b419387590fd21f649e0c1930d762bd2496c137279202049ff93cb026e4f0409b8193125925862a38570925b12bc2b591ed0eb24f1c57c896112c64f345758af515ce151c3c6814726ea211c5a7883711d20fcc2b8846508da2bbc49686b909d6116a9ffc19327fd50064e991d4a7ff1fa43ac927315e9020609b819701014f7e312932c81034f7c04053fd8c5e1df2040c081278e04da9fdc32b0d921f629fcc7830faa1f643a093c58be2300a5c2c4fb030d02069e28137278204dc9e480810326475447588ed0c3623949948bfb0a8e2be4575871f08f2131c09d8b84a7ef076401453ef8faa1f649ea87830f3a1e6c2f885d50b75114615081bb08a14f1609b93ef278a4fd619387e906a14fbe09b93c5032647b49f753f38d8a300a9f8cc030fa54fbe9e093cb279a2b9c8ea93ed86324fae0a388e927d32d3c9774081810204dc28f84ef09da4fa419382c3026e4f9c9e253e9826e147c9eed3dd2799020604093dfa7be04da9f3c2d7039e132a9f2c1cf042d4f8e0de82168c4f189c31885baa7c3074410a53dfa7b6484c9e6873d27bb0b3c9e253db8fc627aa9ecc6550b754f5e19587d4810304dc04093c0a7ab1fa49894081826e02040c98af8a7a71b2413453cf8022114297cd21d06ed499e31c87828cdf05040b5457f8ac6150a040d3c9026e4f1c8ea88eb11d2159c9e793c511120b3c16b8369279a132c3b28137064e210c2a7861b278a1c7c263810b279648fc25793d501024be42bf8297041e0aea040c54f247e12bc1d98083010225844b191f127a619bc573878724cd4be610f83ed05224be29ead3cb05360a040c98ae727a71e340a387a91166199c33883f315da4f462b1843aa79f04dc9e793cd27a20c9c1a853d18fd204da337d23f0c36153c26184c70f5a1ea401e83090ce219bc44b921b06ed4f3e16684cb0c721d643f48782a79b064c57253cb8326062c55c53c98a0e143464d53c783262bca9e2c19315ed4f0e0d988b110b14f060c98af0a77f18d43be53bd8d861afc2dd53bb8bba0e3a1d8c3b109f94ee61b591a6a76f25143d453b5927e1ea29d9c78d11654dee9bd8172a7631f9c98953af880210ea9d6c79f0fb54eae1d2845aa753) (ReplayFast.packedGroup 6 0x134aafcc1a5052d57de2398b3886470c8caf755f5a3e2560a96fd2df059e484c5cc55f3abde2b1aaf8c54102d5579e0dd8214a5bf484c96f95e6abdf064c1a755e7abce57b61678ce6abcf57a4a4d83112bcd57ae2b2811b0e92252aaf4c5491145579e4748b4f2a8a0b3c65b55e58cce22e2af1d5cb07195786305860d15a9491e28d8483248d577e822858122a94c1698284caa8ff15643f087930f7a243434086930e6a51faaeed2370fa5576eaeb904cabb319c429255d7a2fe16048b55335865e4cd2acec5590a2a5672aeac41d22414ade3f092b6857b1dc415e87a88c4318843158c02aba71aec19d8268aba311d459055cf866a1e7c8f455cd839e22fc1168260a3d3054c8f455cb822e058aae4c15102d143be0da8214a1bf437c877914b05ca456286fd5c921d20b7486f55c985da0b7c8a255c786ca12e427e543d804212f4a1e5293a526087aae2c0cb27170ea49c555638a66558aae1c151080a029aae0c1ab034e0b02adfc54102d156f61d4806aab77175c1c952f5866a4bd4906514fa1f6453c1729170969b11dc2358b4cab7312bc2a68836916f143c2a8836b0e3e22dc1e355b788ea182c91c53b3828e4ecaabac5052ae956d615082970e1e0a324d8c26b099526be4d789b10051273e4e789d100513fbe95684ed1fdd56ce80895b18216058aad7c55f02a6046c0b355ad81a627d624389f497ff15945ff9582a99b1564a6655ab891654942758584aa4b034c3648460a99b145408d8efca84b1534a124185ab060bfc0c2811723e1510e0f894cca86f1544a21409f813e50da498c509126148e628192388193140c0644d67834e54926b1cd631acd49762ea925ca01f151c8074d9f8a26367a444c50111114ae62b192b881fb12d407e4815896a20521d1c35f074516262ac8588a94f17c4a5354998aaa52629d8c56525a91ff62b187fca5cb0cc497241b18a3a4ec20cec19d036123ee01c88faab4b14042a38138a59b1564ad2419183224b32322c1890c8956a614488c0a8bf118422f83ad28bd569e2b7847911de248437347d78ec61d7c60186b10fad072625b81c889bb11b41cb844a88af2d3c2b5878d2476051c26e88b28143150c0508456ab4b06548ff55a385420a5c387874cab430d8cacfc55f2b3b046c266559b87ea35baaccc3072885565e1a39154a89706240a6944a831f05340c755958fc6562248fc073123d564e195949aab23034c251558f88c6128aabcc36306ca16ac2d185172af156360c99586ab17158c0b4558983260d62ac3c31d069d1a6e2d885a32afe1a6cac2c36306ce158c24c8434ab0715940b455818a32520aabfc5632ae54b8e0a9832125c555f69e88a8caaf748fc3d4533186c60d9c998443386c60d9c2aa8497086555e61f383e9010618f2864d12903da4322abbc497086955d638f88d6aae70d8c1b3843aa35f46b489486d1235d55c62498434aac715040b354a3a9462a9a47bcea52ac623dc84481fb1d5555be2a0890c85ef0bdc2a1556d8aca0d9c25c81530f32150aab5c79306ce12e42b2814d0a8555a6246956786ce0d9493e5565893e0212ab1cea51d8e42540f490b8a8230d8c1b29410aac3157c266555f8a321332a09d41302e9557609882c2aab706d410f50c3854e430aaacca5506d62972aabc1b50531247e2379315123e1b9aaaac0c7080a11729fcc7e527094e0ea6286990cae1f4a2c4c48b032a162246bc54f11ae131a3d8c625270519762f8865d0b751eae28e87e70eb24fe49d845258f5614943d850118a164042aa9c5250a564742aa8c07727c1553e6178c290e3e30c2180c28f06015536089802891e706ac0d483048ccb19942dd419f833e23caaa5c05d010955260d4823d0b6200a2a94c0372a51551e40f886aaa8b051c940554388da274aa9dc5d92a75550642e953f904e02b2a9ed53329b554ee10980430385546e108951aaa7301d4a9bc82110ad541e117822d2a4a541c0f0552f8bee54baa9ac22d005154cea198784aa6300b4054552f8dea1e82a96c3e3011154ae01b80932a53542c0d9552780721e12a92c5ab03ba00a2a91c5f703c154861478240aa3f017402c8264a7ef08b49fb551d976a0dac5d7551b8bee546602e81e0aa2f192433a551590da22641845513a42a536aa88c3b30945543e0d581cf03a252a42da802885d30b9c174550d8a1234baa85d433015154264168784aa0f007c2dd5505905a02a2a81c05329d15406155922ca9ff214443a8270a9fb026c11354fb868a09b2a7cc64f044d53de36a85e70c2953d636b8270a9e7001c03a54f180ae53a2a77c05d005153b602b81c6a9d7015c0e55255800e4952a74c5ef0395539e36594c4a9cb1a0c2dd54e380ae17ac0e554e180ae532aa6fc29502d525862808960a71315249c454dd91c62192924c09b249209b2a6dc0370359536628f808a815700e41bb921d0155535e01891caa42f172ca6a92170ce9534604b94d0a9ab00dc8e554d387b648caa68c64f04e249269248226a99b015ca6654cf84e249a405654cd8bd6532e1389255a4aa072aa64c58d0b2a19d2a63c0751162208a6c1c097044d063e194818e9adf0e5c236844c831f063ca254d679ade359c2368d829ac711dc23884791ac535be23484731add531632a8698a987039c25654c180b652b235ac6b50756116aa5fc55b07fa))) (q (ReplayFast.packedGroup 6 0xd04118834dac22020217ac103057d08c6121907b27164f1cb0b815f0ce21b2c2a887a508121a7c17a834d2c6a1e7ca0c83030356040c11f865b04621a642d185d3042e087c02094eeac6b1b2c20487a50ce2042c9e0876525be177cb10c5d327c90bd61a8963f036a555c17a8240ac2f1b2c3d2834108121da4b10829504960202a9ac1530f3e0c0a9ebd57518930b5c62453c7a716090c83d867102160d3c193832127834f04167878d2aea338a9c5c11b0485469632d8698a1bf169c34c507b86820ad4b144f8589de13b416095c12c2d392e0e88218899b016404243838ce241ea121c243032e15640b385410fde4f5a18dc1a5053d0ad60cb87ef06b1090e1218163068258a433884cd2c6a102415a834106a20a8418d8e4b238d0c6e3d2938b0d3d0ad612181630682133415082b506360e0cb1c42b58486058c266834105420ad4725c71f05ae0e0c62442b586821334b14867102c6090c2049635069a0ad415085511c96020490281c121be0e4c9da8f8523490ad63d2869f2b9e1e9434f82a1053608fc2ef81b50d32531432b87db056a098a121c715068258a4338855104860d449e3963e84871da426687a5081258d4b10816306820d34040824328320a441254243868258d4266962902c61da43d2834d01021024b1086712c9a090c0d4963912861d9412582910bc606fc15f874d026616d4a9a565192861d9445f80292c9f0764161564d86821334b14816303261da43d280810e2a19c42a881b526fa085c0e793c10f1a1ea449f8b4f26ea2c1a7c2c4111f095886b1d9620899b1334b25c1970fde154a266c4cd068258a42af84091dfa1c549e386710aa258fc1a856458eca1f62b1fc311064e4f043c687a92c7b24fc5a79544a7830b3c65a53b58f1a4ecc9da538b836a0c9cb1c44cdac6a0d04b1496090abe12dc2048163069a3bf43a587372c7a1334b1f9609068258a4b1a8163069a10242af86711dfa1d2cb1e84cd048605ac1258541052206d4b1c876527820aea86fc2d72c22306a121c243052206d486f900b85ae306a266c55f290210242af8efd0e6e19c42a89645035205ac2a0814f02a208f42d886610fb613b427d8765099a0a3414b9219037648cc91281d100f64e2c10e80df07b22d342c9813b2015591638a8c6f2c8a59261678c62ac8b1e34b229647a81a1ea2b22c14702420b5c0b984cb2c8702d4b20c1cf04c158fe0a9879f283248041818543035608cc1b38407258657f2b1ec7a50d3e531434c879d0cb61f6c3b28241036a58e2b1dc5a10b5e1a62b1cc2cf05ae3022b1bc32b2bdd58d61a086cb2c52065c2ac81670a820d0436596290ab2065c40093d78b0e13b49eb53b38ad64ecab19c715285558c616788ff172d58be38a900eac5b11a4a45562b84620c0ab14c00d2c4f1fb4b12c32b06a1588e246845eabf7157c910d2212bf558862ed874cac3f0cac8ad561d8f261ef2b0dc55f0a8558661158262ac2f0754014560f81be00a2b00c3ad019a14fc22e55ed8abe134a9fbc1cf2b9a0b0a3ebc7d7011d4fce0df824aa5ff19f42dd443d89da10f24a1c14f12853c1e195808e94cf1c54404492d84d24fdc133431b863624b2531c1b527c924b60a9828125ba05aa47fc3270fda24b21a9c32b06a50e0e0da8080801b00341c188ff059e331a4cbc4691a9123fe006814d1e0e00341c1818916550e0e1c188fe9297046c2af818b18d523fe19295ec87070c941c188ff064a062c0a681670236580247fc55f2c010e0e1c187918aca524a1c1c32507060b3c67743838a1615240c5857311d6186cad88c00801b265c6ab8bb90706357c1678cc72bd223a44658b4f11d61e4c3b292e519fa551418887db0d4a1b246a483f5001a13746a889f31a6500363c98765169e4b9467e954506221f6c36285650a1629a4532800d0e2a137e64187bf23b604da006c61b0a9250ac261810d021e0dcc4658b4f024215242b38a6314ce1e4c3b292e519fa051caa2817306221f6c35286c91a920fd423480b70172426cadc84df001a0e743c888fe8bf7042ca404383932e2ee46ab87690f4a200caf488e9169e0b3c6638a6914ca10243b292e5070633f4b0795451aa20c442af811b0fb21f544a586c10d8a1e6c97f4383abd223a45a782cf198e29a4532876525ca33f4b0795451aa20c4408d85fb0fb21f541c193f2ac2b13b47f0560d80ba0222af9d23f0c361544282871f09865834adc480988e60dac4048570932f265c1678b99064e57ca4cbc9972bda0c8c5ae560b8d921f6c29e845f08c60e9425654358bb64b7ea6294350d31312e2a1865f189548063cf92010605312e3648406932f582c96f850b0aa215cc47588ed0c362fec4cb810b02363004090813f05ae01b462583272c27073ca0b5611836a092ab07c5510a1615cc25788890e3e583a4cbc3232c2610242af8efd0e6e1d2c09085510a1615cc4748b4f064e1d94b08814702e602d44cd8997246e1f6c13495ff83b6300a77ed5ff1df9584e5ab85510a1615cc25788890e3e583cb08d2e51635583e475923f11d215ac2a881470f1a22ccb06c40f0f51582e96f85510a1615cc475861b2c0e5824085811b18025802b04c19302c5581e1678b08ac0b157cb01c11b290158061678ce4abff145c4a555fda77a4eb296fd2df059e33bc1918b64a7a7073c9e955fba466) (q (ReplayFast.packedGroup 6 0x4dc05a87652b964fdaadec46919ed4b7603c95bca5b34b7496c56bf997a4dd467956bd892e1a8c966855926da14fc21a84390bba0e4402280f6ad771c7cb3c4425884a572c8f8958aad730d248285397a72e10d2b5bc4970d455ad60a08168ad6709dc17856b1839e574ab57c54f0e3e4a1aab1c7692ac65ab63b2833b25e55aae3a5838709a55aa61fe848108714b7619792dcad4f4db4a3780f6a0df17440d94c77a0de31dc83454858676594249dc38912765214026484d909a05d29cec46727395a9691b88c8ad47073c3b2833b05855a862859692a017153c805569f816e3fe2b4ec37d0a2e21fc03c83e8ad37217ca7441c986fa36fc3fe81c8ad33153c943505d8676417293dd27b11d907261c281c925f95a5e0a9958aad2b1a3c21c56938a9615cab48c6bb11914f1e3b293c6ad1f1b24464568d8ada08c2b45c12102e55a262a887af0a4e107ab43c3152d0b0cec822567988ea59e2a3bc22b28ed494e2349252ad071ae41985681ab9e2bc2b3fc3f51a9959f61b58504acf315341b588058c162012b3bc34922411416282854d098559363c9934eaba3597496146638cc6150a727c8031c9d0cc63b28331275952e62ee838aa92f1594a4048058a1e20128b2c36b22c9513e3a387350b75505ea3f8136846308c42069416a403217c414493388ea4c4246ac10b054122ee28d84830b05104e3b2833b0825201626188d50c3622ec49988048cc71e7c9008303080f198c203543f91ba00e440954218502555a2bec5590af94ffeae78c64881b0b5420653cd8fd64ed619a93cc97eb14545fa531d865e513a43fc36510fd2b6e56d871f15c51036b2c840ca60f30a4926c1cf2669491e2ac819525a9417e996964c881b0b542064c8189060e9428d93ff248d10362068c81059e417a7c2c7931a92295c52c934e990315643f087930f761d1c3de8c81059e0b5c20492cd032a23c42c492a1292e13b43e98655287a1a7446995cb2b920a4cb3c943f14a232f47c28c228cf72944527867b1a65417e63f8afc928b209c40e440d85aa1032469c19502c523263b2931c914f1d9419d808e8cdb02dc05c866d1ff1104e3f5808e881b10342098b2f1aaa1024966819511e234dc6af836b08ea182c453848b1a9a0e5cad880c8914f417c98390688827104c597440d919210344698b0f0ab2229c09081470aa22c9c59584af0e3e57cc3388847276a05cc1f983f5016a479459248d3961e144c2ac878d0aa22c9c92684af0e3e233c46993b3128a0fd43d48b250ce22cac2bec7eb0d721224a10857d0b0549362a88b2716421c7c965440d9192154496688f1081a33e46798cfd0e3e0dac23a94b9118a2514926440d859e0b5c4788195259a1564204813702c6572caf195c90216044c20696789193104c58794cd2b3a1d2c39b82cf08261c5408d878d11914ede33887a891930da41b18515096e15442ac8afd0eca4edc1c288a7165619c43d488c92ced4ede4b9836906c615442ac8b2102d61504b3e8b2b0ce25744a5c93b6acfb1ac43f587d2acef1564453897315fa2cacb3b8b2507ea11ac20f567b8eca1f4a7bac837108d104e0ca965a881b154480588cf095e1e349d9957507ea103c209840d0ce235242458f74acf3297452d8c291986109401456778eca15649a283a5090604cc45f858323e210142a187c508b5229e3f588a6857b1ea415e894909c222f41e656758eca0cec3ec5673821655d2b38c5d30c7510960da8424acdf1aec132566d87ea56e2b35c19f00a6216aa19d43303594d3e2b2934e8cf719ec3e056698f7e320c8ed50ef839e43baa0bc2d5282d599e08d965caccb0cecb32544f8502513ab32c76525e6598e29995f0ac2f0a842ed95a2ab6f1c7c3d6541784620b5c1678c2b198a598c5948231039e585c085811b1a9e0cec9859417001a01b404195b71a61585e118879306761d943ea8137036a585c1505653aca600a2b31c231059e331416b8c2b039e08c46ad833b0eca1da497985410a661544090851302d6042c08d94171a9e01b438f883ca69f1f7c9a79326acc314fc0b5534d819a0eb427e89f50a411f063c985650fbe1f049a6890cacbf1d1c39a9236acbb1d2c90f52f3a5e61f52b2dc11b02c55966ae78136acaf1d1434987beacab121c8f354518f261f7ca285653917e075403b80cd075a01aab26c7bd0f761ccc8ed509b81060fba26cc3f5119622cc26c909aac471ae4b1141c9917e0722b1fc5fd03c1437e2ce90deac6b16942d6863aac43168c2d5863aac2f1edc125561586d63412af9c56b028e1e34af94231856a08c29bfc04b26fd5636305836b20c154861c6838b246601142eb821e8a5b20d42965497a92e0e2a3fdc1970ff60d62a55c1512b0508c6ac98230a9530f8c3214231846258dc5b053d7836a0a829e0c1b5271752ac14c51dd8abe05aa83dc55f02363bf20e4c3a90391109603b81d5042910862108523084931260da8240869b087c10a85f723b908c615a823084871fbc19096150b0d08c69c582310e3e090cac68b54848708c49c5871f18924e2c1188715048641ec1a0840927ae0d34121907b271619c408592e927814f5e36587a50d3e58ec0da82992952548432d96210d314f1e0ec82c484630ad4118500b8a0a3002118d38b048641ec118810b0ce24f5c3c6900b25ca58e2118d3c72716) (ReplayFast.packedGroup 6 0x330a7c2c7db0d8a1a423b6c08306765af44644185a63e1b820bdd58514d103be2368d4880cb4fdc032817b0eda0b542b2965b2b965b6c0778a6114be0612077c12102f61db4b2d85652b96144cac5814f02a214fc0a082d51f0a124c041843501de0d8c05a8173169e23a42bb91d5059e11c452d8cc32ca635127c2c12102f61db40b1810b2cb61594ae585132b1614fc0a0939708ca15dc47488ed169e2fec7f1476d82f61e4c16a876d0ada1f849578231121a13b452a8a530e8e1cd4aee476d82f6596c16a96e30eda29545298d3b02420b3cafa91d5197e23a45a795588edb1db416a96e302f6144c23b948b11d223ac5a7861b01060b3c7c2931b2a92550aaacc76526a25ad2aa4c01f0309550e09095cb2bea0094013956d146628440a3954502e60c4405a93a7a1de073caa48260a63706ac0d282970532042cb19476d85aa5b8c0bd965b0a2615943c995cb13e24c6c52a8a53059e57d43b68cbea63705ec16a82cf2ab23e14305931b274e550cafa555988ee522c4768bfb265223ac30d82d502f60b3c7c2931b274e57d4aa19679284a04ec93155438eda32f29d3c6cb0ed22944b10958ca6371b2c3b48a4f2c6a56327c2d65b14ba296c66195f50edb04ccb51467b81065004ae2421b8bba0e4a032c17b27ee0b54032967114ca29a40c2406582f6596cb6285130f2615949fb82d50ad65b8cb2787df26361ef47c280650cf60e5c236954311d223b410d876d0f8212bc09088d88f831e4c52e8a5b269d086e99488e50f261f7c48687150aca1ef41e693a70ee201b4aac874f0f82086c3e9564f801a34fa98dc7df0f264c6aa55c15311e54fdeb69817b2b96596c2b286cb05aa52ac2b692cd04625b6c69587e127ed52ae16a96e505aa52ac16b8c2aa9571d94972817b2b96596c16a82d71852278c4f08c1123aa52acafa88bf11d22d3caa283112c9d5b6e96696daada70b54b6996e585ae0b3c60356e3846234f2b69c2d52da60b5c61656c585aa05ec2b687f70fc25114b6256e188d241c2b6fc0312dbb172c8e556db892e562c29f9396adb311e42bb56b98fc2243281dd6b920755b5e47489d2adab095c3805251a4c24942b69d30b02f55b461cb89d311d2232c9bc56cf846230f2348cc830d221efa9ccc48127315b360d581a705894ace07680f7016a119422647f78aae1fdc95956cb8fc2511295bd2af09da4adab64c1bf04815b1e0f79502a5170d0c94553c782664f1aafad5cb2be95ad62b296b502e95af60e786c1057608741428626aa4b0e94a92567f835606a417e5671a57614fcac5529781a64a5a9c8c5330fa9426e3c6854f0c3648fc26187a906d2199c21b505d872e119c1e44c7784ce0af603181e082f70b540bd905d1ab60af48e684ef059e0b5c66596a318612346076806d26290af60bd82d520ba356c2068d4282f705ec16a82bd213659fc0bd849705aa2344b4b871f18ee33f2468c71f0a9e144c09081472722042c41e8c0100da233c46880ee98ef473428a849724f21da4679860b18ee5af42378117273233da84dd1cd0a2a13bc16782d719865a8c61442bd82f60b5415e92472ce10af616a905d2cfe5b140bd85130f1a5b24232849d2cb6426c2a7871f05ae5b1c2068d2b0c165b2caba813b05795b2e3339611026d5b2616a817b059e5b242068cbead930b540bd82d72d8e15642128584ad8f103461256c5846234fab53d40d0f5d426e1188d3a8c6f13dc2768637213559fe478817aace3103467a505d85aa59c4b6187690ada5a9c401967f20ba1d9418887d50a82562ab53d67f2d2e59fc24c82d52ce23404b628b4f11d247546aa849914de29c416b8c3102365a9ab62c147024205cc05a80f2acff59c416a967f2d870b3c665567face20b546a1967f25ca3402b3fd5e911d22d3c2a4856d02420b543b4856b26ea55140a38ccb062205cc3b280b525e61e1cb6188031bce1f6445986c92cfd5b0eb5896c185ae30c2b38c56d02f558e6b389076ab675a8c877807d2b994fde3b4864320ee4b66305861118594a4e18c91d099c7338c23c846d1a29338e68184711a0d21162b1853f108a47c24a0c53f257124c629f81688713158c29f91f1071210d2212c4ef2d4501960418637252650c2030c06500c10c8e39b8c8282f70b3c16b817b084a561cb4b82d51a7a32fc2a588a311d6186c191442582f6561c11895e911d6186cad782d7059e0b543b483231986301c498900b111232f409d83692d810c8ead782d50646042c805930686470a0496c417b82420b3c4a084252cb64fdc1918cd9196a58e40b18ce3143e2884ac581470216045c80591f1069e233c03b831102f54fde167854b114623a45a7832327ee562c0a091d12ac70c441a753f7a7ee551465851d18a9647429fbc3112bdd109616b82cf05aa4fdc69e8cc514be29846158425026d4fdeb2d82cf05aa152c45188eb0c364fdcab18cc2a7ef152c45188ed17f623ac30d88e9169e596c16a93f72ac756c480553f78a260484ab18cf90216051c7f1c13f02e601b47f14941859e0b5411895e911d22d3c9fb962908ee56ccb2d92e9069e250465953f7846257a44748b4f05ae0b3c16a965b2d864fdc66156c3abd223ac30d82d705aa1da4af988891262402c608836919e604ecb60d4310106200c74953f78242297467c8a5b1852051caa281730622))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc3b48dbf2dca51bc0da834d05412d26085811b05aa10242858cc71986151c8ea88e911d623b430d8bfb098e4c5c02a836908e2227c6604b1583be2622581c78d0a965a4c78187ae917314f445c4ad782de15b40ef819a9283151c261467f897a12ec14645e98f261c5439a8747098648dc1b4878b0cfe1edc5f844dba4e2077c2b6816f033617a43a884db05aa332a3b5c68f1281136e2f487510ed61264285969311d6136c16a8ad695b71c7caa44ad7998632b438f909a89b7046c16a8dbf0a165a4c476932911d648fc4748b4f0a961d4426d84990242158c65e8cad028e1e349d9817307e602d495c80f12c46199c0368cc10f5211b490445e9931a1dac09086cb0812142c2b596930bd223a45a78ad705aa3f8c93d4ad78236158c0b5853f25721a3c4c4c2d5026d1dae24c86cb0ac610242859603131a152cb49898911d60b54167876b0c365524661498d85aa5b0a4c4c1210ad617a416a82cf198517a6285969311da2394475861b11d21c7c3b882d70bd1149e4658b4f0a56149c9bd41dfac4e077a4b4c0d92c1d25760858e8f2c251e2e2b1878a9157158c34b932b205d1e2e29f843a8e3b158c38e87218a8240ba38ec3630f7e1a4434b81d7243118c627b806a8c13158c1dbc10b27924c5a02ac721095e0484285856b027e569416b876b006623641db8055298e0dda2f4c54b0a1612bc600888911b200f42e185e9076a18541bb86039156240a0efc1df2c0a0d04ae78080888b47546d244238ac6580a171c8bf0585077e0c981df0c06108c17192d30a161824a4d8311059e55142228b008c132c345a49375088b11dc9c442e383be064c30184230242142c2b6856b0eca0c9c9098b1f1692051c2a48477291623a447588ed169e232c472928102e602d4b0584a916a6111416b8ae3039e0aec13486a526f2136427082e30ee2180410b829122dd111638a92131692152483d844516b5180e5b292132c0d108e0c984230c06564c285860927da2c32301c4230326142c90986030c11111625787152426269c4d183270eca142c2b58445106e1e1c3ed86310e2f0b5c5714631864e073c31882ba888b12bc090856b088a1dac41a4609a3aa15dcb6c8b5b08ca11c459e8b5307fa5562301d213134e268c1938147024223a45a7817305ae02d4b5a8ae28847064cac98b1e83bf064c1a0856d03be108cb148b448847077c285969311d648fc4748b4f0a96064c301878d26ea108c58095f30ce22c143d4855f02361c5477e44238a165a4c4748b4f0242051c0b980b52a8a0c442a588eb247e1e344768bfb1186064c2b687650c121c5438f87170e3a41ec5a08989131a11dc211960b1695108e338878d028e15ac05b80b907ea13649d98423083e1aa435384b5287d18260c982d70f5219c456b955b15d9180e9698b1312d225b430187150e3e41ec58b4603864e1d9433884770a165a4c477892111d648fc2a5834105ae1ea43c3878b0f121f6c35286e10dc6180c304827483bf142cb4988eb247e23a45a7854b0242064c58a814726ea55140b98311016a257458481df0e2a1c7c63c82d715bd2576285969311d22d3c0908b15028e05cc05a95450622152c475923f26ea1e34476932911ca064c4ae83fd23d62c0c57f86c915b6182c23c84630e3e13ac582811b27512c0e3b283fd0ac60d0436487db08c615043ce879b09f20d941d596cd0b76594c0b5811b010125762a5850b2d2623ac91f8b1511d22d3c9ba878d0ac623b4994819312ba2c0c2388adb0e2a1c7c58288a10236134c9788afe95b70b5c3d48acf0cce5844572495d8a165a4c4748b4f02422c540a38173016a5514188819312ba1c5438f8c790a165a4c47687a505ae1c542b193290ed215b456c8adb08e2228408d84ab15aa578432192090276402263cc1cf2d460aec13484ef035618c4ad0898e92bb142cb4988e9169e04840a38173016a5514188854b11d648fc0efc78d05ae1ea433381932afe31e44ae84cb1286092c1238351038206fc117822d2ca224b40ef82950f8a320a63cc1932afe0d040e796a3057609a427781ab050a18c4b089237052659740404b1583262c6c58a80b505ae31e4969c2cf15f531e6568832b12d625bc0e782bb04d24b4c387829118f248da969c32b039e0aec4b5896f0c612c56285969311d22d3c090819302e605049698b150d9258d416b82cf15a259c457d52d38a165a4c4748b4f02e614ac29488ed11ca23ac91f88cb0a9611c44918d6f089e138458892d30e2a1c7c4508b169287044c4a1555b8eca526cb0894350eca4f6c0da961105424b7c08585d3027e01b4aad56b5839e0aec13482850c6248dc2f18c798baa4f92318d6a30266073c1429237037a0a849f282150c6231e2b38c32b0eca073c421826904c6027c8778c79205d594e2b186950496179421d4845908a05aa969d2d30ee158d61fe847b275558ce04f8262a923212c5a788cd11d2524422655dd8d925912ac6c765064e1f62aacc56306fa10d293ec3fd08fe49f2aa4c5630986131c1b4810b2a87598421a527baa8a33e2080c46d24f60402077c47901dd4fde28785611aa235143058397078e0da449786a50f26232298fc4711a59265e23b899689cb1d3c27284e10ea205d465f83110fb61a94364937919814c6e3c98a51149e4d3a938c7930fbe49c27f1ccf90632) (ReplayFast.packedGroup 6 0x77c2b6816f0236066c67c8a5b14ba048416781472a8a0b5c6618173026e0c4461480b52b65134e16a860905b6142cb4981df059e152c285810b11d6186c600811b09a6330a304c2d50c112d4e352838896931c7c3d4460983be2d2409080550a1622e44748b4f0ed215b45a98d01028e4dd4aa2817319960c4405a96c12d5a14ccb58860896a7077c5a492e52d852d260ef80550ed215b4b32850b117223ac4748b4f0ada59645a582cf0ed232b45068137028e57cc090954502e6330c18880b50abe05ac2a092f316921b041178266969733d49ba8cbe969313b4ad095d0962b4b9458f4adbacc65a42537c1df2cb122e6b4985730a92350a390c47116951c7620080a68d6b1a5c124469189724f7202ac2d500a9136e2a587ae87030e0459043898c161b821c3c43b086e0ff4255438188f22caa1a6c78b02d50c6e0ec933482eb06acafc405589b6250c0ef850b0ada05bc0cd8175071201548ea85772db2296c52e8d2f08ca11c46a2889f07fa0e94a329555070200a202ac1df09b605bc2b6819b02ea0e2447488eb11da23bc30d932917f624841a68387063611e41d988cb169e1b2c204954506221a440858117273201549fb8d5480ab142c2a380548d2311e430586cb0ac6142c3b4856d0eca18243c9816b0fb614fc35286e10cce10e421d87bf09020da438a894127ed18263b288032be21f5218dc8e9069a051c4768bfb169e077c26d816f0ada066c28581212a8a05cc05a831b021604fc16b806d283611422f4ca5b14ba1db46144451862204844ae8c22863715b43b481df0ac6136c0b7819b02ea1b2c474834d070e2d3caa2831108a223ac30d83890a1605ac29f85410eca1f6c3ea86090a8e17a42499549086a1c541b186b503560c6a2f4c54106221d943ed856314a2293c36285e90d21182652d8a5d1a5e124c36284390f6e1a42228c8031a6e29c453784930eca1f64b5686c50a7a300c1bf8434870f23a41a688eb169e077c26d816f0ada066c0ba854b026e051c30d83890a160484aa2817306220e1c05a810b1802296c52e82d72b6630a21c3c7690e410d364768bfb11d6186c47481df09b605bc2b6819b02ea0e24204850b070e0ecc23c92e519f2151c16b8c11069a042c02ac055098d0d365178a3311d22d3c36585630ed205ac0a0946f25020c443b28843244a11440dd834c870f23b45fd88eb0c3623a40ef84db02de15b40cd817507121024285838725ca33e46798a33145e34042a384932a921ad4085860900aa0ff42388cf68d6b23ac30d85470926552438a812111d22d3c2b1816b028214fc2a08151250205cc21a8691062202d41c087630fb6489445f85f925b90e1e475856309a6042ca408cf919e6124c1c344d38a9623ac30d850b18022b6a1c4c50b023636fc26996930aee5b6469b846508e2294452792450712580469644d38236142c3b488e911da2d3c47293290d6a22e43058479275213b42778b152b82046c2b1954505ae0c441618b490e92134c38e82a09693073c6184b158ed2046c39048b9823636fc2b18a51149e1d94aa283110e4234dc3a487931f091c862b687a50e425ab235ac8ed2652239408d8dbf0ac6580c2858cf30c1611e49d484ef05ae5a8c608468b81a61204343c3fd08bd05d60b7856d03be066c26d850b02ea1a1cb4991d51aa21f046aa468783be136c0b7856d033605d40bd85630ed223a45a7868707661a2c16d81470d6a2994090954505ae05cc1888c2d016a073cb2095b304d2198411e91f90d8a00449cb80eb240d1ad624c88b88d1705d43458cfd05ae4934616468b876623b45fd88eb0c3623a4204850b09321ad4085811715b64e642a38387098e4c5c1b484370d16353423680548d0f23ac30d81df09b605bc2b6819b02ea05ec2b1850b0d0e0b6c58a8493117229946a88547070e357c3c988c92a921b1438a8690917323ac30d85630a162d242a3838716a61a2c95d88b92a912d4e0a388e9169e2d4a5a4c14711d22d3c0908173016a5ac416b8c288d0f077c26d816f0ada066c0ba868725ca33f2343c8eb0c3605bc2b681df0336136c28584990d6a042c56d8547070e131c98b871506d210dc34586870d1e34dc6808a6f28620a049844adb99f20b5c98346b58932158ca408cf9070e3404b3092ba870f151c30d850b15b505d60bd850b02ea5a4c2bb8465070e11b435a8a651abe03bc92283fd28ca0e2235ac4b716ca29bc6a6889f07fa1ad4a5f946525720e246018430870f046c6df8d3316ca34da0bac11b02f623a44758b4f247e05d40a3838714ca048416b954502e630b418880b5039e5a8c15d826909de0a14b2e9236870f046c2b18b6517e22d240a381212a8a05cc18880b5070d2fc60a38b5382420b5c0b980b516a52d9695d853f24890e1e38a8acd09a613b427783872d9a5a44aff95d296a75ac46184b498ac6152c3c687a90cce598495c41758ac6580c0bd8cfd09320b5c60881210ac6580c51788e9169e046c3b2816b02820e249a88174962b23a45a78d3319e6051c0908173016a5ac416b8c2295af1a5c3df44db859e136a264c4370872132496b44db95ae136c0ef8b4905aa2c52455c74911552c5658a902f0a8214fc0a08ad709b6077c28587690ada28445068b531986151c8ea88e911d62d3c30d92810622594c96488030bd222aa5a9ca0d1422)) (q (ReplayFast.packedGroup 6 0x4da2a13c23f2a75004600c8011010950963689516a8031b3ca8b53f78b9a06cc260947b10a94fbe386827ea63700cc98d8074a7db026c45780bd106621ba9eec011045a070a9e4c86510e24ea60e58007044d4e9e09891dd271315040c3537bacbe498a9b4c5d70c81027607b80f302d2058c03f807901394d9624983851b7e0df43fe81152d3a4bf29a8c49726a2562c0b1853f009210d29a8d6b72db54d3e0c491f4a69b04c4070933d829a061a0f4c1e903f642ea99dcee70782459a99ac51f0a3a12b2201c40308c54cae36a86db23894c9e1fa84af11b54c7e5bf8b7b0ce22dca98dd5370339478e1fa84690ce2509c9734fe1866e05647f091e309f6518249cc50b0c1615bc49c8770a61f4c3c89c86d322614c3e36b86d523654c262b183fd08fe5a52331c05109c700b403a44d78f3e198a1e6c4d709c60f32983c1ed2a014bce0a68690a5e30a9c8a2488d91d222341788277057d4b7619387650fd214649f752d7a26207e485752d38a3a15642c152bb83fa535293dc09301593fae02e820d01153c86a4e8feb1e4200f479c4feb806a00e47f55271829a060a1d8c5fd0761498e3c996b8a4bb05340c49582a48b1ac437f4523923a249446592a525ce15dc29184d5089548262b485492749481e1a08064a3bb1d943ed51d38ab2065c2c3516f831a474a84dc79f0fa540261e083769fdf14743f3858682ef051c18a817695af158c56b4fe38fd21d649fd4f8598065a92794c62d0c46300a783c54b25cd3bfe9b295449d231f847f749418a022502730c5032849369e377925c9b4b069ca834d458a22498a699c3b31dfd31e62b28e9098b3040ca874c23831251a2359c7e50d6530062818c58907b141c41e4bfd8aa256625f8c7590fd23c1a5b2d30f0fb12d4e382842d0dfd21fe1be83851b7e145c3fe810b022a21fca20813e96970cd48ef4acd8eb223ca390d2e723aa1c82537c75914cf1b244794a5b8d1e10ea248c68f092210e24f8c5090a0235aa4c6c6c708c5248e47494911196248a4aec6a511e70cd49d648dd8f62087a45cc1d304391f0631187828f1f2ff409f476d8456091a345c6c90d15108e0b7856d08460d040cd82d10ac6054c3cf869111e6520408b81132b9e0cd4a0c8303051e08dc0149551099519ee2ec820f253d18de3f288688c134a94b4940ef8c1203bc699460988f24c7a211d5cf084602022f6c54b0a8e369a2f4c519159914163ae82990efa1dfc2ec84ef0a3e0b0499e929e89cb18cc1f544df8ea61a9c7fc407180e2043c09f44d38e361c8c46e4451824205e2224c50d2d250e8e3c988c92cbe1b14b344375822e05aa14fc4872a49074618a8b1283770b5402a41858236477202ac4d30f2629bc0ef856500aa142c2b6816f03361db42a4857311d6186c14f8451095e06ec085942b262e1c541ba87bb0f7e1f7cb2783b30216199c0e884770a1615242b988ef12421dbc0c241d188ee142c2a4857311de24844768bfb11d2232c5a7856b03a2051c27282d7024204fc0b988d90ede014403a86e1103611242f683a283a30b3c65641bb853e142c2a485730aca05ac0a08151029e06ec26f817503a1137e4748b4f003e005c090928102e60c4405a82d713c6020c9d341d18aca05ac0a0850b0a9215cc4748b4f25021d943c983110fb61e4c362965f09bd06ee2b2816b02820a7c228850b0a9215cc475861b11d2232c5a787930ada13942f4964f2dca020c0dd850503a228bc9ba8a0c8a0b28cc9ba8a10837706ec02683690a0a1c5415041d18a1615242b988e9169e15940b5814125025b9423b814f13e623bc49088ed11ca27c491286092bca020c18894712b8a0744a0082690c024cea304c50b0ee2180433d45e9893e4c9c31b96e488a327cc28585490ae623a45a7879319f255147f182d70bd10a7e28585490ae623b45fd88e9169e57ac14f810b0c124e6cb5f8cf32a8a0b5c22846098216142c2b988ed17f623a45a78cf92a8a048416b813f06223f8c5b28c28853f15b428595eb0f82593c2a486090f1e06ac0d28a5b149e299c14f460988ee142c2a4857311da4ca43b485ab14ba29444ae82d70c12278c0368b4a8f1f15940b581410ada142caf587c12c9e11dc2a4857311de248447693290f2622e44c6895d0eca2fc4305836b10120f1c38a878f0f7e0c443338b530fb52fc63b2814111d22d3c3b4928106221f6c36282d7184651bc5a5c1cf240d2636285857311d22d3c67c954505ae3f8c61481cf28de579a45cc16b02a214fc29d814108ee1da42b685210a1615242b988ed265223a44658b4f244a22e44ae8765117e4d3427e8395131a182c988498d9a5a4a049b4937892bb11dc28585490ae623b499488e9169e5afc304813b273522e6285857311d22d3c67c9545290a3f8a3e0c5490f261f7c3e0931b14ce24323b6c16f0ada077c0cd84d30f2629bc2b2805514aa294c9a788b913e634ec8ea88e9169e2d2c3b682d7184922e62b6964f0242294c52a8cf50a161da469596d911d223b45a78bfb1696551416b8765062230943ed81cf0d8a210c4ae8e61240d18261b58f2889a70b540ef84d3131a34042858055117223a45a79375199623b45fd81470c12042c090928105ae04fc1888c3116cb01b4b09498d83be134c972898c89a70b5426986090a96142c085969311d6186c60088e9169e) (q (ReplayFast.packedGroup 6 0x30c5c69525194a0b3c6559551098a327c9778147291155461678cab01862e3418c831718e647b409b5525a49e0b3c655548998e647b4980c2c9026d0c76ae5948881872be40c48a031402572c06142bb867e512a11cc31d06820a0495182fd0576020411c823703b2076c9805501837641c2a6ec7e5114d51465c6929d03122be2927d24f032a2be2a26c519243d236e46d943699cf41740368ce6921f04c43ae8dde81c70cf4b22401d803a008c0718b268763243c1d84aeb95da11cc57553d58a9e4f52804c033201150e600f8027026a571a9ffc32705854f7e3ac851f1e521e0a9eac503098d4f162498438a64b1d64a4893c50fa9420e0fe9082990b32142369324990b32242348c84a72702ec4198862a6f7110445953678f26150a916c2a72459073602985eb03ee0732309c5eb00ae184a959c0452775499e0168417201141fe83f876f20ed47fe20b8b308c07180c30c51d9832a1fca8e6d5df22b505569c98154a337035444a4c6b821615640c68c6aa0d73c041e0919aa0d341ac83486cd20d937b628f875d24cd33be97e91d897332e647304ced912a13f2673c39707ea4aca672c56528a1336e70282a71bd9334670387a71c25331e3ca8c828ce71c7c3394b99919e232c9ce4b658a321d0c9ea4b09a89a2d922f4c7430bd111f62aa847d0869288e3ac89288feb50a431f4243a6ce4e1a04ecb090fea13b41218cef14462e6404e8ce7032a4aba04ec7f50eb233b404e8cb783760192512c0cf269d288e1218cef1446289444640c3867e030a3fac7f51732090c6778a23144a22345844c658e7a03ec48694bf27be1df23faccb70fea339c6328ced048633bc39e89ea98cb02746324cb78fea339c04e824319de1f746768c65837601945844c0b88465a5a3fac24319de288c51287930fc24dec3e9424384864ffc65b42439612090c04e8cc7031206545cc8ce70653051c18a91d08487090c67684c519ca153c04e8cc7060e1e341948b990a0e1fd4673857311d648fc3d7866705a2302cb088c648feb053495f4329848633b458484c519ca153c257809d198e1e342b58147062a4a6c8e8884719ce20dc2ac851d0b0a473424594388487027416a8cc6813b027467783291732090c673850d2d2623a45a787f506225514a6e47f5abde2c2204ecb090326027467687f506b1027658481932cb6090c1a091ff19a202740068cda813b1594584819314462894249809ca3ff33942b2824319ce2c240c983b323fe336cac581630a7e572c085939727b61194b1751ff8486339c584819319c30dac23995b12b49090e12187fb19dd090e58481930ab247fc66887ff19da0ca45cc82432c961fbc65b8ce5288a1624257854f0e3e336c670967d07ea4ecc46754dd863a32daa63c14723a10ca6584818b0652288c51295cb01854d1628f9344a927158ca49538f8ac21a5c9c7549b8ac624c421d53918eb24e447f753a98356069c15d50098b864022905c1590f3e0cdc18145978016001c153827f0b2e0732493c5ef0c9e4ea2392c2e50e1a508c493872491fb4984914920b0b2a23f2309c1cb29ba184a879cfdb1fa20f0473b4eb7a1e60f0475b51c9806647229e1c1bb04614c762e986988dfb54dc37e51f9867e03843ed853d0a82118c27c8186814747e432d80a304794c1639e93bea46b0c1c638511f862e0c5465c511d816248d411343c7883e1b341e350b58f360a32847c2d51561312e13287cd04c1300616a89fe96b72c8c1188b2c96b34c1409b4b57957e08c45914b55862a0c5c6024b41a236447c366911c966b423c85a4b27834e06a41324b178f8a312a1e8c5f328520f441c885190c852c1685081e721892bc68c1876f22f12b0e01f93c306ed056e014815b2c55263e1b58c0093171bc4a9b488d83121914afa4055911a2d64a63931d00a9252623b92e6911b091459391ed00a91826304894880ab01545aa8245056a2c9a1aac32b032e0d5202ac05515860914593898b031609141a78b2680ab2c5c0a38245164e262c44687e916b2526c5ad91d106322c1402a92e8931709141958b26911b09141a88b26811f0cb43f6808f09f62752390cf03291515be47495e8848b5494122898f13162bc42b283a2848b54045ab959916aa2d6c2a59681162e54943c683070eca0cec578856f11d648fc5fe8b41111a2b0c4c7898b02620cec3b28721057e0b0c36086c5050a094412285ba911b23a45a78147062a48ec08f888c8e430cec3b287db02624e9c16181db049e0914601456fa5ce15bc3908477166a1b24b1a8b40aa03540435d9550ab3354944c7898b05aa543c5ac555b891205faaacc1b50f62085a98ed31d15e148363ac87e7241955562ac818d0b0d55463f2949106765492a9bc9190f364fe2a92c2c91609543e19d87aaaa0f0cec8ef550185aa2d628b7c13122dd4d3619c934ca9fb142423c86e7124a4a94b6c54d582625a8a748c18d1d21531e1678b04970b2e143ed41018a120e5c08054bf8e82174c3be424583821a54122549d88d2522c90488e8a4ff4a2c93f54918eb21f62332c4b9097614dc29c8664902f173440b54858bae0e42936c64d29f9205e260881724da1caaa3dc4c1102e49b43935025a04e411416e82ed204951a62d3863ea04f0b741729026a8c317dca1f54418d1e10daa1fc06903c2019c27e543187c2) (ReplayFast.packedGroup 6 0x39d612f80ec918b156497980cf031a47d493884ef0f8e5552404c17b1011115e52d817b08ae23c4404c2d513411eb63f5880888af296c0bd845709cf0b54541445789ce23144c385092c5a23a4465959b016a15241fa8a5b02f61eb416a84570592289a22bc457139a04c49a7445788ae4c2c55a4a2b859e28aa3d6c4e7118a261c2048a5b02f61294284962d11d648fc2a48e75134e1e3418387ad13421c544d383630e3e327c02a4e759cea2682813c131267939d6236956b0fbe54044ad48c5930e139c52d817b1cea260c4c3817b14b6139c73a88c512c539d62369585152239d4549878d060e152ca3e88eb247e409c3d64e75a69223a45a7956b1cea4c2c4df831126e6285a813c71506c62a4438f8a89193f046caf644e789ce289254dc4992881289654d8a8c89cf05ec4c38995155608c44e38189144a2aac287856909de047c0988a210ea2139cad08a9c993305349464a978a2e5682530c71f14b9296e0bd8a6d14b60b3c5084a5b92ee05ec5369355136e01944db81bb032a298251ec33d274d254628a95a0918b158c1b1836714b52026a4795548d5f0cf4433813127110fee280880885d34114813903e82f705ec13ac7e92c4909163f4958882f7326412282db130e0d8c530897705d2294423688c502f655fc2b1866726b229c434d878d0a9651f447488eb11da23bc465923f265224843d487152b022974391871b12a20d8c1ad85b504ea569c300860f13c6298c9e0427584ea1a9c35486d511f21abc43b807304d909d6236839709ba24bc1fd860f0c0a09d2462d359193209145308a550a92261c1fa82e914a211b42b48a710f1a23144db814725ce23acadc8a96918b0ba43ac8a3d048a29c452a898714a229a44628a97898a2972174c759048a3264530850d12a20b6c4c3856906c60d6c2d885b5004e168c28f8a972b8e29a408f8471258229c43c6854b0ae223a4475923f25d6295434c83f5286e19c43d48e39098a26dc52e8c9f095e56e414682e905c20cfc8a54e398ce22d3c2a5878d08e215a40a38173016e02e490484d923c612cc25a8e390d4e1aa401c9408a5d70d8c1b392dd8ac655c2960c75923be55ac19d9438a51b0624ac5525991d258b2927c7590fd250ea8b7c4711671331e3f49490993309143ff883f12ed2a6eac28994953311a490488e91e0d2a5e24f941094b3507483b4245930e15a41b18367152e1e341838a59062a4a6c0a3884723a248fc12284c5153a12bc2a788370f5e0fd4333957c848b14743f392a103621c54b4c84c50489296652c8a971532271c3f3851d2542256a54cc3070f1a0d8c1b3850d0a965a4c475923f250e1ebc38a866715324a3c3f289cb17fa4f444df4a998eb22a64b5182d113512a6600b8027004a007c09a8ca915320b244d74a99862a051c8e882c914412a5e52c8759004e007c54b8135287232a428c8a9906264d644e88aad1546051c9774a99a6b228aa54bd50714b22744090923b169e23a42628aa323aa2ab428e87e72542269a52cc2c914b12a563ac8a3c94b30b4419f944b12ce243c4af4a3d8fca4a424e0c51d0fce55524c3c987152e2a643f3851d0eb2331c51e8ca9023e326452c83632aaa270491d9359108e2a6c91f959d152a4c4c673c7152d312a5e64c82d514b128663cf855902a61a424c3cc9914b2261c16a8a98930f2a5c4c38a3d1932296497282c91431261e64c8a5919ce27041648a1926aa261a673cc9914b2051c18a91d126b22a6a663c8691fca50e2655d23f2d3132960ac86908ce7142c3394c99994a2a6464c82cf143132664688a97194a2a6464c92e891a30c9c4684ca98a3a571a652cca5153656544c34ca5994a47b451e4ca5994a27040c59258994b1ffc54b814727ea4a4c50c4c9f8eba04c4ae34c9983be062c4e04c958f6e1a62357c509265d1ab635685950d5d1a2634492fe9917155c2c148c58a0e19c42a883f508d60e5c1b58181083e2314994813b079131ce3268d82916b200474e44e7872e12bc1b588d909ce22d44668ce6971b07e485d47f78fee065c3fb8b8d018606546398ae5059604da639d35915ed1fde0618c732d961fdc2ab87e10f264abc27692c1267d31ce0618b8d15ca1fcc634c2cf15ed2e3663f80c295f31cd466340c3847232940618c690676493c655916f171a234457c8a03832a0192468c19725d508e611c813711a2280616884ca91a3030c63488d11956514411c81bb00ca2be2468c8d118e608e409b80c318d2243c5c6929b169e131447491d5193d2346061924d18d108e60618c6914062804468823918e523460618c69064a2e34090850d140628040a38327251a234464592dd19564f4c3f68ca9192a477457c86c9193211c42bb88e9169e05cc05a80ed01064d1a64acaf9018631a41928b8d251a234464593d30f8a280450192dd19564f7caf491d5192a4d9464f53df818631a41938325171a051c09088e9169e05cc05a93e704d14f4e0618c69064e1d940a3850d1bce1f543c388ff27f632a464c8471293a2be4838849319294b7619387650fd24f7c3ea528d818631a41928b8d0682280c50081bb01024b7465548d1818631a41928b8d028e048428688ff19525b6423c88e911da2d3c9948173016a2be40618c69064e23449468caa91a3030c63488ff19520c9c16b860b09964f4c4688c988187)))) (q (q (ReplayFast.packedGroup 6 0x48fc4748b4f129e0d6c8eb8a0911921e1c0908a990f5205cc25984b50b9a02e4b4f417191961d642b4832b0fd215fc3ea919728a61e1c0b884d88a4705ec122869b070626b43ac8987100247b45a588f30d4a26ec338846906c60d94b6885230dc61b84300861714a2147c1f68083040e278a30bc67108d2148c37083f50a924b9c47588c3083e170c8f1803911d2232c9bc839d28a602dc37196d104d6185c4818827015126eeae780c2935b261c0478a4708d21d6447986a52da229fc28f92e52871200604789b3159a20044c389bf0d4a1d6423496d1137626a628f94389003272c4c389bf08d2152404789b313a226dc4ff83310d4a1f345a5880125ce148c47486e3119626b413594530456590c4d449ff811e21a44d949d1811e47b44d94383811e05ec35d8bf111be0e0a4e6c20704023a5a1c1ca3329ba0e0a4b1ca3b146e254e284939d1196496246fc7590fca426a400c9bf0ce227423f6d5cf13ed1a6e047896f2b9e258a122c17b05c2091422bc08f12dd091612284568aff1a94927445785c2023c519845705c2023c286958525d628dc67189d311da4ca4047898725d628dc16889df26b215fc34d806d036a4c5430093e48aff4d64877869a88af0b840478383859228221acc60f26290d562ad955e85c31e7c1b384b902a615fa0bdc08f1496573c4ff40f58f3e329419b9476811f03d4ac9808f01ea05ec17089cd031e2682170c2e1011e05ec1ac8aab156a03d40a391d106320d52170c08f02f60d645558ab512a6261c1b1835b0b62168c558838315221a6422b82e08fc712bc280949c88af19c42a5878d1146048447488eb1c7255ea170c08f02f62ac455a878d06b22aac4c3838315220fd433885a30b621a642da80f505b615a401389cd064a0cb44ea828d09de1434ad0962d154223ac91f95b9286e0b84173914a8707261c047817b06b22aac5588ab501ea0e0ca4989cc870711c42a592e711d22d3c9ba8a27064e57bc4d0435981ea065c047817b06b20e0c3f7944513410e0e0bd808f01ea254455081970ab22ad42d885a315221a643f78ab10ce20d8ca0f93b915050d6607a808f02f6200474e89a086ab23fc513408f81ea0d64047880106a9023e1c1808f06b208c45124383811e06ec1ac838305b6009c2da828d01ea1fb4821845705ba414222bd2c701e90e0e1ac88ff01e90d66047814701ea0e0c1ac8457154e06ec3f18ab323a20c64974809c916f1e349db4457930e115c04781bb01ea11c49a488e9169e558caa2445781ea0e0c1678a21064e57bc4ca4359811e115c0dd835901e9115e1c18457011e03d40bd85ab04622a344ca81932afe4bacb1c44578706023c45b8457130e03d40478383116e237c238934911d22d3c9ba8a5b2b12259a52dc08f037603d44f2c3270eca1f544e1c5332b7d237e1a0800d151e4bac4cd44578462115a45bc17b01ea023c1c194a303760d621c1c0f502f60e0c3f788b6918b2a7c38f8ab2916f25442da85a30e9a065c2ac941f2c4241fa3fdc71f15090e0eac980f4811f023c1c180f5130e256c4789585138e26fc234959313a25824085811b2022270a047c383011e03d21c1c0f5116e06440bd80f5116e25442da85a31396270c3fd89d10e9a1c7c1c189bb2c42182c3f791c28707065c93c83828ff703d43fd88b7916e231416b89a8918b261c45b89c7139611c428580f511be484c4e8878d0a9615c4475923f135a06d44f287a90e2a1c7c46282a093cb199c12548df916e005c0138025003e236e16789ae918b046c4e148b781ea18160c584e7865a0d3a1c1c9bf139616c42da85a312a227443a6869913861c7c1c14457932a4bac54640f5916e03d2219c517290503d60bd8a5b08662aac07a8a97154247544748b4f253627341648a2726aa2682219c17b01ea4b344d040f594b605ec4c3845701ea10cc30288b715562a0c28484e72db120264e3866984622a32302ca7f15622a9c287846d0aee23a45a7929b2ad6272a273c8e9169e139a1e3c47112c223b499488eb1186151c284839707ea0dac1e396d089cf55ac94d89cc886703d40bd84572c42296c4c3835b1006139c40488b71556254c54185ed156a2a84238947d0f1a0c1c475923f250e1ebc391871b0cd227fc219860f0c0a1b6c4f288df036a213c0d79098916f0b5452d480994fe2ac45538ab3153e11b44b0871f195623aa273c17b211e05ec4c382d515562a0c55a847128fa1e34183854b11d648fc5fe87af1522199c2ad957288670c1c8bc42ff8f1a15a41fa88da81eb296c0bd84e702f6115c52d8987072e20240ca88c501ea4adc4a8908f08de0bfc2198bff00ca182c4e889c3116e26fa5ffc569156a27345508a910f1a15445fe8147264d0bfe2ac836306ce16c42d195770d3103d652d8457101206542ac85a301ea1e4c3f092ad288a13b499f82550f7a4d8c5ff82ff052a090207ac01f002e03d40458a5b08ae05ec40488c5130e423c2378195211e1564b10836306ce16c42d1833b18021f2c3e694390af641a421a8698980306542d885a3288a1a64b088c0081eb296c22b817b101223140ca85b10b460cec81f80f504a639d4a228699048e300273ac1950f9650e42bd80f681eb39d40ca833b251a1f2ca1c857b01e94a360ca8559254213b4adf87d29ceb065473a503f832a1f8495684ed267e) (q (ReplayFast.packedGroup 6 0x179c438889d0d55201e3d38dba85cf48aca7c42a58072025c056413d8c9e4472042c8b1105e02ca004c87d1bd2069400482a5100e091c09e8987054a21f46f480090086069429d852f02d226cc0428264827b0a9443e8de9027a37dc27984e91bfe081c49d829505ce380a403cdf710fa37a4a9d84cb040e37fa152c00910fa37a429d852f036a0834109816b1bfe37ac43e8de909e613d42748295051e380c3c08df905821dbc1538c66801304f41a0887d1bd200240da853b096e14bc0408168801337146da802d1bee04f41a0887d1bd213cc27482a5048e081449d8295051e380c6fc80091bfe0b9e3c0876f1bca064c57040099bee081443e8de9038206941738769130e38044888deb0bee21f46f481a51bee081417387690e1a12ec25c86890c7e0ecc004881b110e01d416c804f0546548a004c729001201d44108806922337dc48892612d8d24466fb820510fa37a444382d902760a9c4d78de085cf37dc43e8de9034a529c1738e011bd62444b6348c7ad8e07bc48842e7897612e42fb86890c790a966fb8205099504f66fb8dfb10fa37a409e81bf069204da09ecdf71bf621f46f481a50a7614e425b852f12760a3c6fc830502d20d241528137062206d44df80851b6a08146088ad3185204f41738195031230ac5b78547118e4a02042c53b0a6e12e425e8084937f37e46fb84f309ea37ac16089bb83da0a9c60349b381ca1332042c05d0052021407280a6935f0a3c6fc489b8df21a620d6c1eb0bd6015c44d81ac8437011410d49ad8b8a07ac2f58614815b02b490e87b89353174c37b863e930f17c44c3493b8a7614bc0b5487d9bf637dc1a481f910fa24ea4c3c4bb0972174c9ec493b9bee07e449d42a59bfa0d0c27984f51bf20afc16e82a51959258e36f8270929f014403a493ba9b63712496c5630871240ea78890190c620cc05e48e5883a38d246dc4191c7522d625b961a915b140c96548aba78634f240bc563272d1f4627b87d108b51fb63f68f79233a10648d34801877a47fa3fdc53708b51fb63f691b7082e3e1a3f6c415083a3dfa3e1c3b3277515562aa855729890be632795032496089a17bc2f905ed1e1e9de93868ee30f041bc430f861e06ca3a8c7f715ea19c4576469b807a205a01dc03b27ed0fee2a483fa804700940114669847e22b230bc06d239115fe3f393908aeb010c7f5440786764f1a052c0a5080d14aeab4808e8a474cc404744d9964e24b2264c55d0991134e0c480f2896b102469940718a0e01c20c0c54d0301008e01193ce8967046c45544578a125b62219c1db05850e7e2b1855f07250e0e2ad893a83eb1734a3d41f383e62fbc10382051d5507ce0f681f503e63b1a100c20103ce07b40fa909484030e0c0fc820121710e0e840820721110c7e81c831f0da21b54839431fa06e1b3481a42e1a3961634a754245906220920efcbbd176a1c7c5dd418f8aea13ec82c4171867e1b240708b0923f21f0c5c240f5836a4df2047c245011e0b8404780f502e20c7c0ef95af02e203d418f808f031e077c1c192a314550e0e0ef8383059e4a8c50e438383be56c433943738e3e015218fc31f01ea19a40b8431f9432023a122c1711312573c047418faada023a0bdc4ed267d023e0b8808f0706023c0b880f502f6063c97487ef03be290a0c7c0f502e2023c22b8065032a01940dd8a4282f7023c0c7817b01ea05c45218a0312dd063e0bd80f502e232dc22b417b88ae023c0c78a4301ea05c40ef817b011e063c5218987048a28dc24f95852dc228ea122c17b02e2023c0c78a43130e11b41228a3b093241c2122c46d2da21a94167958d1411063e0bd88b508ad05ee0b8808f031e09144b7819902f509160b8808f031e03d452181df02f5063e0c7810b011e291c0b88769130e0d8c2da85a3048a290c2389593149a19ac8088433147d091628d91d282f7291c3b4817a831f582422b417b946e5884a2340f582e2023c0c7837302f6023c07a818f0322290a0c7ca19048a03d60bd80f5011e0c7c0c7896e873b1d4409188d8863f062c18f834e87070b3c50440f582f605c404780f506e70b5451942398ff629da07ac79f194a157c170956b02e21da41c1856d130e0d8c1b284b308d203d427784fb1fca416440186a50de61bbcb6883e7059e285207ac98702e255ac3cf8ca50a8a142c2b988e911960e0c19b856d096611a41fa85b50ed2168c3a688ed11ca05642d88187016a482c07a92f51fc2093c350874f10061b2cacd9455089a0e741cf823913f2142c444871f05ae0dcc3b886151202498447094e90d56192486844b3859e285a1c1d56b0f3e15b40b887692d5905ee0bd8171011e26cc00b8027004a007c43488da82f7023c4d9817102f6005c0138025003e0cc446d417b82e2023c4d98017004e009400f87cd059e506414089ae82e305c40bd808f07061f9c28e92a112dd0e0e0b8920d02f505c60b8808f14860cd40b8808f14861e7c8f489fc848b573c4fe41718d360aec1228171011e1fb451d417182f609141c18801011e261c4d685230eb205c4526938723be1a9419d89a912c505c62d885a30f4a1a64338894f08d215241fa836306b64b9c8f188e911d6230c91f841f007205c451986170d4a1a9c35484b30a5605143d480a90e2a20b4ac084d3147d12ce23483f50a924b9c47588c3083e) (ReplayFast.packedGroup 6 0x7460e8915b05920cec5804b3f957e48b45918231165615648fc8b2f062238bc338917f25062cfc9468cff06324a4a946c51d25194a4eaee8cc8967f2cfc2539170a5070c4428d88bb250633fc946c75929764b7a941c08f0aa20c440a3831905fe33046a58a5714861d94a5d51f9965e19c48bf91f919fe36363ac851d1b1947e6b1e94368b17065482845538b16154caf1928322ce01948fc52838b16154c95095e30a3a459c69a8d4106d6354a934cbb10ce22ef292ccee7214215d4862524f832e4142925c1471ee948de5f18671179d487690e80c2a45b066c828522b81a6215ca848fca85cf41d42ef90eb298a025c17391808e7f1cfc69e521d994219c464851ff9ac201945de51f9aa3a2ec28f1d33b1a61422e0f7908a88671d9c21951d3ad462b92199c26b16fd05660ac83329fdb1e4cb4746fd883a45fa267c46f072e133c7f6844a83eb1f9437e403d807a07d28e4cc8728bd466e3a094b6980316fc60047718b861dc2839c76527fd027e129809e857f0d9415f417b8fc205ea593c031164d2ffe20e8bfe942b1f9c50a40238b8a4aea00cc01900452dc619d95b287a316741e848dda0e6237237ecc870df90e76289839c87070b445b8411d823a0e0a88fc3f5223d0afe2d185b5057d465e60187daa2970d941b38a869487290c964484d862a21320eac13303aa0b022aac7e70eb21474a5d8554a28714242b94c77845631da88fc467099d447619d88c92752408a868d5a92173408c4794a97874a2a5a84dc7f1260942264609022a1031ae49fc503984ba40e2781c2c905a2302273dc6711e05394e0479470906b15a49d24297852e0a621d0c47326210b0e3ad87570d110afe35883672806023a094c80d11f204a41d0883482ab0ce415f82c3050607640aa437fa0b210dc21c837f1ca50a5e73d8296a0ff06d411582408dcb082c3725073834e069410a41d783ae085a834c7eb2505416634a94e498ef31dcb0c40c9872e119c064503f99d20c4c690503d868e456a81cc765067a5572755c7d91d561f6a81bd33f0d024b0a314c33f04d118763f2877d0c3a18a448c8c03190540d60d381a5042d408e364808f246d344e6019384975b2eb41898b9c99c7338c68f8ce31a0a338c2378d129fd7074c601435988de0d627f2cdff108d3f8639e81b09e0711dc3714ed19192038c755c793100539d619d90ef01ca56ca3b0c761057d390e3ac8d8da9764e0a6c5c5310a7a1eea6c4c5f10f0534ee36991109a1b11bc1c44cd78eca4fea62ac3192c3d27960c987e913c92f36299853d086904b609680c528d907fe0ff8200951317642f18780950f118c047489d8d0608bc12347ef8eb21f6a0ccc22b2415060e0c18bcd113a34ec0cc8d0d23da362c97282cf19ad06660cc8d8b03062f3444e82751a7506663f78d8d033236240c18bcd113a34ecb5088e9169e4dd466b8327069f06ec1a747ef83062f3444e95931a75060e3f7818b2b962a24543832d029a062c0c1919b13a906660cc87ef9c8634ea1abc715250d06660cc81911799066602a8c551a7606643f7835718aa34ec73a82cf064e335a3f7cc550fde34ea73ac7ff1b15392638a92629c8722745e68c8f8576015244ecc8f1b1a31546c4889d26b2362a647ce431a1a573c6474e4398aa0ca46c44e3b832a015262ace3b18aa362a71dc83f00a931561a08a0300a928ce1a08a02913b0d0443ec1bb00ca015215cca3318a90ade15b82b907610d66288807306b1165e93092290e5221f42cb889c9c7311cc4e94e358a6a0c12700c1f11c01380e02985eb28b538063fc94e29bfb0d9c6fe4c978a6214d40534273903209ca5c6c3c115e90af610785f7057907fe64b81ff2a36079c5c64c97a13208140f68ea32a36422a0ffc1ff03f23b3a646c83310f1321e1b2836708b6023a456c54d115932166428c97191a11cc6434dfd86ca37f404746b18d7a023c3584dff8ad259b26fec48d08b937ee28585709bf31d741614df78c3a3b526f5c4f509e60afa6f4c3f50301314e0a983029877176431e47638d8a1d8c479417b82f64ab2519cc530c1630ea174c2e9204a28cc16f9022992b1be464a4de58a7a1f3c2314de183fe081484a46858a962ff423b86849b8b051c9f4439988ee0e626dac7930fba1ef26cfd11f17360c4c5d54d3385aa0b246334cbb8a3e1d643f2935c995704c419c9394994b513c996890c98031b34a8b4bff8b9200e41bb4bef97de301c1678c2e97df0b2416a8c0c969754fc40e4b278b8a080c8e54af583ee2bd2584c56108712bd6016966a959b14641c84a998a3213f254bc51f07d129de047946694b7141c6cf4a4d9db23acc1768ed094871e6c3ce923728e528ce812903c944f456c51391489457069c0d48262944f0bb4875472188ee1c84a1b473f8ce2355a2eac5190baa1cfc3bd4a25828e4a4a510cf030f5117562eb85d5254d28760098088942f0cec8ad4a158eb214740d885d50f0527fe876914293f3097486248e5862a0c5c65d433386664e52458c8b111ca390a4f1d26904e127463688649083a19d24d7c1a9097612e44d749cb8f4e39224dfc537096e14bc9bf922f07b210e24d7c65b261924460f894e2910b20b444248fd83e24804a7148db91fa2092458c41711b522762ca8226910f00dca9e487d83da48b2438c6d529a11aae32794f90daa))) (q (ReplayFast.packedGroup 6 0x19d4284854712c24604808864b11d223ac37888cb0c3613742638d850e2a1df2252d17f0b92445c01c801d0ada12945988fcb0f0a20bc48a89d10d7a4602598c04300b2521c1098088936f20048b88f6f0832092c4db8aed81d641424dbd17f083a2bb2483c80122e23dbc8bf841d0b92445c01c8419003a15b425680e701663f2c4148825105e4854914891524da27448759181120e180c8bc86db2886094486246038be2180a483c1b3214120067b7917f083a172488b8039083200742b686dd18f202cc8c08829104a486c4188bff08da0eec8bc85f1120e26dc02182130116013c02c88011f9526de12586bd1909241e649824b0c07084c99c4419a22e3dbc773802d0832180c8b8890722ce48cc85081fb166252e49dd816d01d23f2ca9989b696633b9c88b890722ce48cc85081fb06c6180c8b884191ede00b48bf96df10ae20b43c280a91f96025c07490eb02c6578c0d48049022a51c2483c60322e23b9c88b8f6f166245fc5f886cb0dee1bb48bc890723012fc67b791171dce180c598917f22e21064016801d0ada128c21f8bf120ea43ac04b80a9104a48a441894f9230211547e58c3380a202f25f8cf6f1dce00b488b90a103f6174491591ca96d33dbc0169117214207ec2e8949501652cc68b8802d003a15b42e4841d016620a4412882f243620c448a900913a245e48c086f1094610fc22a8fcb00a2200604980bc8c0710647b78ee7005a445c00e846501e203dc0c981891002180c8b39233214207ec4db8857105a208405980a908e6001c27149b7a9b64282301c6cb222e0ef420b8d2b177e06ec1648d69199a26dc8bc82090c06499a4dbc635136e30ca400c0d31ac5106688b8f6f1dce00742b68419100245c425686f70dda1b2c8bc91810412241c8b3923321422baea7f8022920f0824a6890eb005a0f042e194f71c06241c86288210cc6093c7e54801a22e3dbc4009167246642840fd87510d9609c4a8988768ea32da423b95f688333dbc7739117003a45fc5f886cb083245c43a89167246642840fd94ff2dbd1d4600e8ee717e200b41b4841d0b922cc4059933b105e45e448a86f113a2460220ccf6f22fe10645758b3104960ef43a84c558776315263cc0b32446500262ac4170b8602aa5f8c56d095a45c420c8b69968a11e45984b598832105c8bf92b322cd102e20588248d3f106420e91710b170f6c8b342ab84ae3f2a0cbc2ab29d900760cb858b032e007434f93cd16d2493c5ac911696d31564115876d17e2054c5b494df04812fc60a98e3124ae177c1204b4d8bee4ce234fc197003a4f3434f4751a466459a34fc197003a38c483f8c790d3e1d448bf440ba452239a0cbc01d276a0074ae78e3118f2102a00ec01d169a065a5cbd4432189065e0cb88a7003a065c9488a95067e13ec8ad89d5172e0b5481f4b97952a33141678d5896b74cec8bc46fda2ce1bf47b74197803a065c5a6c18d20a1297eae5954c938b08b464b419794be065c4e2801c94bf103c00e49c583124142455c4751685103e0a68170832f2d742549171169a2d0a00ec197081e007420988aa803b22ac74e857d0d76023c4e2851d003a54dc9c649c591563a744e28a5f16b52cfe16a8b1c94bf0b544e3c2c91615271674e8abf05aa0b245cd49b78eba49cc10281ed03f24962455d051245a22ac4db88a70eb24a5435d852b1e0618d49df903528921c142ed80eb1172300a4dbca5f245a14ac45590510d7654dc38286ff098a45e424f80eb2972478a455d051136e229c45549b7976e0b545f2484dad9e313a207c19717e2493c0cb884d138a23fc2078c5519d1103e118840e909b58c45f241d184622d0a0cbc19726b207422a9c14710990bfe85094db1edd07460cb81d105fe155c2a99051032a0b544ce89a105922c2c1d18af68aa7065c0e882ff0aa6414463f89b714da29aca0b49b7a7860b3c65f4553a0a2065418b87a5136e26d4a3f87f685ff0bfc2b28793270e36d43dd86550e5a1ce434e94b120450bfe2b287930f760bfc828855311562aa4555965f2cf5271668782311a4122ae2a98d59059233a22a9c2d511550bfe4e289c70aca1e4c3de87bb0bb6597c81b8b8883a3564c0cbd05105fe07440cb819315890bfe0e882ff20a1102e34f921d22fd0bfe0cb819316c2064c5ae81931632064c7178147168608c42a88671286e0bfc8bf893f169e4ecc9ba840b1b32335c674440b8eb24e0ca5d85dd266a459c2059170881f0b3c66c41d1a0a2103c2a981d1032a2f9c4e389c5246e45fc34f82d116f20b2473a8b96881f41442a981d1032a2cfc1188e2f1c6633ac68f8dab1b52051c3c6929b0aa20b241688847098a0274626923f106e37b43d7840f2a42459a675cd191a460c548ad82c9067633aa68cc2310ce245fc5808d210eb24e0c2ed85dd2976459cac0851f2c2a346259fcd0f062a456c164833b19b12c065fe940d2535154e0e88b010aa62eda580c1d11602154e0ca8552960338bc69e8d571ab633ec118873f0aa250dc6ac917f127e1d649d993830bba3dbc208916683a348b459f81d1158e2b049168acb0ce245fc6c6831785aa2b220e8c1d1046247e45808315062e291c5228d252a1e0272580d15b05922c028fcc1d123f2269c4d18b670592543c58651f98ce245fc6c691f9062a2c728fccb1d2c7a2ff2580c33b0139) (q (ReplayFast.packedGroup 6 0x1742fb8089093218fa17fc3e305fd163601b91fb004512963269415279111ee12e82511f9643ac326921124d910668bf9117214200742048f6f04961064862847b22f21b6c0fe92170c9219348c0825121d5106601b91170b96007420481e52dba213c42b8859245220b448a8c73083111ee0e590a1222e08440fc84ca88331e14a128906855700b40498b4b0cc5072e15584191dce445c00e840908f645c47b7802d016620a4412885f103e48a425281cb22f208241e184e306f2192a0e5c01d08320aac88b8ee708f63dbc0168409016620a442f8825245212942c690eb1b06165434390c500a607bc0e546878be2177c0d2825d041e0574328d1eb0b8f096c53b458d8556007420c91171dce11ec7b7802d081245c4059882910be209491484a50dd220c411f82570cd23f2c07882510f4a014404990c50fee07bc579837908da02f2252cf6f1dce445c8c096c7218a20048c09171047e093c7e580f10d0e110c577447b803a102421691671ede00cc0598829104a20b442f921b245221e4804917908f6431402981ef2d8e46042c690eb090b360c2ca81ca88f71bdc7b7842d22ce069420485f7041e26a43d083b308f60ddc047858f0b9a360c8c190eb0cb64a62155c4191dce445c00e840922fe3dbc01680b310522094417882d10be48a448a887918e643ac24284a51ede00b400e8409016620bc48a88251052217c4168879245231cc875848522e21b74a648251218a07bca7582aa894b45c48bf91812802171c8c182950949121620484852302163612b8fcb00a2094486281ef038e0b241364485a84a5b1c60085c90b8e43148bc9167230617dc107804b07b24da43a1939e86a3445c81e8351026d10667739117003a1024850803103f610647b78b6922ce02cc2168829104a20b48b8921510be48a443c94d70b1a163ca7a918113ee095c1288fcb29d6431220ccee7222e42840fd8031003a10248bf96dd10ae20b40598f6e87ab00c4a858b2685ff1bc430142ef8066170c4a7945929ed0216a7b881904e101ee4a18028803b3dbc20c83b3003a459c04285dd00f6086c1ed907922e245e417f82ef21d6025c88b86df040e09c443b8873102248a4113858f0b2a185217fd0a1003a459c03d907922f23dbc20c83db22e2445c0fe86df15d50bbe32d823f13e61a8203dc01d22ce0bbc7b78ee7005a10641d990a1222e07ec03d82fe86f300b4173c785128a253a042c01d22ce0d8c20c8f6f22fe02141ed804520f21a7c8b891790db20b9c0d285e526fe0e7c3838b4500f20de2173d17922fe45c436c824b0e0e324a042cee71ede106400e916722fe0b9c042437982364892173c2e726fd0bbe9bf8ee705cf046c25240859dce00b41d990a1222e07ecb6f807b90ae20b441094f30151007620c82e7076602147b7911713a245fc59883e322f2119400e856d00f643ac04b82ef1f96039c47d86ab23010bbe2e18097015610442a480391c5e38cc3c28829104a217c90d922912220de411394f9284643144b08651230223a412d88b305de456a03dc3e307aa177c02181a50cb641d411f86a1090a1bb40e1856513e6426c047807b194a47c483e81691a660202598cf6f22e227e620b80390cf202cc2c785c3104a45e4914942713ef360c87549d1876619d24dbc09318a9241e8c082ab21d502161738f6f007210641d9801d0ada42842e8808522fe445c33c917107c645e401181fd10ae216441688e30f0a53dc7e5918101ce23ee37694568cf300e4329c41725f202ca042c03907661a7c04242e79ede10641d991171dce00e417391790412170c32988290f0a02a47e58007012e01d4875882304ae238ca7b91808ca70824408881f29ee01d44a791810c97014c4fc8fca85cf3dbc20c83b31dce192c33c84650cea45fc01c801d1c6238bc71986f720ea0b9c8758565012e02a44148825243648a46c1858f0ca2194c1bb83790a9214044b088e911d622cc30d814102d6042c26387150f7614f49b34679876619d48bf85df034a00e41b4917107d6105c0598829104a486c91483770b1e17348c18d8321d6196c83a823f0d42187c4fb944e8ceb00e420e8085810a2ffa325cf6f222e00e485081fb033a4c6c42b80072a09129609d900488333dbc88b8419094a459c919804520f242848bc80370046215c41687850cea3f2c8b880e71fcd129620c91171ede129432588fb0cf12406049891100ae240247dc0430d9623ec8b886f70dda45e48c08907104a20b49148879136e3f2c02c89d115db039c04449d183c609c24dbc5df115e43ac138823f03c6070a483c5e7008600e43c28fcb00b2039c04481e3041a4314054925504e123ee01c8b590cea20a4412921b245223ec8bc85c307760dda47dc6e9284e4604400d0eb012e53e233cc64b0d9612947b780390832445c85081b310ae214441688750cea45c437b917903fa09c20d9d0a10ba200e40d9464b894a3dbc20c801d0ada192c83a90eb0cf245c457684ac8cf3025c01c867518aa20948bc92290c0653e48c0464b9ede00e488b801d0ada42843258857105a1e147e58675298645c233acb590165192e0ce802303c607948bc90c50ba64a7a252cf6f0072106488b801d22fe172420e880122e2241c36589b7094a039c075848d01663f2c0b18829105e024c085921b122a02ac47d89d10cf2) (ReplayFast.packedGroup 6 0x556ae0815489b3452c26c459783da165a701c1f71c05184e0f886129dbb11cc5904e9d8242504a5b8c48d01a603ca13cc11726d903f613c80fc8f9f475402a47538e824ff2170c7e50eb2374c31a92950e824e343eb87cf05c104b65b890ef025a5a8a094c8f90ea604a2743c5012a1939d63ac90b90e624342304c54b0c1118763f287650c3a4a3cae04ded8a3e478419d93a90c5a3ca46f64e3f80e611e43078d4498f331e4691808e9bdb44746efc73119051826304946a9ba71f949df4db5895e153c41b4d8d867a409a6c1c33b1b05361614290229b071d940e796331f2135a62ad96aa9ac733dc9ba8cc09a471b24b3a4c939ec2324c89e4d19a26233ae89384171ec1339e19a947899af211c91f8ce7036133361668afc994f38fc726841d1ba5329677d8e67083a3c2a649c41d224d3216aaa818d029a13bc98c42e19fd60b8263cc33b148531ce0988dde93c7153c4f14c55ab8253bc0574c01911e0cecb59923097ff2e5c0434bf1845a570a0e4c48f03912e5e02d805f23f92da665f82cd1849143e28792fa96b30b5c1668cc896af30bc0328b6e969708c40c14b3196ae2cb2578c25725112bbe205800295db1c7c0c14a9986720272543c2d518e127e6461923f2d1127de06780ec8aa704842a946eb8dd6321a4f1c551030527462a795b6926f00c410183c32a722c9a493c477164519061d9864091c308fc90c464b8c96238240bc375102d24562d381e0905f20bc23984691a591dc60198770922752fc68945c78bf2069c36485c6921713ac27b94ba8b7f1b2404781a90b7d241e1678cc491f705d494c48e1a2d23b741e0915c8e274cb438991da90b3158caa1477b8a321cbc3bd46218ba61882422c5631089200640081628fa3116c3e883ab27e120be69884671a8d1886961862090331a4c81b480182d605340cd47f987c64d4a0e1c1c32222082c75f41b38366423475f820322211ed610783e300865832318c4fb0c611e863fc96c68c4318843e9479580b624da383c05309c51bc628c851f245d164629985908d5b14cc8f746a18a6a4e8234fc5632d511a1e14a877c8cd3176493a465d8ac64bda0aec5b506ce408c0ae464d8ebe1c4a325c64b0c99194639886b08c9b457c1e18eda8c970eec1de8ede8c9312dc54c45cb8f2a501c32e45bf84aa290a2cac72f1d0d16362ec926e85df1794177458b898a4dfa252c89523e911ee44a818688ab0f044a742fb85f642d220cc3d9072102ce021954a815f22fc160408981260222001c0af000602ca1a8c4f30a721f4a177c04b098a0e42170c4eb09da17fc9f8423d8a3a4a820ecc17d0335072e914892680f7076403d41c3840e081476f41b383663a64104909c836707f40fd8ede82bb0d9454340b187660e3a051c3c105dd022601680b0803b445c044917102ba45e436f81b3014610640e5801d08123dbc0e190eb012e02bc4168879040e09c20e1c5df008608fc12b81c31f9608345cb415d8366028c04491710832072c109815d1ede0ecc1f089f922cd06ce8509117036645e400e8409047906ce8509117003a072c20c80a305c243140f28409036643ac7b78037016620a441292152452472c2c78d8285c317c42e981a70422057412e86508367028c88b801d08123dbc01b80b31052485442f82571f96094486281e505c1028e8c0801d08120d4404491810366115438284190bbe072c02181a522e2445c36b8c87003a38c411f8669038615846328ca715e21ed414a94970145115620c81cb003a1024a138351a1d6193c7b78d83012e172c437423d8b1a3dba0d9d0a10366460488b8fcb011245c422186d7003a10247b78093015e209447086ac836702248b8911723021b5c00e8409036643140f28f6f006e278c05941b3a3020074204824f21d63dbc01b813c81635504a784089883206cc2ef81cb034a00747b7842d22ce00e488b8409047a460417f91790b860d448758097016202ac41483b310be022486289111f961154047825f1485022602181a500ba08342fc808904b6120453b4351839606cc11e918105fe45e420c85df008600747b7842d22ce00e488b823f04ae070c7e5820d0f0a23f4862423d883206cc2ef81cb008600747b7842d22ce00e42178427222e1024718813d21d6196ca13823f22f2070c36a81e306a20bdc11e8091299d04f604b813c8367106400e8f6f085a459c23d8829242a06ca23dc47b2302106400e8f6f085a459c01c84090f0a02c47e580970b1511ee20c801d21423dbc21691670072445c20481b3109e215c930882d0f0a02c47e58007012e43ac12790c503ca53a220cd117003a10248bf859522f21b6c2df841922e23dbc324918108f61292324c5bf180231e448980030b9720b4057458b84ae43aa23dc47b22fd10668bf859522f216fc88b86db0832072c00e84091ede162c2e591810aea129686281f10bd61294875825728863f2a2e5d17f003a165488b91790db6102432485e70b95162e0e589d10b15172e60093331215165620c81a5039600742ec953b0426091c2ca85f105fe198421b8363297a50c42dd872f0a322fdc3bf45958832072c10985d90086007471891810b2a1c0c21b94bd07c218fc32183d1298217a22cad17f222e1b440e5841904261764021801d07c6165486285ef0b963f2c0f694e08b970164576459587c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c51280c30e764f6a3fbc15703762ae23a9c3412b0e5814040432b837a401215ac47326dd08f628085471441055e0ab82b51311055e0ab832b032a08f43f38af68657055c15a8137047a1f9c19587f71a660b545c592e5150e48d4b43432b831a4a74699423d82ae321415a8137065608f4322c2d5171508f61958157047a2ae2195c2b5026e055c3fb832b0c8a0c1c82882c9032a2b92322c32b0c8a1d4c62b82cf18e11d4e0ab832b248e31a4572464582ae483411e8ae686570ad409b815710d20cac573823d150d0cae15a813702ae1fdc1838315142d0ad615a8156863b0624ae586450262250c9ad415795e6055c09b875305762e220abc32b15e6328c0ab8b890ea60c7409b4157900a2bcc322818913f627f452f815702625922402cc2315e50c7618e8b89046232440c9969718de058c08d819113ca058c08586912b16158c3c6854f0e3e55d433392b90d42526c9e28ca108ca0da44028c88863b27ec4fe818b063a2bca3a9c753168a030a3a9c75325ca31bc94d8847111e0c540a3878d060e0b4417882f3099608845a4833b20491d4e1648c628ca31f949df88df0ea61942317c62f27c5296e26281908aa70c1c2a9432b86820cac52d4b4995e62d2406181891712064c09b92e518de051c18a929b0f1a0c1c60088469693064c09b8b4585aa4d646514a5b826e13143f494a493cb564c06149c58eb239d447986c10b4206f446e487d831a596a0c8c87d1936279409b8191170e271402a49e590fa326c71d887d193615647f782d5193921f643e8c8f170d21f643e8c9d14b604dc5a28c6113ca01525a2c87d193a296c09b91ed18da4d6451280c294b7296c1648c6094b74b94636831510fa3274a8394c7018521f643e963700a927160c98c9b0ffe263c5a58c9c931f15649a84923872e11b428481211246274a468c8d111a915762ae965692d34c3c89f91c10dbe46e2498c1db058123fe47f912922661b3c89a48ff91fe1b64369913a91ff39ec89548d5a35e1b5c36e91ba91a31b5436f91b491732ec40dd8d40916f0ffc21c48aba2463fdc26091368ea317b4133474ba046263a372c10b0f1d1a4629889308c0b2714ae445ed81a6394a0add63702b5135e1b1889f011d130e243957889531d4459b88ab16b9111e31288b8869b1d6c6c442e38aba417a144c46510fd056eac9815a83a3183c6c0415b83a223440ad4275a7520b8a0e8c27503a2056c1928ac90512074413a8b5e85130744144827516cd0c8e262805485c701ec171428984ea056c972854b114623a419393a911fe1d940e889a116c62c743c6814705122d44238834d064641ec5a384a9286a19c47209208869b056c47f8b63064e4ea44d0854b114623a45a792e5163a0a245a884710242051c0b980b50f1a23bc49088ed17f623ac286856b00aa36d46ff83f3088e2d1cb298d8515c20d3408586e5027d0d3619393a92b4600640df807b117e41ca144c9430d924774299854106ea25a20e8c1d116c207440ad8325051206ec56543218216046c339805483a30c840ad832503a2056c47f832105120c941a0850b0a9606ecb4988eb247e573c690834d20f61c5456088b715790d361a0815b064a0c8447f82890376152c285969311d648fcae78b4515822af402a86710f1a2d22190c15b0646056c1a68769064a4b941908ba717ba1e3416b8cf116f10c860ad834d25ca1da452d832716320154090878d028e0c84423817305ae02d456e96110d2a3612190c71f0a9e158c30d923f06410d360ad834d0647046c6b49663064644721a6c15b25ca0d343c680550a165a4c475923f0c36152c2b1871f06430c84805434d851206ec0ad832515790c8626187a902160da4333834c85134ba40adc2b502b5043e087810d10190a1e0a795b4846722b446a939a82b709d4302903f16be40fc5b3903f0bda2c2c286969311d22d3c0ad90431d5a2eaa0adc11b02ea157c25b815325c61e7c190953520aa0dd414482870d2208cc77e84d702b61d2ca5095fca07f181481f90748bdb17b45af85ed20eb0b3c5834cf1836a584433396732c2d17b63028a5b207e17b42b988e9169e41d46788bed26ea573c6945075a07e2b2481f8b0b207e410e51295cf163940fe96781bb059e2aea510c6711442037281ec56b2496551281bc6d9222140d6150810305313f9e82c93f28f831d6c28f87c08feb3f9c3fa5027a2120b9486e50218a92151c0c14d21801a2f420e8c1d11589343e6908d0f174d2d160068b449a1f08c46874eada6ea2b22751d0f1229907a6751902103d2422a751d0211d46079475650219d9e07a484c4f91885a092a263c507098d36b65f38d91046236b2426c84d16f1056eb3f815a8f1f1434090878f1145221604780d302b909fe93d888504fd36169d492311b0a3e42808c4331f09214e12582470382214a50ec01b143905762d1815c8dcb081437250098356069414b496992d21362574c72315d1091612280bca00b1d041504feb8356069414c4fe78ee64d02781d043054e408273dc6cd22592a5e2438a968ec30a143b04d8383a609448cb4af18d4a39ea46ac71511a9063e0c78af12415263e1988d82926715344c7490785aa241a0a4c503126503f60a480fc96b30b445ac477b805a1e12051c20901451d5e3ab877a8167083405945958eae165215fc5b9057d) (ReplayFast.packedGroup 6 0x92068c409004e09240ad80d08493168c0ae85b10d3200940478367090647941968c8681a3038c5368a5d14a25aec5344027869600960ae80e3011e0d9c0ad80d1049200945388a6d14ba295438f83fb14a224140ae815b004a29c40718a6d14ba1c7c1248a550b6a168c3a685b10d32200c5fc8a68804b009416a808f06ca4a5c1a6402581c6423c071815b02ba200c2d182490b621a6401285b50e9a023c1b380272282471c36d86712386260cad69620804f0204071815b02ba200c2d182490b621a6401282bf0ce2009a15fc0e315da2a42013d13d22fe09ac18396110eda277a012c15d01c6056c1248a93004a168c2d8869910062acc01383631925009e0ae826b010258444f3402582ba092454989551546038c55a80d1011e0d8c1ad801706ce009c012801f057e241435e89cf150a321c9e183fb06d61c6483390650df21bec83184d120c10926124957f0cce10240478363002e0d9c44f856306064e5c2328389069a16d407185a302ba1d342d5863b02b6200c8e180d1087a142c2b888eb0c3648fc2128a6915662a7c53f96af27aa17ec52344258c1625f21c4c4650b4616ac071863b02b6057440180d1087a0d8c1db834d0a16109411c917923463e0c01c85712b4e23bc49083890d4a04f48a5910104a6464c1a28a6114e110f60ae85470a962a8a1a6c0e3134103460ae8a9d155a26540718aab011e0d9c26b834d151a034482b8dfd14f65aec553442582ba182c11c43b782ba038c4628ab086a741842c091a28697023c2449566856705340c692be82bb16e4442879309720d9c2b28543028255acab682b32b2602040ae834b069905764ad808f0b721b240ae8c87119202d4232835311d22d3c0b983b7024e28421dbc17723ae28221a9c0e326922584550434f99ca02021a6c0e310122aaa159c79301c6023c00b85b10b7216ac2d1801f0afa155c3f082b30f7a18ec2c48087064a1a74364815d1ff6094c12c8c4903e6257a159c5571175038e07185b91109038e07182b3011e0d3c4ca40e3869a0acc0ad808f0b6a16e42d187e521021ac43cf9491062225dc4b782c9298e259c071895a869f1564aad434b8d2e55fa159c08f004e007c15985590eb23fbc3f38ca9031a348c09a432387763bb2159c99505660c0c4c1832302b625dc8ea88eb247e266c1a5896f17fa0d369ac89a6869729bc0474303811e0d8c1b38563101d0ace0ad8977132a266c1818081002e12e41b2801f010e25f422b847911da4ca45fd834b0ac6131402a88010216403c16487151c7e259c4af875d036a13f414c82b304290d2e4ca899b12fa115c475861b002e007c0438983095a0c8c23c83631cc20dac09d8ef48607020428c851f1336265402a897d08ae23b49948bfb0696260c18183fb02161c5471f93d712bd0d2e28f897d1336056c4bb899508ae23b45fd932908f2146402a8017003e021c04085631002042c80782c91c7e259c877895e865b095c123415b82b60202193d5cf0101091e1238080864b023c1b1836708f90c0e4c18055132a4e6c4be4249811e11fcab341918a7e14d424784348317092404041578bda03b209bc56309261a441db816281871d0454482a0813f0cbc942408181024b9404f4081813e030c09b815701024ba20abc0c3026e027c0ab832703160d3c04f80c3026e157c0c883272bde2bda0c8c765064e1fa428c8cc71fc617541a693a914ed062e04f80c3026e0c9c19295ef1571030e0c58303013e055c50081910186531c19641919402062c04f8191065b0cb43b28c731571064604f8157024248ec5a788e923aa06442128bf2865b027c9aa833b0659062e500818b013e2b9c1a08157196e31c44f6833b039e10f41a9430386060c545738303062a27b41888341013e055c65b8c71069613bc50083538eca466c3a5828524610d2e3b282d11bc6132a181c311013e0c0c954832d813e062c32287651356055c28691df01860c1c304871505a2132c0e79231087a52dc142874a86072ae404f8a0102620a8c8e9418f889e15941f9936683172e0c04f935515cd027e04f813705922b9404f818b031e315c18182bb17010c0e09b8157196e0c5463394c726b2030a0c7c18b013e055c9ab8b81196e319c52d818b013e055c8ea88ef12420cb41a58c5d026e055c188818f170232dc633875926b20c0c99b88f301862bc404e418f8312063a1a5c1572d2e06242118b80865b055c8ea88ef124223d445288eb0c36151c0c589e9013e04dc286832d262e245c1b4835318be2624633875926b20c0c061834b05a21e9c2658651013a11c44ae86e286a7055c44f8c5d27360a7c62d432d82ae062c4f4809f026e042c6118b81196e319c16884cb065639d2181c7590f3e054c4f493371cea0cd4479809d060626c4128862e8317027c980412b893e139204fc7530256315c04f818b13ca055cab194c682570b3c1a9409f86a6055c286875303160b3c0ab8b8118ae2754196879109f604ac93880c3013e5a4c3c682e911d60a344a5923f0e1e064438f89d120560b7c82d43538fee062c1a984e717151fde3a9818b0fee20140c88157098a31c451292b5018520160ab91d511d22d3c9ba8c7106a71fa41a947f783161d4c0ab8c6718ae1fa45b2819123aa23a45a792772a89062e3a9819303161fdc9e58ae5068202040c9815715ee)) (q (ReplayFast.packedGroup 6 0x1b448dc49ab83e2420a4d3c3b30115268685483c11d41266e02a8b2106d62c8a4cac3530fb507e60fc8ec68b771f942dd46218dd21bd4310493daa16472a056c039015910be217893c93170104ab294ac931303a40cd42c58eca0b124c1d591095925f676e8b28924f25dc493815c92ef2ca423b8b2a924f25dc4b79635124e34fa4b7c96f165525de00b8d3d2c6a25be59484711649259e2868efe82130424014494584ba3ffa3ccc79918a523fe4a2870691ab1b9ca598576889f13a425d844e91a323fc46886db11a919262fd864892bf095423d495d8bb21c024adc5ff057d25562e183c11c05254611680a692970da490789409233056c65b491387020c0c3df400d9a7e00346ae408197e20202302c605010115762ae808085c70b8c040437f86fe0202248c49101011d4e3a9808091f74fcc04048f59f2202023b5c76b01011ace359808091bf31dc04048dda0fe0202462cc4901010b0e16180808c4f189c04048bfa8420202308c611010106660cc8080914b5174040489d913a020244fd6c9010122569eb808081eb03d404045b18b620202446ca9b01012216b08808090a74e3c04044fb89f60202422d30901011db63b68080896712cc04043a38746020240cd653010104b60968080901f43bc040480994c6020226cc4d901011226244808088ff11fc0404805aaae02023fbcda501011fa6a1780808faf4814040430386060202341c68301011a063408080836f06dc04041bf837e020211fc23f010108be1178080845b08b40404235846a02020dac1b5010119f633e80808d1f1a3c040424b8496020234ac69501011a4e3498080837306e404041c183820202120c24101011f4656b80808d2f1a5c040474b8e96020200bc15b1aae005c16a8da8802f4d646d58d5705a20b24626809d002e4b9468f8d57062a1f5a00bc0171aae0b2404e92e51a3e0c1c1688c4d0fa21f5ea6a8be28fa305bc0cd9684802f355c164809d25ca347c183878d05aa36a42628d9d0a9e0b446268081154a005cb088be30cce5a9c94d46b58d6a02023d8c15b1771113e22787ab8bf61e023d1c5f718751dbe3b791728f2315943df41cba4c2072a18ec661057d005e00b831c8f0f005c4e242e3802e0b8a1bfc01706fd09d600b82748ea7005c7f3474b802e214a06bc01701ad1c6600b90108e27005c7c2461d802e1872170c01705c11bae00b8d828dc7005c6f646bd802e31520e4c01703911ace00b87128c43005c310469d802e244a2e5c0170b951a3600b87d08d13005c47d4651802e211203dc01700f5191600b948c815f005c057463f802e33b2252c017094911ee00b847a8c77005c68942c3802e0b0a313c01720b1055600b81548c23005c40c460d802e543a2fec0171bed17ee00b8bf68bab005c6554159802e05622ddc0170fad16e600b8a428b6b005c3c345b1802e1a222d5c01728d9168e00b93248b13005c6324571802e513a2adc017112914d600b8cee8a57005ca9b4523802e262a28cc017111913ee00b955889cf005c92244e5802e3ca226bc0172d49134600b88dc8997005cb2f43a3802e0e8a096c0170259130e00b946e8973005cb264489802e573223fc01728fd11f600b88be889f005c3d8443d802e1eaa212c0170c4d0ede00b86b28487005c1214389802e4ef21c0c01726590dce00b929886cf005c76a4365802e4bf21b1c01712310d6e00b92c286a7005c601434d802e48921a5c01723e10cb600b87a2864b005c8f94303802e476a15fc0170b7500a600b802883a307446d786111afd074630681d0845708ac0404249813a332c3388cbe84730ecc31f40ef81de34c46a3846f1aad061e2fe82c082bb0e0459440e3849e03b2070c68d010103463b281a703560cf409882c4811f1e7ca554087a9620202013d1e90101009600b81a92815007ea5d9022802f009c00b815b010e25da00bc52b01c2056c06880e3011e16c42d585a30d32005c00f863b010e29445388a5514d211d43058671235a00948de408785aa0342012c48b1005007e01280e30986023a00bc02512a203840ad802501c6200cad0802501c60d8c00b85ab0b46007c28b8087095218ec25691b3233a08e478240e182b60094047836312a2227c0ae819b01c200942ad8363011e227c0ad895102ba066c979814d2b4213bc1b28de5030d0576b2d802481a3038c0138ab5004a0d8cad0855f12a213fc555854b0236327c38a815b14da5a4c475923f250e52045254027804a0d8c3a48c9e804b009c047802501a216240ae8325134d009e047802501a2162400b801f0ab222ec04385a30b56009c071863b0b6a05743a6836323863c448d58239878225f2068c025011e034411c84890dd508e606885a302ba16c4181869881a300940718523004e0344124962081a303440ae80e3004e009429185b50b461d340478c81057e0cb453f8a83150a19c411c8a1922fa0c1c51b432d804a148c013815d01c60afc1b18a19065a2ad45518ab30c160dac23a835323310cb606880e306c60cb4183834b0ce24ac48b0836b15410d2e2da80e30b4605743a68363153e0edc8b2432d81c6291c52596bb147d0afe2d18025011e320406885b501c605743a68a93057e2a445478a730c1645dc1838a1914750c960718373134103460ae80d102b629c2068c0d10606056c52a4303864a) (q (ReplayFast.packedGroup 6 0xf8413d8295051e1e0451d853b097a14bc02e802914aa1c72004c1b5009e02ac4708009096e4dfc0d284bb0c4e10b429d84f109d20fbc4c385f7205e13cc27a828f0582231a055c04f02b602ac3d284b726fe179429b84f30a5e13a44df84390922123c13d82950f02200c2128377003909ee02784b704f5109625d84b70e9a393a20ac23b057d0dde3d38e4c815702ac02784b7052a09ea163c5ed01e102ae02780ab096e0a3c13dd37f0a7640ba055c0ab04f60b1c0ad81b506ed0b1e11f8009096e013c9bf81a50976189c34194bd130e10942fb88c684f712dc027937f0156069425d862709e613d44984225849a091a055c4b7009e4dfc29c87d102b602ac29b84f30a5e13a44df93c5087212443c0848f100600741a48b2e8157013c05584b726fe14ec29c815b0fa2381c7028e0f047e002418282e51a020c340da889318420b1c13d40ab8cce056c29c852f0f7e12dc027937f0a6e13cc2748e15137e10e42488781091e200a027ca3712760a540ad81b5044a013c0558e0919a2105420e8dc6882b350c1688c40815724ec14a828f044a013c33381c1034a14ec25d852f082a02ac103820503da272c4e885f7057e1af42e4822f0cc91af64038dc28b93546c12d8dea81571054112804f036a056c49d8295146e02ac5258c24815710541d9893b052a0894027866706920d1c7108e1f0b92091c5258a470156024c1298dd8882b28dc0da8225009e056c1d984150692388433a8dc8882b199c6a18c31040e081420a8dcb1c6e36f41f188b0882b105420e8dcd1b9e0f8c6d842258a7224ec14782950a5e1efc0d284bb060606d411284f309ea0b040ad86bd0c4627ea35ec15b06ef13cc2748a5c844b14e449d82950a5e1efc11f81a509760c0c02384f109d217dc521404f92760a3c27984f5009e37ac1608225049a0022112c93b051e013c15181c1052a28dc1d982251c2638247038e051c1e1c342e682e504f609f46e388a91106025c01c837710da105c1148e151c1a191c44d422592760a3c11084f309ea013c16081b5052a011c1d981a509e213a41128e291486088427984f5058237ac29d8537097a261c12c80a70d7a23e2112c4f30546056c02381a5096e13a41a482251c3a38643fb87811c2e081caa747f7844213cc27a82c11bd614ec29b84bd130e386c12c864f014e1af452f422586920b9413d9242809f08940278008844b07040da815b12760a3c023823f1c52383c70c8349044a26ec6f94225897612f43fb404f834a24ec0238295051e06d452d8221048e07041d984f109d2277c52185390a760884182815b034a12ec4c385f7057a548ca8d85b1057e013c32388f90692297c1728225182208146e14a5f9b72375c102924891f338846e48dbb1c5a376401c8097040a53e4aa3894e844b14dc278846303420894435886d103e226447c8dc91b76081427148f982b612dc1a4830d19ee33e46088cfd14621c8c38d820511f21aa46e049df834a24ec0238295051e06d452d8221048e0ecc7098e071c0a371c38682e514be261c15e95232a3638446ea804f1b6e277c4358881103e09f416684e294bf24ec1478295034a011c0da8a5b044213c42748a4387da0f9c52180b294b7056c27984e914b629763c089fa94b708841238987118e088429d852f04ca29564d98168918f231c7038dc91be236ec716809705f307bc17c48c782b6231c29c853b04420c141728a5b0692336c52a4a5b982232b466d82a7040a36ca463ce051b7237bc70d8349118d295660282d1195929461a482071821292e523841d1c7a1e9c7104a479b921e9c6e84a438a7614dc25e807901ce28fe0538028946f28dc24981a50a7614dc25d84f109e613d429784e902b610ec313902f036a0a541478a3f07da1e040598a3a947f13cc27a85f70c4628ee16089fa946f14dc2978434944301744ae4a1d83ba17fa4e6c20b1399280603c85210f29279e0818028875b0eb406f845c8fe3011c0b147bd89ea13c425e89e680d713ac277806a8f2f058cac5873980820d2a2fec5631439148e37b824a89cf11a49b040fb8aca1fc407080fb0f7a1ce439687970bfa139a1f8c0a507e2062a0bfc7e50eb2156428e817f0a461e0a485c18913dd090e2b287930fba090c3dd4645a10214f43f286b903ea116c485864492ab1f9c9c2494986262802472c54912910e8628483a0889f3fac22747ab91ca2eb23a9cfeb0f55005600a87528573153c57441d183a20ae20ebc62503ad119e0198954863b119c6f44125807e41ba06cc1a90639020606c808081fb049407e4a1d869605a2359c34b0a851a3634986b28c8b1a34322407b834e01ea0aac13102a928661a2913087030e043de4a17a5ca2c72508c5b10e9528262998e3494030c1c8e6487d90fa01524fec71f299a01524fdcb5917dd27b616f82e52209279e0358028892b1254834851b0a2a279c91789e98d1e10da4c7c195131d279e347824a93a337cc6fa87a71be1272e29c853713a2272c71249e5a3ce28748e441b7836e092a4aec117022600a2012c113022e0092315c5b1057e18ac38047298bbe25722ccc697086d09ee914872904f609f400585990451277e327809b04512756029885b2d8d27467228542863b17c418e49cf99fe33ec0dd8b9e938b095c079490380ae240a4d8c9b10dae1b748e249b1a36e) (ReplayFast.packedGroup 6 0x3804309886310ca0d0441988e30c2a0eec8b580eb1ed601943674823929a43048898f6b22d61b2c20b803922fe1bbc8bd81ed0b83533c13880072d3621da233c46703de444a233c76b104617041d9846722c223e6919824a88cf1b2c23383bd22e625348b54823805a3daa2e0c0530d9601d441188e311f245cc4d68e030e86427c2e0917d05224bc247cd11313aa23e24a6c6fb22fd25267e480e5209924f62f58053299524c612e8fc891f345ec377917e911b0ecc1e0838f22c11dae446876b11f224c48b98361297924c6889824709321b2c300870104ae3f24a2188b091f3444c123849922fe3b84a0796d511f21b2c377824f22f6430492896c691f307bc463c24f218122c612890c0915335040328bb08f4f0d2476144f389e61e9a44dccfb2b7a33d2449d00322fa00f48b0488999f2353c6618d55144a2ed2242c0530909220e04b953090ff0d6c2e4487d812621b242dc85b238246f4368913890db00dc49e485ba65644f436686db227d20fe1b98285053120ee8878d3b222916ce2d285b30d3215fa3a2c49d092e0e3a191d1a70db6468a0f2c1e5214903060608eeb230a0f048c440c181823ba41e1918681830ef419140bf817e001c06047338e661d1415f48078df612aa400c8010dba40da400d1690db6443a3ffd11322e61b548bd47f7a6fe49e491747e79f7e3edc2608f8c8f9f3ebc7d984c11f151f064e287008e5f1cbca2644918922356a396cb410e5a1b6c368918e8e5b1cb48c647bd849e03c20f2d0c703ca446a3d3c4f10976256a3d1ccbd07f632fa3a6ced70f9a3b4a3a1c05310b60732396c6d523291b3e04980ba8d7b024c05646b186b61f6a017c02f00663c9234ec20f0f4519960ef8bb1175e2ed41fd8bb68c1b0a540c545c98b7e1f4a2dac25304ae3aaa2d1c9b1227a44fc36791308b13001c98d45838b9e17448d0457f834a06a40c544f5841a5462190cb29064215fc27a8b2c8aff2c8c4b984c500aa15fc2c18b2119761cc43a096630d624fe22c1cafd07f60b3438a8dd315a50c863d2858902c6160c1908b2c8b13066c3d2814d205e0c8454a8b2c8b071f943ac958b0a824a522bfc7e50eb2042c9cd9273164115de2af88008aab13d429c856512e60e8a29cc321165614e42258b230ac62002190cb2f06422ca229cc769100621a427ac2cf15f912c657c830288972cbc2a886710ed22c3c3c684b1089606340a68b2911ca23ac91f87a90e3e061402a44b1965e15443388b0f0f1a144c2588b2901ba23ac91f87a90e3e596c02a44b1965e19c42048769161e15b4598887d0f1a31acaba44a78fc25872248c1bb1779112e55f93c3165910f619a9534884b22e469e439dacc649021a8c35b0fa50bde17b8d9f17760c6466442f79b3e33fa0d8c2d105922b3a00fc559003e092c3f3851d0eb21e0c0d885e30fce0e742d1851d0b06007c41f817f0e861cc417b82bf239e17c42fa87c10a7a48bc1a8825308c6112a1a8c01f048d0bde2d3863b01b2091a00fc01f0fce14743ac94bb03620e740bf94991c861cb42da401f8962090400f87e70a3a0d442c18759297620fc1ce817f0f0610f424884a70d2e109c12a82f70d3a17dc3128c79107e02343f387ff09ea07a41ce843d107e2b442128ae289eb33345694491873a10f428e87590fce1e0c2728490896306c425882952cc512c61ce851d0eb21f9c3c181b112aa473c32a837286a305fc299855512a9007e3f383510a3a0e7425d8759003d124612a8954891f1764125444b8876129a1cec9c10fce147495087ff1fc225cc4d184c5011e1f9c28e92a100aa255c1ce896a82ff021c0bf4425867e0cec2628055073a0b2455d439d99ae4a6a18bc317073a10943f3844b060e456c18a89570c19112e4d1860c884b0c5c1ce87e725a6119421282c9161910963f383071292456c18a8aba873b06342bf431785920c5c16a8b0a862f4aac18b839d060e10921cec39d084b0b545b3439da536211c4478147062a1e3416a82f304420b444628ae0870b1f5c0aa4361823640ba1afc69711090b0626287ce851314ec3ca834a84f71cf47f5858882b305640ad897482b305644d2828912ca25341658243133d0566144896504f60564286856709620d7cb498a2511d225b41ce899f23da0b244ba4289858225d40ac827b129a4b944b6929b062a259c5a794c70512269425c8384858309ec0ac850d09620d8490989a50a965a4c47493b305810e164bd847913310a260ac812104f614344a6883b11d257a48ea857713020a2402a4159891e26940ad8975084a26144ac827b06be0d8422488e9119605644cc84710896113435280b5147a0b244b2415982b625d424789a504f611244768bfb11d648fc30d88e9119614342a58425130a25644a6835d06be0d8424880b524a611346b7898108ca25ec27a871512824a1c02a896d10fe36fc1c2811f022a056227ac27b06ba32ec450899f11120152248c15b12ea25641648d8d12c9123e3c98425130a256413d814d06be0d84247899908e214342bb88e91196113422580b50d4a0cfc5c2448fa6462562212c40f12b10dde0da823284f7056c4ba827b133e264c4a687e70592285463c896485834b944b6427b82b60b544ba40ab85a2138a027c53b0a6e029c3de4009809e012c25b937f034a13cc27a84e9036a056c05588e10012)))) (q (q (ReplayFast.packedGroup 6 0x45fc051800122f6015c8b98da7068245f400287f9011a41e48b583b322c2173433c8f6a80af001407c4011800a066c0028155029a092c05990c10086091c889857f1ed605bc000917b0022084c8b9805704ae3f2202bc09300ae4e4c4884011899a00444af415584963b841418f6b1dc200b4000917b02aa20a43bd80a91f92025c12b90e882ab028c40f80471dc23dac002917f000245ec123817d22e61bbc0aa820f21821c1c1d984ad095245aa0aac6ef15a616340d8877302a905f640f885f1dc200048bd800502fa2b4c16481cd116105f63008ee1000245ec0dc888d0cc624c410e40a3800245ec002840903b20ecc0cb8f6b000620a490a885f103e09bc051909f033605f477082ab0e0e3f2412e90c082fb001405990c10bd6444ca7593071f9205f48ac426f832e001488980f9849608240f880f91dc1065e137800122f645fc8b986ef03b2102400285631ed6000c414885f04e218e43e687c5100645643df827f205e183412882572182065c7e4427f8d420f643c542718dde2b7c56e8da7114201548ea88ef12421b84232847126be2b62137c00122f645fc8b985f103b2001471481e31b4e158c137862d1fd6066c0a6865f057e0b34168937715f909be6d386ef100649bc2eb885283b345fc000917b000a158c0ec83870496089691782ef0966200a0ecc6f3049627a43508361245d028e01b91f6810b00dca1980028003000405190c080033dac042916b017a444c36b827110ee21d442f882729d2000400380a8814709bc7b5808522d602f412586a5000a3f240498443120643040518ee122261b5c1388c8d1865028e0d28043041a028a042c0851dc23dac0168247222602f40ad800503b22b4c1a39159049a094c8608fc92d8e48043c241d9a09a056c0428ee12226119405e824b0d4a00140ec8225041e43047b587a1005a1b2c4ea917f2bb60ecc0cd8807095a18a42299404844b00143ff8b2b0dfe1fac3f287df16522cb4597850b0ede18241908331161d0766826815b010a3b84889846504961a941a395db22b208943ff820f21825b1c42e88271ed600143bd81d91f910896889834722b2119482695db22fe056c00282250df60b2454c819a844b444c1a39159010a089410e426f849e091a042c247010a09bc86040858496010c88980bd0d4a0014106960d0f6a0ecc1ed91730ffe45842e1808484df3dac156885d104e09bc7e4809304fd09be12582ad24c221cc8898043017a1a94002805904a645641a3826f0ffe084ca9642ada22617bc05e930729e245641298fc8850704ec801427f849602a400180390812534c8b04273915e21bc4168093088602a400093ec832722bc437882d0ef502f6889824b000a02f477081ed01f302cc86040bd840a444a051c9e515b100161259113014643040f682831f92015c889800522f653c442e8863104e208441981930dae45ac13f8ee122d60a0c7e480f91ed603b4049802d0cc6575c05e83b3087e496c251419385063f24002917b0bde538488940a385063f2488980f91ed6024c0c983e505b2028c61b8b4d22e60f5c01683c122c248cc20494ce8147064c1f28247049a45641418fc9222600148bd80f91c4e38ac107820d039e45cc77080f1013a028c23282af055a09cc8b083c50772012c2f2874511b25b5c00b42d983260f941bc820f05b10de614180052caa0ecc7b58fc922f603e4622844322d609fc1bc43e59ed60a0c7e49113000a45ec07c86d70ffe45ac1078b4d07660f8c1bcc3791dc1064e002917b222603e40f181930dae1ffc8b58b4d07c60d020c9c1e3222603e40c98b4d22e608241ebc5751dc1064e123824d22b2001488982832caa064c13f8341840a3b820c9c247000a45ec1418fc901f245ac07984430326352411584d31a2a0c545ec42d9876600143ff9173222603e40e7809d04e70b3c30c82c904e50016002846721810016826834105b2091c12580eb1dc2444c2f8813b2006170400242d9868217c42bf828301f238a4078824b048e010c30182130bb219841d9807907ae0f941f0858d01b21da42fd83730e1213f4449822d0ab611f4a1640058bb207bc1418fc900ae03e414a828f22fa451415381c710ba21844319227111620849f782d9000a1da4a57894e8c270a541479088868341348b983411dc2444c1418fc91222498443981f101d6258c8b545c1868e09548ac4341a2260a0c7e4891110c6208442e882703e23dac125802d0126198c5c683b322c2496c91942838c2a41340728ee11ed600b4123916b22260a0c8b083bd06810a0e82680e51dc23dac016824722260a0c1d983408507091c141904d048e092c91984091ed60394770916b2226231c36b802d03de17021a0c24f04ae43048bd81ef13a90a0e12b917a81f30a0c07c861306810a0e141916101f23b844a6917f22e61bcc889917b01463f2430ac0e920990a0e07c83410506184e3de824685071dac24f88f881f303e413fc0eb209903e63098341034e1dac8b587010bee41e4a8d916105463dac1258247082e00e40218729049a093c11782bf09b20a0c7e4870901f209fc8a246138682119e128824686831dac86084671dc20d048b0907922e6444c0f885eb0d9653844a44341a182208c8b984671dc2444c1a08fc901ca039c3e08246868307c42e185eb08ce3b8436580571222) (q (ReplayFast.packedGroup 6 0x36049728d0b25362d3c47484c523aa35da0c7c15b1b1a02d494e9355029a0a8c0c482d30d964d341e28379095624d447488cb07ae45c471182d107923b4440186a5031d0f5e6c6814d12124d5458880d103120c1c11b8b3c8793056c0cd8ad5121e2bfa1e2c2d322de4d341bc43b9907e0afa19fc18d1795062619f818913de0f1219fc15b078a06240a683b905a6157c2b18e871a560f241bc882f2c5a23a4465833f0d4a4af4a29433f82b60f140c4929d197a0b3c69a8533067e1fba1e4c40f078906260ad83c503122c821e2c15b1642056c5d783c5064e33ca1e2c15b07720b4c65b8d35098a34bc8ea88e9169e04849ac8d37149e051ca638a250f1a05cc1888cbd016a250c1e283c923ba1364299854106e90f260ad84c51a5e0ee41698a4f0d921f1436283791bbe1d2c3f186271a550f163ac87d50fb231e43cd86c5297e1d2a1dcc01f02b60ee469582b3175e103469a43b982b6263c590439d8d2e2c221c2c635063706d410f42d3870a29e41ce8d7b05a6090c6bc42d382b60e746bd8d3106362f1411882d31aca0d7c61a439d82b634c41ce82d51af10e760ad8d31060e1e3418d8bc5098a35d42a7929b108e0b4491f8c350f5e199c442431b85762cda11bc5650745027e140832f013e0c6c1ce823712b90ede8b88f6f082e459a1c1ca1923150d5e16a8bc9076e0de41ab8bc708e20b545e482c9172613149728bc317422584183878d11d648fc26d8667110a0e0a1abc54b05922e4c16a8bc9089223ac91f863717420d5c30e43b7803e2f121d7c3870a6603441cc439b82b6200c00e4399928605341ba85d4870f056c43392ed1ffd0e161938d0486f3056c696837905aa35c21bcc379003e35b21bcca7506f22f041c2851916650e166b983851a060de45e0935716650e160ad8d2d06f22f042b68307070a35c428583870c121c7c6b5811b0aed0e1e0ad8d2d03124a741658cce870b056c696830706f22f0426289f10592182466787150eba0e121bcc15b1a5a0c9c68182d51ae2056c6968315028e4d648e88d7286831f8464542498dea1bdc12443259db6107472d42d986e61df2156c3af14390a7e11682408493459c77383bd22e1082e0a6847a82130d2c08441ff842e0944120413782a60c92095cbe125363472067c15b0506033c09582d1172104ae0ad8249026e07fc14182ad037604ac1688ccb198633240ad8cad028e1e34257854b141a14340908573298e23a447588ed06222d3c9d9932917f60edc0b983f3013a02d41058cbd06b238fc660868b0f45082e0ad87590c36147c14f8cc11bfe32fca0d92dd092655241f0934282570a0c168815b04920ab46059021026e07fc1418ccb198604ac333876c8257056c286857311da2fec99488eb0c36230c6058cbf1416283c090812b197a1e8c03980711cc20dac239871b0e460f3c08683c9083e181c1cd83f88257056c286857311de2484475923f0c36230c4748c0b197e06ec6648a0b141e0b6c095810b290214c41058cc108d2139c26085250f52043e1848527112e02dc05c810e8417147c24389f52756039435294750c0218cc1cc809c8257056c286878f262e01b4102820b06d204ac54b809d132e1b9a156c15b05b20ab4662424982b604dc16c80cf055a2e4466281bb049104deb2d813684931314664413782b60b6406781ff055a332c5c88cc51986153c2868cb70242332445188eb11da186c5fd8341197a04dc65f824908ee11a404e8b71198109260ad850d03fe332c2a78137050656c409f931700da081410583690256027412488d48683056c0ff8ccb0a9e0a0c03995b10f1d0bbe03c895c85b3007c157c15b13f505d60ca8156819f07fc64c80cf0b4a16dc51481751fd619ac26289e302161c5450d84c70c3623ac22482b3143d033e0c48c23055e010406780a2855f06244fb42ab86d6411a0ffc2ad02b607fc5068519172107fe0ad82ab03fe33148ec819500ca33220ffc2ab05060abc0ca926302f61f8495b88d3052a096c0ff42afa6b20b4c67442ad85a20a0a155d3590506056c65b815b05a23322141cacf0506303c2b282ab12162daa155c15b05562b3c6048283181e275c65b824318190aae5678283181e0aac92e8b6a8557056c1418c0f180e2b3c8ec8195240e3032141c2831812007c0ad8283181230345678a0305662daa141c32702b6301c13f8b6b180a2d54a63427f85762b3a138d11b1d820f0488c426f834a06a435a421d82b606c468041d98d7e1b0c2b841cd894614fc4c184628363056c6ad8bbd028e3a720cbd58b29361a842eb841882fb167ca3441558efa1e0c3ad837281f330445b78c2b01de259a05ec1510e3902ce3c5902e80af0f84a5e90790bd2190a008c01100ae007c3f588a7138d015e16a80118566007c0ad84950ada2cc2000c01100ae0002002c559094d0006002800122f61f348bf4005800a00440ad80b3017a00048bd86c901f22cac5698b2d164a0b3c57e92ab157e493400280110242056c0008559094e2cbc0aa87150a4a251c4908d0d16420b3c57e893f169e45ec8bf87c912e6389c7158b0f08961e3459181c924f20154aeb814702e6153c9bd4155802200144fe917c81f345fc00880050ab2129c18b800122f602cc3e28005004e2cfa059c01f0021028e30284a480af1fac8bf401182b64134889801103c6) (ReplayFast.packedGroup 6 0xcf409889a3073237e42998944874b0e94008431793460c5a198d34500210c5e35783310eb6200c18b8b1e90071e7c01346af865e102e16a81d8870f146c008432f83b20cec146c2cf0f410766146833b064e2c740ec899d0f460c5e19883168563119423a835683b31e8c4e38a1705622b240ec8b6316be1e8c94d8b4f11d2112419742b183b22d8c158832f869e2d9a158c40b16161e944ce83870a660e620ecc7a3138e076456482b10aca26741d142b18d96197c14686af207221ca0ecc6cb16be1e8c2058b0b03b2197c5b388690561076619787a3133a0f5c238847708f22d445a381d90021102e16487a2865f31ec58e42b186522c72146c9c70f4509f6478876a84b3095c12041ed8ba221b20e2c5192b4a1a620d1c6490721041e2058882820b45d41a48221020e0414a8f8f09040a09b443a8f81104e220a083c221038a433412c82671fb645d415182b122a20b94a11886b1102068c13e90130e1a0a548df4105838a43348ba81bf0692391c0f085a903da454419782db051a0414083963f124e081478494d9055d0cbe8ba891b1f0107b60e290cd04b23f6c8ba834905ca5454a1141c5838a45d4110834903da200c132832f05ca45444988927037e053c2f6874492630884120432f838a098c2be832f02a60a0c15391510482249e1478291202640bc8df95fb26fe17a4260919e84b3093c12c918f22ea43f44058f809153238c8f5815c82b7056c454422582b6089244dc15b113522260ad888881f3056c07c466582b61992248c15b0921243e0ad8a509217056c66642f782b60bda2dac15b0b6915560ad8554884b056c212432182b60c8229cc15b0a7124260ad899a920f056c4e7490382b625f247cc15b131123c60ad8976801b056c00648e382b625ba46fc15b124d05760ad815c81df056c07748d982b62d5a45cc15b1171231e0ad8d629163056c5b448a182b6280a449c15b120d22360ad91fe9117056c934473f82b61cfa0efc15b03bd21de0ad8eaa90e7056c768486782b64b62432c15b2d5921860ad897090bb056c532483382b6295a417c15b1855208e0ad8972900f056c4da480382b627823ffc15b14d5066e0ad819a8ff3056c66547eb82b628323efc15b18491f660ad8d388fab056c5d847c182b635023dec15b197d1eee0ad8d3e8f6b056c69e47af82b6294a3d1c15b16591e860ad8afc8f17056c587476f82b62ca23b5c15b16451d8e0ad8abe8eb7056c597474582b62b4a394c15b16551c260ad8d4a8de7056c6a446ef82b6309a367c15b19ed1afe0ad8bb28d6b056c592469f82b6351a34cc15b19f11a2e0ad8d4e8cd7056c6a9465f82b6200a31bc15b1a9918d60ad8d5e8c53056c6ad461d82b6355230ac15b1ac118360ad8d428c0f056c616460582b62dba2f4c15b185117560ad8c2e8b83056c61845a582b633fa2bec15b182115de0ad8a308ae3056c516455b82b632b2293c15b19e914660ad8cfa89b7056c51744d382b62eea256c15b176d12ae0ad8b908953056c5da44a782b62e7a252c15b177911ee0ad8cc888cf056c6ae445382b63562225c15b1aa1111e0ad8d008887056c67e441982b6331206fc0df12b9103628f8acc87f312dc004922e863b1c5449580108273140409c40c9863a2e6436680c887cb0dcc8f043c987d600421e2c15b05aa2e7a1b3c3670f750de683b90710776419a0ecc7932c6a07643e84331a4c600143f085db0b71062e35d87630456062c1984357a7560042198c763066a0cc446f406582b6019219fcb5b0df2192a0c5c1b50b62062a169c247048206262ef8698825b442c3e69116802304b4008833f152a0aec59d4011825a00444dc818909722f2a0c4c011064e2e840968189060e0d5c2be82d30a1a0b243048b930e2a18745e4871f1786157c0088189025a0d5c2be82d3064e2e8428683070c121c5458186670236487c275927d2442092a096c12d00222f1c15d812d16710046193812d03120044683831506f235fc1e48011025a062400f82d51af90de6096801114fa11fc096801106f24d646be4379802204b41698919167100461a7837907f2004459e437987ca00460ad818900220b4c19383c5146a32dc68482e106f10f160ad8011069e051c0c4831505a632dc1fc8d81098a0f146bb92ef19a90fe60c4831500220f26a6382d2802323c4008433f85aa0622096c3c9025a0cfc5c982bb025a2bfa19fc12d03120f2457f833f05a6007c5198cd2867f056c09683c915fe062465b8cd307f23354194833e87f304b4509824287cb0c9c58843e1836a231422382a1045e1a221e4c2c903110cfe1938cae831f19c4000412d83120b540c4833f0eca04b41e4818f06ae0f941f0812d0792063c0c4833f06ae0b4c3428bbf2b161504b4743e182b604b40c4833f0792063c1ab82d30eca14340cd83e107cb299c5d043e183120d5c183868516062efc333869e8793007c9558bc8825b062419f83c9003e2a049728d090aa609ac59d812d18710f2619f818905a60ca41938b11146a0624096837985a2304a19fc379067e15944bc83a286f34b9419f8c7f031e0624169879306765a3c8ef837908e20f245e48d0907af0c544b343c982b60cfc63f82d3196e063c4dc8236867f06241e4801f1b020cfc5198b3c867f2f2c19f929c8793063c5e58b3d078b056c0c482d3196e))) (q (ReplayFast.packedGroup 6 0x128c0e0860f08c653148de40a382c607540208087014509be3a082950261092607980548487032c02a41c98226045c0e441eb94124b520f3c253048103de07b805483b3091c12086f90dee1a1a0eac12f010e01540468163018a25720e4c5ed00a904be097805481c3560c0a781c90fe205d402a800f02c60724ac180870fe20d2c2a082950f22038402f80590fa21a440798079039b4e0425141c9801e560c0a78151010e058c3f4806f2b9625740ba805900be01540798079039a1b242514175810e055c02a40ed86b6090c2da408d81da0152007c1d5257e0724125800f0ab2021c0b18041069601640ba808d03b204c4b1d85db257e054c0a8938b01fb0cec3b280fc8323080481d88d8811b10b40c8898f0119076624d84a101190756043847e82eb03cc2c2851b0119003e95f8151010e058c007895c81c7038c02a400fa57e053c043800f02e907260e48163257e0a540e080870fe20d2c2a0805903aa13b428d808d131e03cc250857b2ade172412394c52a3d075695f81c1010e1fc41a5853b0ab2161c3ca81d50f92547a0eac22f294107263f892bf010e053c0bac17500a9066e2f581eb28c5066632f87930f21065e1e0910c831b092419f41719dc6458c1e0917482bb0fac325801082b3127c008414da2c6105c7b6414ba1963dfc7ec919d215e024c2e881e710d904e635187f681bb40bc0da828680ab04e406e81d900aa15b4748847f12ae09bc118897e827303740ec82d500aa03740ec88230972155206ed35900a903564f9801080df1a5c1254055864e015403781391576035406e82c082730b2406a4131849646941204129860e2c0a06ecafb05aa0ca40ec801f160d015606e801f00a904767f587d723c204741b49485262e188c085837f050a0a6a08ecbcd086e1ff421a8ddf0c4e11f429b942881eb042c1a6405580de066c06e875d01aa01bc16080f5098a0474562899100aa04a41688add12560aac0988b190f1a0c540a3929b108e223c1788277100904c60a9828104f207542fe4129823a03d406a81290581015607a811d01aa0b0402a8129860e4b9458c405582521c5406e806f01ea04745628121098a0154160854f01aa3a3409d84c7119e4b945a7923b163104a607a811d01ba131402a82c10a9e1c540378ac5024201b4ad8883c823b007c06e40f581aa037426292e500aa47544748b4f01ea4a6c08e82d115a1047606a82c101ba131402a91d511d22d3c07a929b0a961404475861b20124b941708b1b251606d4262805523aa23ac30d88e9169e4a04aa981412b162c4c11e8233063903d606a82c101ba131402a91d511d648fc28092e500de2af41838b0320a2199c3f282d1158e2adc5fe95cb1582065c40440dd83b20b5406ac12903b20a343b2812903b20374411832f01aa047416b874510862314404822d12ba03d208ec76503b2208c28a811d03922ffc16b880f0e89037606a812903b201bc3b1876f026206ec06e958a826304a40ec82c1064214e2094c0d50ac601bc3b188230582007c3b7854b02521e2c0a9842302ce042c972878f121601b43c387448253007c037819b01aa01bc3b182c1003e1dbc3ac85632b922894a6387a1062203f6ae5827481ab01bc3b1882305821dac06a846501fa1e8c00f876f04fa11a432286b481fb1dac118856d08d209f448186b506425a0c48286b90f1614f48ee8311298d03563b5806f0ec603540ec823103b2142c160948b11d615b429c832100de1d8c0dd92e50f1657cc02a934b01bb150443240d581aa01bc00f819b02c5035606a87a10216007c3b784c500aa5694807890901af1c5437140d5803e1dbc262805512c223a45a7806f0ec64dd406e40d18f121c6c11e406f8582034415180d505660c8429c87a300de03f413e80d681fb053481740d78582035406882a305660c843b785390f46131402a896111d6230c06b80dd864e1e2a06dc4af0e461c6c2608421083e02641fb83090252225a06bc2c101aa034415182b306421ca43b586710a721e8c3b7806f01ae131402a854b029a1e3411e84c109ce05c435a40d785661dbc28684c500aa0c84394854b029a035c817876b01ba23ac30d84c70e2a1f5a06bc75910460acc19080db11be09f4471815d1152035c00c84590a3e12f431f40db898a0154159876f0eb2152c0a68961027223ac30d84c70e2a40bc484890b12521d12037c82305661dbc151850d0246131402a87590642152c0a6810b022e044c06b896111d623b430d8bfb098e1c54037878b066e1e7c90593ad2b520c04330813f121601b4268874480df0a8c26280550216208c159876f0a960c8408b811301ae2584475861b098e1c5438d88ed17f648fc47488cb027212bc28681230e52159c430814d02b20b6c3c680fd0572242c3a28a23036a0044484938b06e2158c25d879b0a8619741f9813f0d6a36d403792c509ba052c26f40d784fa238c06b88a881ab0b24068c2b3033203441608b0701aa2bec26280550f420c1c2838b030cce0b44442827e81ab034420587a081a34a740c683af0672053414e80d101b60354098895d1bf20974b318ffe8557004402a8b432bc60aaa160c2c1161a0b243ad42c1867a1d6c56582c1062a2c52160c33d062e1d6c5658b6125ca2c7caa28b4f11d20b042054317803e0c5a19ec33d03b2535438b433d9b1a) (q (ReplayFast.packedGroup 6 0x41487f8f4d1fe21af47d8410580660f04082813b1e4d0416001813d012e20a4412921b2452041411182270f9a0b7c2c79191200e13041bd42818cf600440518281009e177c0d2856308121a5c341835b050a0a1c09d8ff2850f0f0489b90db1eb20a947fb42858cbe06943bb83b100ce06fc1a6428188123b0c72c8eaf1cde39fc04980031052209490d92290f7222bc7668ecb05221f344f6822284ff2fac0948ba884e708fc0ab802b01d2032c13987cd04c9077603981dc84e708fc0ab802b01d209820eec01716f6181c1eb8c1c83a3263c02b802b09261264065815701d2013c0d2856302d610bc023823f02261f143e38750809f177c0d2856309d214ec0b58047052a1a5c341823f0cbe013c33d8752833f0934375418787823bba0abc057034a562c3f8814f02ad04b673c8fd307823f72065c057131e00ac24981a50ac606fc0da81c1001a03a4065812d033e4ebc21d80b30d5a068c29b83ff052a0a3c0e88521055e11f464182bf0ece061a0e8c5fb27461dfc3be82bf0bee01aa0cfc057005612640da800d01d2124c0e081bf034a158c341823f017a067c2fd81a303a21e0c03581dd05b107464d485f704fd068e4ae834c833f06d40e081a518f20aba096c1bf034a158c08d8361193e558400c834d0166053c39b806b1ace189a065c563085a48bc08d83610032053c0d281bf02360d34b3182470382032c90f87370e96359c31885c8819713b42e4402b8056216402380ca81df44841e091288057158c01586a102d6012c065c057034a044c163402b836a10a402585e507f2015c0d2898f0ac61a3c34b868301e2032c015865f06b6147c030834d06960a5421884e50f0100ae214868f11c2032c1d9805701e21a0c204802b1ec23b3c86e8003012e20a4412881f245203bc89f825d21761c1c0fb913907ba067a077d4f921b900ae0d2842900961a3c47080cb0766015c078898f0d060fe42b18c99081200ac1ee80ef033e04b42fb85f300c20d344ae809103463d3c7a382f91f11068e01680031052207c0d190b1027a43520d1c1ef0e0d04b62f281a5025a30ea0cfc5e5034a16342f8812d8bf60dcc3bf40ef91c2102402b80f101de0072015c01d005603be7338ebd0006025c412882b24522264a7c86771e1e097c779402b805600741d9800d025a03bc12e8969040a0d24303412d83de067c0968f82833f23fc001412d83de1b7c49e40ef9e8e433c00182090dbe20a400b8b7b102206ec30c402b805643ec7bf91b3110600b4414813d10be46e40cf825d2195032e02b80f1009606942b193970236032c1a64057834a263c2b18c99008604b429f815309860d2c02c807900be017402d82730bbe08fc347800d0d2e1a0c075815f296a068ca328057044a09f41409131227203bc671830703a10a0614090fb1fb246cc7bf880b03a2432c00881f1288603e4183860b183d0a061a480ee84fb45c48628fcb222e45e436f944284e7069409684c30d4203ac006412d825a158c0b480eb02d6010c0d2811304e601e404180290ffa1004470892c84e7158c0b5811b025a05a4075922f047e10da096c56302d605a407280eb008606944c78c990812091c38e82730aea044c08d828f0b56205c9cc868f0a7a0c1413e812d18963dbc8a490eb218a000c2cb882484fb0a3c14a827d04ff19a4132427d84fa03bc6718c4b0692409a13ecc4b0efa44c48a78349120d09ce0d282ee825b08fc2048fb51ea2443c86b8093000609cc4129115245204b411182ed051e440a13cc2c90c0909be2af86a1099205aa0e6c3ed0021065e7038e23130e1b5c71641918aca1aca0bed1710dae46020adc8bb002103ce3c987be81473afc0cb91108117439c1e090e280cb065402a400f8496176c098400d82c607540208087022600342f684cc801b0154051816303aa0104070800f010e1a4407980650696022c0be865f20760644240815b0019064603280a3001e0384045817d0cbe07540b18041010e0d2c02e80f3295206440e0811b00f248bc29d8a010946526c34194a082fb022c0ea81630082021c032834b00ba05f40e68295051e141478180ce839b021c4e1824b0482196ca5f85fb0b9105f604581d502c601040438065069601e402f805b00ba054c05186910eb20a243bc817d04024e0400781cd06220cec07c82c9019d07664248bfb027d0736007927f1bf203e4302857d0632033a0bec08702c6075402080650116003c3ac82890eee1de41a5807900be0174079811b13861a44147922f03824e8c0be84a329364b84313417d8712118a045c08b0fca058c079808b03b201940ea8041010e0d2c0e6824b0a461bb432d82c3055a0b62045c00f02c6019429d81d50082021c1a5811b14021d94157406581e6028c0b1811b03aa01b4070800f021605a4ac5852f0a8a022c4c5849f02fa2804032927f0f9640ea032c66500ca1e3c229417d83aa058c079808b1316017c02e808703b205f40e6824b0a461bb432d82c30bfe0b620e6c1631386021c14a828f0efa4e8c1b1417d8fca022eac580f302c6075402080e1001e1a4413c826f01161d643c084eb0a3e0732045c3e302fa022c251931d00be118c301824a84f303cc0b181d52b16028c070800f010e1a4432f903b001a056c4a8895c82b7197c81d888d02b619c446c94a900ba017c03c81910022) (ReplayFast.packedGroup 6 0x1b440781dc8763158c2a5811daa921c5408e43af8612035c00b802b032a18d43ac885d144a110c479843d1cea094431782cd0c0d0ea61d2845c84ff119c13f80d68613035c00f819504fe119a02ac30900a90c16182805480ff01fc02a415982b20152041c08300a901e603c8054874f126402a4399892e01521c8c48100a90e3e2468054871b122c02a40e981d20152073c0e700a903ae075805480fb01f402a40d381a6015203bc07700a903360668054818f031c02a40c5818a0152072c0e500a90aee15d805481bb415406e40098a6e0022095c12b0c3904160828604871707bc242437f8b6e20fa0fbc1f70e850df608b85fc850f0cec143426f8d2e09ba01ac50100690dee2a484e6805f00b401743718b8a160a1b1c3b307150cfe1d98390867b0ecc1c643398766190a008c3ef00210cde1f38010865f0fa4008432187b2004218ec3db00210c5e1be80108613124c0084305890e004203fc07f00210c0631980108107020c00842f98c3e0042178c62300210bbe316801085db0f4c00842d987c60042165c3df002101e603c8010858f145c00842c387520042160c3a700210ae628f8010854715fc3a54287a7521c620cfc1a7033d065606b805504fe0b2404e82a3050e007c0ca92471a4a0cec18a830720890a1e15182c9013a035c13f802b002e0a1c32f886906523492143c0170592027406b82a3089223a45a7929b25ca14344768bfb050e042cb318ddf148a232436284d70d821a24159c1c105410a1e09082868547035c13f802b1b5e007c00b82a31816349c94d8b4f11d2131422242a381ae00ac13f8daf003e005c164809d1b2a57a44748b4f25364b94693427f80aa0a8c450801681af1ec406b82c90139035e02a827f259a0acc015839b00aa09fc966801700562fac159850d01ad09fe00882b904fe005a15cc0550ab206544c78bd111a6270c08595ab11922f64b2d86a517322f7a13fc3270f6200ac008850904fe199c44282d116f5035e9728ba901ae1822159c02b17d61ec418392e5175100ae2b2802b10ba0acc3f082b924c50ace01582b3002e0a8c9ac8466856f0eac4c64287827e0b4403680cf183900ae15b82b30fba1f8400b802b01e604841518d932bd223a45a7923b1a4a4b94143402b856e1f8400b87dd0566015415182c1005601ba160c7150a1a04842b282c11b2623a44758b4f0c3648ec6929481021650acb028da2856f0adc4f542c1914657a4810873b1b250ade39a87470e7a0ada15cc4cb043d0ade3c982b7155e1594811821e856f0b2c63e809c85670acc04e935917d20b2c3d842b3939208da10fc6112c39033e0da821f019e08520f8cedf1cb607c411f8ebf1d3206cc36a8aea83e33b7c1208eb31cb60acc7538ebf03e221c2159ceb31cb6025c00e8dbb048e3afc15986ab1dbd0ace0da867b0bee54bc28f87750ee61b8ca1f42ab8d96197a153c63900210a96008849d00a903ce2b0869701e50a8e48c8054853b2004000421b849e03c6078805482cb011410d838f02ca157408d96628437159410d804513e60e4c3a380f28437086c4f992b2851b1b1c15f4287813a0b241678466850b3adc1dd83c31d690a0687c90f5077a3ae2077c3eb00220a0414280ef1d890a161dd83c31d850a061f5801122523b1c1de912284e746f478583c1234d01ae03586310f0108960e781b503ca13ec0eb883e83f3120c00841e5845e09020e8cf3d1e2a244479a4157909a2dcc0dd8c3e82a7124430a413d98a238e462041138dd214aa083c1e513562cd207cca591d25033e2fb81a70482092c32d85d30771032e4e68de103f23a7a060c5f50be21182004c4f10012563a033c1530609015e06083c8806b151c43d402b931e158c0d2802b092612640658035044a4ebc059843b0d5a06fc0e08295051e044c1ff819927460afc6b380cb131e00ac24c8035092606d411280b3051e06942b193af12ba055c0df80e900ae18c405780cf059a00ac24c80350196263c0da8493044a02cc14a81990d5a070414793a3048e019c06c87ef062206942b193af037e055c074805712ba18c405780cf090232643b682c901f102b600080ad0da242cc1539102815b430c8a34067806a00ac0ab80e90196126402b81a5131e158c9d780b30876070414a895d07fe06640358752809f0c4c18c8604806b00ac21685df036a055c07480cb09321204249846500ae06944c78c99081207442a08153029e057c11f82730cf60a040278067015a3ad47398e5f1d0a000c01a813d104a3be491487cd28460b7c77440ad815a041c577890f1cc5041e4878eb8815b041c75c8e6d1cae39f404980ad1d760a4475882dd0692081c07c410785be0b940458e5d1cc639443e6809b0d563992045c039027a025c3a68291011602b474487cd1d05022e78687cd1de1019e00884091cb63acc76d8e711d021a0c0018039027a025c4128171245217e43e680ad28460afc772870f1499013e33d80110812013c0458067078200cc8008f69027a025c0b880ad020e1f348bb829113fd019e09d8ffc809f0a042b1804f0d2e197caaf8066826b06fc03d410596fe0c1c5b64067840a0d2441785e902765692027c01103ba19ec02785df0cce069420483c10d2e1a0c32f835b020a1ddc1d88067026a0adc8ee86a50dc224949528457040a0d2441741058782))))) (q (q (q (ReplayFast.packedGroup 6 0xb240b39359088e152c26d81cf0a4e158c166857d06de01b403e807701ea1e3a1b7c01102cd073e1648167039e0044102c08303bb0b342be41cf82f20d7c1648167002e1b3c1e384c50d3105e600f816782f20b540bc8167059232e20b3c16702160aec1028bab039e34440bc81dd06be15241b7416795b60814524801702ce08dc69441dd840a104c63f801702ce34a20e7c1cf06be0774162c06502c507760e7835f0ac6019434881dc839f08140e7426f93862192102c2d502f1073e0bc82bb14922eac1bf8d2901e61a5c102805507220b4468b8c1f124606dc05a806f0676073c1488489058908160798715073a09bc2cc8691129608121bfc56d0f4a059c00b83a710ca1a3c2c8417982f2111c1bf856509b60e8a0bcc17903ab0aec25341798b4a0dfc0b3801703aa0d7c0dd81792d410dfe2d282cf0ab50dbe3c782d100da203c60f42238d1e1c0a0eac56d0f5a125425382310a4d05e6475861b06de058a0b3c1d502ce05e419d927e83ab0aec1e28baa82f305e40b382bb0f4a01941af822308ee19c40ea810b06fd07561af850d2d2623bc49088ed17f60b5409086cb0f4a04fc168806d183e0e6c18d834926e105e609081670d961e942b1806506be197c286854b2d260b541c788e911d605ac5a7861b02160b4408d8c1f073607540da8343069200d426390991ec205e42e6952a86fb0e2422d416782ce0d7c03285a50576129c0b382310a4e1d940b1958b2cb6050408585a50d32402c4678b4f05ae15f426d92810622210c1be41678b4a144c15d84a70d961e942b6854b0376197c2b988eb0c360dbc1c781670a6631f21c7c54118f90dbe085900b02361a621a3c04506790c261c3830885eb034c0a2419f86b6067a154c55725b50a66364821e844734440dd8ba2840b346c0dd8ba483ab0b5468d41c9a6fe40141c941c7844a06d41508299053e4e2c4ae867f0e221e549f041c5801a0656041808c828b0e941828460828709d411680c50179043e014847d05e903462628c18807b47544748b4f00da0d241a382c901a24a04228923d016a051407884650079034615d83db019e2db201ec13b00a256940198813101a218c4378829038e088c3c28f4b1ec609347a1402b80ca0752008c2bb094e048426286990a0e12bc2b8857700564c84223854f02fe0d7c45188e911d623b446588c30c364ca45fd801101e20e9c1c781590a4e1b3c1cb8953258a22b4038939b06d6447c1d085e70e161c8c086866d06f5004626d802b098a1a6499084470172153c15d84a702fe0d7c45188e911962d3c09080b511f2034c01e81730d9e158c29489231136113415c8301072a004205cc08d0392058a05bc24312b900ae2628699032a1b3c00f835f00560aec2538547114623a44658b4f0242136c05b852701e202d401e845128aa14cc18883b2816f131434c801f06be00ac15d84a70a8e228c4748b4f0242136c2b180f1007b02d4062824302e62574337402b898a1a640ca801f0576129c1af8547114623b499486cf002e1da401582b92a220d642b1857d075e0d7c49180b701721a642a388a311da2fec0908071095e23a428392c5072e23bc49088cb08e215c42bb878f038a245c1b4803c8057131434c81950d9e007c15d84a706be151c45188ef124223b45fd932911d2232c00b84710242141c25785710aee1da401585270ac601541cb835912464b14038857d017202dc3a7919b07c2042c08b878f038a245c19f803d86de0f04385892f0d4e1aa42cd8ff90eaa050c15488148057131434c801f0576129c1af8547114623ac91f88c311d21b3c00b84710ae215dc3b483c700564d64223867101a20dec01e823d021e1492015c35f098a1a642a388a311d6186c36780170a0e1e3c48b871500564d64223402b88e219c43ac8781005618042be820511a9065600b80d3098a1a640788195071a0c14293835f07f64e6c22b810b11da0f849948bfb1c7e15f21f1c385002d0f7e0ac83c887bb056400b43db894e0b245c743d98bc20cfa1a7c34f002d0ece35287ee86ff598c43241d7836a075c120824b0cb60dfc2d8435f87b20ecc15d8d0f06be0f641d985190576343c52083db0592197c65a886518f214f440c43db87b20ecc15d8d0f0d1e22121ecc51905a2306a1e9d4dd002d0f0e4a1827509b2054411686c10e3a0b4a1dec2c1066d0ece28c83b3059232d21dcc0eb0ff90ece52082248763010403b8028875f042c1f0432b874a1182184c2a50b090ace0da832b026109fe0da85c9048107761cc86a30b0a10e421a83870d2a012419f41958722035e06980f0813b0044add832e805706d411982b9054e1e0200bc2bb032a09fc18480170056065431a854b01ae143409088a311da2fec1d7809d25ca110ca63831103ba13bc15c96a30ec2181c14380730e8204fc08582b283bb035c0908309002e00ac0ca86350a96228c4748b4f098a112c1d7809d25ca110c0a38173016a12bc9d983f311da4ca442e81dd0de61b24b4782b718ea118c3ce8391060a0e541f287bb0c020e820eec1950612035c00b802b0c6a152c45183af013a23b45fd81210a1a1d6442e81dd027e042cb3180c31bbe135a0eec195005618d418480d7002e152c45188eb0c36131422583af013a4b94221878d095e051c47488350f7614349d983b100aa04845a781730882) (q (ReplayFast.packedGroup 6 0x59c120403585ba00d217ac83b22d21b548b642ed8fde197a16ecea305be0b7487042e984ae03c2172d1cf295d0a862f894ae852f0cd400842878b3a168434a82a2813b0e1c1d2809c84f70c9c00842498b3a1684508423b8456004211ac22d045e00a41b982bf05160a6a102c4bd0a6e14ec4a8802883d71bdc2fb823883bb1b2417a41d781a631d20eac85b0dfe005a02cc00d02c6270c348808701ee0924020805901061e5c1a588b5068e0de410980250481071e2f8823882ff020c07b413b873a14f445240dd81ba04ec120417985be004206ec13b2092058c14780dd03d600420b3c1b5001904ee015824901ee003412b81228057406c797802b206609240f38259049e414ca6d906d203e213c2f79261260d048e11f821300e104762ac83870b090406172801081bb40a4172904081b71e544d340d1a5ca0042067c307002101c64688701002d00f6174803585fa004200ac01505924e6c01a8b95019e0b445b94035802a00d41b489170e2a0b248ea88eb0c36140c008885305a240242b187d7007a0a0c5bf89430252199c05993af0052092c1478406807b1f5c2b181b5019e01c481a82970482085417d867f2406316200ad1d511d648fc30d80110a06042c16882c9027600f40388283002a0e445ba810109824d649438b7e80e3033c06e403d807a01c40678b7280e312fc1b5823326fe1e9c76d403d972a0ddc141401583aa0472008c03d00ca0d7c2868123002a0aec038816705a2136c2ad84a70d3200443ae854723aa01b4075878f11d6042c30d893b01a219440ea879481a3059c038801505a2156c008806d0576129c01e806506be048c34c85470f1e042cb318ddf23aa23b45fd932901ca03ac3ae894309b6149c06882b900fe01e406181c903b90346036834707f611cc1b58d45040e448201ec0150057078c0064015802a059c01585650e7a09ec44a81b51fd60904125865b0d261ecc2279203038e25743bc80771c9500ae0b384c5002a034406d8563005601f403b8179010e092c3cb81a30d2a00f20bcc07700fa158c0d281bd0f2e068c01ec33f077100ae00a80db02ce004400a84c500560d7c06882bb00e20c6c06781b5070a18045028a0719662e3c06e824b002e151c08586670f1e00f4ad340db82ce1314015835f01a2144403890210ae623ac30d80db019e06d465982331961036e043806d00560d7c068851102ce1314810857311d6186c15d8071036a036c1198ba519661e3c0eb810b0565036e0368167098a00ac1af90210576036c5d186e5056500ae0b3817f00ca4dac3f98399005601f403b92bf0b660d2a0a1c55900ca0c22068c167054e020c18d401580e2059c14189db0eba03440bc835f23aa23ac30d80150286305410282a1122e25041fd810b06d2030cb318ddf046a0dbc11d4235846a073211dc143182a276c0b3807105061d740bc835f0afa0aec5b680d105420fec8ea88ef12421804180801704761cf43ba8c21003a19c411e86e7068a554a11dc9db02ce01c4141875d02f20d7c06882a1122e042cb318ddf002a030c0a18c1507f60bc415f893b001a1f5c14380e905da08ea150c143182a0054006816701a2276c03882830eba05e42be835f0a8e141c15d8b6d13ba276438a91e10c020dbc150810b02c21e3c9cd803d05de0c04178801711aa19c46108af912250a860b389db00e20a0c3ae817906be050c60a80150e2a47841b787d70c02003406891d511da2fec99480c32cc624ec6ef828701d20a8417882ed057e08ee27e813308fa0d3411d8c9685434e6c09d8d44850f059c038828313b61d740bc835f0286305400a91e106de0814068828705424e6a1b7c47308ee0b861808016854304ec2c9428782ce01c414182052cc6377c00a875d01861f5c0a184c5013a08d627c8286840b050c60a8015001a059c06889db00e20a0c3ae817906be4754475861b0a8e250c15d8b6d00da03ac072878f0216030cb31893b1bbe1e54102871523c21f5c4d3834d00520bc420a8c96840b25041fd836900fe07761a68029192e08d415f81cf85e20ef20a1c015001a059c06889db00e20a0c3ae817906be4754475861b0a8e141c0a180eb0239050e00a816701a2276c03882830eba05e41af91d511d6186c2a38507028604762b184c50239050e0b3807105061d7419d8143022e06fc47a804c802b059c03882830eba13bc0e7833b0ec2050c2198014839f07740e78167057203444ed807105061d740bc835f23aa23b45fd932911d6186c60a939b06d60fec119858b02763514761890f1db507760b382b913b601c4141875d02f20d7c239847908da305400b8845182d073e0b382b9001a03444ed807105061d740bc835f23aa23ac30d85470a0e0aec5b6806d01d61e3c08581d5182a11cc0e741d5aa92216438a86f10541073e0b380d10afa003407584c5182a0d1c1b5967722b905e60b3851d00ca00acae58289257d048e262816681eb14c4b3040db80e2059c6588a3903ad01c616484db00e2059c17081dc80e30b240ea817906be1434164816726b2111cb4988ed17f623ac461854b0ae215dc2b58017024603d40e785270ce211dc26280110d3208141b5939b07f601c408680db13f1073e0b39359088e152c3ac84db0ac60ff41c88435125a1774008806d008a1e3c206810b051205aa07ac17906be) (ReplayFast.packedGroup 6 0x8e42d483390022005c0ff882f095a1a7caa292d106b107fe0088307003a1dd43e384d7271507860f08c510c52366c1358511123d07864e994fd11d22d3caa28333094903ce00c824b0ba60e9c02a81e101e652bc2fb821483c3021c00c80eb027701dc3cb40f3849600641208625135e22742e980870bf6041c31d819f01e5041e12585d30032090444e8087074e01542f889870b7e09440e394af06b603ce3bc821501d61e543cb40db8032055c1d3805510a61a5c39e824b036a0ce205bc7790fe9017e88b91790dbe45c202dc011008b0c1c01ac2d118a100660228859016e0064023804104b203c200cc563008a10d429b82cb10b2006403280b7058e04ec34a86970caa021c01a805b06b6017c2df86130481017e043865f0eea1de4844806113cd016e04383c900af01e44ae403582761a5404380f30b72021c05b82cb058e019409d86550d2a006402288590ac610d41fe84090d2e2f3402f853701e6009c008803504ae03c402b8251047e17ec00b82bb00b642243bb81ff01b5016e0788087020600a403b805b1bf2041c1008283009e428c0428f7080af17c42df82390eea01dc4f39088806b021c12081e100ae0a3c8448775006907860728261041a01744d340f3816e1b1405b82cb058e019409d869504aa090412f80f103b2011442c825b0622102434b8bcd0ac610d41fe805f0216199c00b80870576189c3e683270eae1df413e80f300221c5423784790512366a0ecc5f1042608e202fc01700ca021c32f805f04b6095412f82a101e611bc23c8c7d11263662079d1b321963dfc87d8fd90c1e236c001405f80ca197c2dc40458596019405b82c702761a5432a808700960904113825701e21944022805f00f2016c19f864901e616fa083c46f08f2082c0838c4280331ff4113801882770c0421b40b7816e0764111813b044e1ff209dc0b7002e168c09d823f05fa547c0f0413b848208ac1658065016e005c09d8563002201c421a83fd05fa090c078807900ee01740a5846f08f2310c6cd869f060e2c1217ec08712ba0762140c5fb0be618f20ecc07110b102de04381d90482012c42c87fd050202dc0784281810e086ea8f895c83b30a041658065010e158c038822d0456216421a84370b322f344f4823f0a6e1a5432f835b05da005c464821b049a01b40858011010e0aec4ae806100ee13fc3bc82e504020a0c0829375024e0762030c79500c203c217cc2b9039d0b2e043800d01ee04e43cb422780e20c0402585dd010e158c12c829f01e2012408d8226858f0e9c4f4868f06010a2618382890d16531c25442898f1a141c46b42818ac61a0c45b4263802259fc1968c5284171a7c105831517ad033e19380ce834f1c1400b416b85f2005a038c1a700e2098c5158269045a090c4ae804b03ca055c0b58071145602c61ad96630fb501c60d380b10096079417e804b048206a40ab816b008a52f419f839309e60b2c038804502d60b1c1ad82890f8e10c2058c2fd008a157c025829f02ae05ac0f28087050200a418b80b100f10c5e043815702d60c5c1ad8b96862f012c125868f062e016c022815700ee0c6c16384c501e50c6e18b84b702ae05ac1e8823885fb055c02582410437094c07841a78096055c0d38045043609020d3c1a702ae05ac025839f0482093c17e834d00ba03c2184c08301e10bf60258241049e055c14f81a7144203c217ac35b132905ae2ee85d700e1055e0b582a502ad038e0718158831f0c1c0c742b780220c1c3d5419f8352067a0abc15702d60c7402582b701c6090215bc04b02d60c74190815702b3086400641578096092c0b5815900aa0bd415b85dd0cce0c141208681010e0c8418e8369002e1f741ad82fd0576055a17ec251049a21da0abc8f70432055c42688e511d6230c1bd8b750376311a15bc04b049617740b5815900aa0bd4340808704821e4c43f40f38cbe0bf4079416d8856157c19e416b82da012c47a824b0482021c2ee865b01620d8c024855f02c605ac074853f061204c4a8882b70e66487c27593808613598c043804b0496090432d85dd0dda1be41a842e385c61b0c10f416d860217742168363016201940b643018096092a17ec74907b10bd612585dd02610b9617a883b0dbe1b5c8ba42c796a625a400b42c3869628fa140c01b022a0d3209cc07701ed012e09c858b009504ce03c8028809704e49bf811b0bca012c1cf81a5069a06d42f2804b01620b0c9bf82c707f20abc3b2813309f9078612180f0827307841cc80650271078617281a5009606d40b385e5073e08fc0f082fd085a0a0217ec9b300f202f40d14281834a03c4062828083c30b94347842d08521a5c02585e5034a0cfc1b084c5069606d419c865f04860eb4078805d04fa0ce432f801705fa44c40f091b30692219c2ea42fd88f211bc62182d71b310b962f2804b036a069412382e5074e015400b833f0966131432f833910b609542dc42e5848e1794025839f07f206942c886a124060d840d1833f048601e40784285879613541e742818486068a113c33f00f2068a0f0c07900ba183c86441798c8e089a09bc7930fc2007c1724057879204dc0ae805718a605e209bc2850501029e0d3834b0bbe078403d80a7192e14f432c816b057e0a546414101a1b2443c883813702010bee76c83c122a500d601a8a2685bb))) (q (ReplayFast.packedGroup 6 0x6d4192807316f10226170809e80df0b5428681290cce0b4412581b516f90096009802507ba05ac04380f1050e0314121895d009a00a4145810909de13e419740258026021c00b8025019601bc057807b01e20314121895d2cc60d42012c087002e004c123824b045e06d432080250166078415740258112091c04380f10486009412980b0821f15941c0402180960964038401b815a062c3af81f08027021c075811301ca02b400982970476099a009c0e5002602b404380e501d6006c01082c7045e048c1258227042d0086126820d0481006e056826704d208bc0e9819f0b420a22009c0ad010e004c0d3801b00420abc464833b0eca043cb3141a7815a069c15740138026010c020966303aa07d20d3c33b09b1044e05e80ad03e6044c0d341a5858207ac0d242c1810e019415d82b702a5073629881b9880a068a0d2c0190c1a57a44748b4f26ea0f4c3fc415581d60032034c04b00d216740dc85e323c20b7a034c04b02aa073427b82c10f0206d40d280690d1216bc38941558032012c0d2820d00ba0bb417785a705f217e40aa83dd01d6325418f42ef841a01741768731034a1c4c27a42ed8ea6478448a42df80d254640e641c78d96071a0ecc6cb03b104de365813684731b2c11c42db8d965442169c6cb07850ace36582b2802b0b6c00a42498d960bb200bc249002d0b2e36594ae813f0f7c00b4011813e0042033c0670021044e0898016801f1b2c007410585b60412163d66f002d03b636580ec82631b2c09841998d96066215fc6cb05a500263658008831b063400b412b85b604aa15bc4b9002d0ab6365839a831700440c5801683131b2c0c442a385b62222150c6cb0d390a6e36585b2852b0b6c17b42898c56005a07dc0fb002d0a1e5088016850316ec00b427d8fd2005a13bc8bf002109c63cc8010811f023c008426194ce004205bc6cb016d096e673801084570b6c46342278c42005a111c6cb0e7d087646e8010842b1b2c43b420ba5aa0042100c6cb286907fe365925683f70b6c9c541f585b656d20f9c1f5002d07c6479801083db1b2c98e41eba642005a0f4c6cb263d0786453801683ab5a4400b41878d96437a0b8c6cb25bd04ee365963a820f574c00b4027804e0042079d3b10021036e3cf8010819719f400b40bd8fca005a059c6fb002d02be3748016815b1aec00b40898d6e005a03dc6f7002d01be37a801680d7084c125405b9cde3edc1e08fba809b06fc026405585de17ea00cc019001a021c09d8087003202e2027d04b205a1b548274019803202bc0374019809e00640ab82bb01d203ac05683a7002e0e4402a839908ca102402d824100d608ac008807b0166461c12680888167183c05986d51eee021485440b39eaa0214848407b8496199c00b80b30c1e0f0403d824d04320784083830703e205c203dc07b04e102ce044824d011609c2044c24b0cce086447b81e1020e0c1c0b88edf1ed242fc0448fc681173bb47b98fcd214a024c0fd81ec80f71b540c3406b8032016c12586670482013c0ab82bb01d602b41d38017072201541cc846504a2086447b822b04aa004406581e1060e041a02dc04f0032055c2b180e901d602b41d3839900b602cc9d78047048e021c00b807b049a09540ea865f03460a54035407b8e5a1b141518295051e230202dc3270022177c00c80870d0603a41d3823f017a199c02781570576158c07580ad002e0e641c8805508ca102444f81b50346036c02d80f303c20c1c083860f03e6096c03d85c7055e43b4262808a83c3078430780a281e72d6c3e680ca80b7598c0da8327010e0d6c00b82ad11921f4c15f865f0e5e1cc414d827700b6022c13582c90505028e0f58b7e8117004400b8889043a041c30780731cc63ae40458ef680b7004400b80a300b6222410e88ab0c1e041a02dc011060e016c0f089d30c1e23a41418dc516fd036e2ef868306b60a3c14a908911820ab431340cb85f6455a057c01902ae214c34b82950165013e00c80eb015a0e9c1cc889d015e01bc12582410d2a013c0cf8218809f08ac15d808701d203ac06d825101960044188804f05ea076c14140db80220c4415d808711ee09a402785b920460a0c3e28ddf0cbd02be188801902ae021c07480af04d2098411f80b3052a0a3c1439088815f0c4406d82470bbe02ba06dc01902ae02b41d38399047e09440ea80b30d5a0a543e882ec815f06d400c889d0622055c15d8563010e03a407580ad074e005c02a83990812091c13386670d2e109c193835b0b721b1481180110cbe1f1425d854302be0d541b98ddf0f0213fc05782b705be22243e780db0c1e013c14140db9e9a43fc87a86bd1fe102be0e180af0b822c0c41740af862a2dfc0948b78815b03cc0da80f30bb20aec06d889d010e00640ab83a7002e0e6402a84650672003411c8281038e03a42fb826504d208b4115823f0622004405993d1051e011c1f984c5015e07a4168828304f202b418381eb92ce31420f4c011111212bc10e878d0a9e041c0f4947d207a12b20f4c01111d20b349d984aa820f1814a63882e81e70aec06d80870c0200641d3801707320e4402a84650496090433385d30456004408380f3001a07ac11c80eb01d216a4134831103c21e340ff850928fa152c58188eb247e1ea438a81e9298e04120f4c1e927161f1c88e41ff8622) (q (ReplayFast.packedGroup 6 0x16c145823f017e03bc0d6c2e9215903be02d823f0c02055c10180ef04a23a940d68e691d36395474a81d1807223f43c241ad8c02185c0d68f151f3e2e347d141ad929e206c40e9261104e1e140e840ef851642a47508fa71e7e00e410482e680b708fc05f860100b6424c07781ad040703a411f824f02b106b60ab90911d2e0f0479b8fa10ef620a440f89cd0cc504960b0949e81df016c11f80bf212603ac80b405b80b602fc7ab80ef1cb203ac79640ef80b602fc7ab81571eaa0f04101931b00a23c640748f2c80b71804092805b01de04ae174807080b704ac0928157012606b402d8fb701d240c20d6c23f0c02080c47b824f1cdd016e04980070c0204940ab81ad0782016c0748e8a835b08fc98d8e6f027303a40714125806e02fc09580070126066c09c80e7024904e67dc824f216d04ae2e29528824b03ac7ca41238f6e003a05fc139017e049432d823f02460d3c7aa90910b8a54ac7db80e52061048e092823f0272048c23282e91eba425c76583d5000e24da092c139017e04ac1809124817f02fc09581390b860eec33c8f5a817f0eec2e18139024619e47ae8139047e170c1dd86791e6e00fc7a8822d035a1e943e68f53024a2b0c187884f10aa05ac44c8831061a095c18a80bf1e3108b67b09099006e194a0d6c23f0352095c11682510d920d44007860106d211941dd83c902720cd4039807900fe08141a587c505da22d40b08f2106aa3d0479b81ad1e310d561b48139082e26dc3f3818286a304e47b089b71f810d3e0b285dd04a50d1ea79886c84171564032820a813b07e404e42618eb20982027d35903a9004e027801280bf017c00941c7838e004a0ecc1d90025063e0c7801285b7168c0094137826e004a11cc23900250066009801905b50b4e1698012839300640e442e585ca004a159c0190566004a19fc01906c509261248012853b0a7400942cb8596004a0b2c01902c9027600c809c832f065c009400f8026006400742b18562004a09ec019027905f60be801281db03b400941318026006409841998332004a15fc019057e004a004c0190012004a064c0c900250ab615680128313004c00c818886470c8c00942a18542004a19ec83b00250a6e009801905350ce600c8424866b00641f8423d847a004a199c0191b590cbe2878012865b006445c40b7816e004a193c01910990c8671f8012863f0064458431d8032222c00942238032088c009431b9602004a0a4c14900250c5e2678012842b0854009430b86b2004a17ed5d900250bee34280128403004c00c820085ef1c8400941ff802600640ff42f5ad76004a177c01926fd07b600c81ed00250bb600c8b16814b006405241e9802600640f442e19272004a0c3c0130032061a16fd679002505c6009801902e104ee00c813b00250b1e00c8efc85830064a1e40a18032028215bcbfd00250aae18f8012852b004c00c94e685171b54009426b84d6004a144c01919bd0a1e366801285031b6c009427d8da2004a134c6710025094e00c830b0025090e00c87de846700646c742278032361a110c0190fb1085e00c8d9683eb00646c841f380322e520c1c019030507c600c87d483d700645e941e180322f3a0edc0191379075600c8cdc83a700643e041a780321ef20d2c01919b1067e00c87b4831b0064545418b80321eba0c2c6dd002505fe36b801282d711ac009416788ea004a09cc6df002504ae36c801282471b4c009411388ee004a084c6e10025041e307801281f7182c00940f788f2004a066c2ab0025032e00c860c817b006461f40b3803230f2057c01916e502b62388012811f1b9c009407b80322f52031c6c92d1e14f41ab40138026021c0b1808f00c60a7c4ae40638496004c006813900ee01ec0ac80630119027e00c87c2811f004c0b34089810e00340b192bf01ee04e439c407382fe0032037c021095901360668364804b0dc4a95401b822e0132009c013011e006a010c019015e1ed200bc06509590056085813f00da03c2009c019057601940438013002e005401287b5095a08c422983e3098a0084417868b06c601cc1b580bd1df5009600c8015004a1e3404380170026019415d830700de13140108363031a092c123809f0442051c18a82f311223aa494d406f80320054009806505760b5416882c9109a203c6744015804a004c15d8089002a11244748b4f253601ba00ac019060e152c043801705760f8c262802106c61424b49812911d22d3c00c801525362ddc0c180730649022600c8025010e005c00982bb01120f8c262802106c61424b4988eb11da186c9948bfb015a1f5430284a908e601cc1b588ad1d86081c6a240ad810e531c188828081130094043801705761434b4988e9169e02240a3954503765a2c1888295016a02b48ee810703b60d4a044c2bb0026134c16b8605101e00d616784aa804b021c15d8035004a069425280fb04fa134c0da82d70c09009604382b7006a021c00b8013057602240598bed015a01c401282d716fe23140da8219045e067a059c019253606ec5a7856f1b2d022600c82bb098a408401085090ae623a45a7812b002b4a6c00a402187ba022401080f0806b0064009808700ca0aec059834f1b5a0f8c01a40b3856e18a2058c2bb16fe020c03e8077036a0d2c0c2823317c102be1188452813f00640c68001179e) (ReplayFast.packedGroup 6 0x7cc19482d1043a0a0a04ac059012a016400882bb03c20b541198099016609ac2a980d081330634112409580220b240d24059803e00442ac95c901fa016202ec225015d016616a82c903a9004600881a7057607c402c8065033e289413d40598022069c15d81f100b2067c512821d063d01660b1811703161564ae481a3003604ba008c05d0022019402c408980ca022202ec0110316006e03292bf02c600340a8814f0761004600d8511057607c4090819f0a96228c4768bfb00ba004403680eb012356c409f40118576004419c80588023006c02e8019033e152c15d81f1114623a45a781210f4a1d7400894c7028e0c440b980b52d1e14cc2a0837505a501760cf854b114623b45fd932900361e94048806d00b9024615d851103e2048409f810b033e0aec07b80dd065a598c159824306165a3c110401b857607c4090818b0286067c2a5850d114623b45fd801b00da020c03f8079027e090c08582d7069a074c29885330abe1d7415c89430186377c0e4802902c603ac07282f9082a0b0a00dc14300360176068819f0a960aec0f888a311d22d3c090814702e602d4078401b8286067c15d8059065a1d740f887a501d20344a63831102ae006c1694059831602e2008c18b0021003e048805d00b21e9415d8be506360b241688ce9189e06d4007827681230b5402ec07500b309ec17d827b0f1a01743d2855104d20164af488e911d62d3c91f87a90e2a1f5c9ba847b0eca02160a3968b067602d4169405984f6017408987a5019a15446fd88e92786154402c8de702ae4ecc83384111e65017615d8551022601746fd88eb247e09a43d2827b0f1a0adc3d4871503be157c08d82c680bb0aec02e84d280eb0aec037405d85f609ea02bc00320950156071824080a706cc0988241049616f40018f691f8e21f484e404988ca0574072829d05ca195414a82bf031216f405f8f691f8e4274888826b10f900fe0af816103fd00ee2ee829500e100de0fc83568063176c129402b8ba6195414a85f10aca172c1b382ca8047021c123824b0096324c3f6802306463de48d385d904fa46a412b82ff00563f4c652843f012608b43bd40238496012c37e87ed1926091c04380231f0e0a0413e82691f063e242ec85f101b2043c015830506d60b2c2ca83490c3900ae2f8825514ed008e125804b194e1fb46498247010e00e420e8885001a03a40758fdf194a1dec028882910be207c01191bd04e6082403a40238bb2008c86985f705424f7411c822f0572015409a9460804707bca748707038e4712005cf05047e43ec04b88831052209442f9229071653e4865825d2371001e003806d0576039c0758087001a058c0f1808300fa01dc085834b257e560c0b4854502da157c005802320ce00ac1b5878f03e100ae3c784a8804701b4345819f24720dac0c084b50006449c7e983f7249243da005c31d0f1e088c3144007a2623dfc003824b05b646dc0258281233a46cc33a85d903b1001e04380071fb2039406e40079efe001c85792d7110d001e7bf80932262012c11f85df233a43eca938825105a48a443c94f911ce09b48dc914f040e0a5414891b30b962432001c0ef0b8a016c0fe800310fa0a2c05f80071eda3d9c0ab8f65033a213c930891104a23d0a003c00300b603bc0fe85c5017e54ac0d7884f10a2498443a8911000e53ec12a82511e89001e0fe85c5035e215c410952b05163df40ab8f77007e001c07584551cc9001e1458f308007016c14580030016039c0758f990476002c001805b01de07f40aa808301f603ac07385c5000e008c7ce40078006002c073805b01de07f42e28f1b006e21b4003825103363eaa011c155010603ac073823f02463e6c0ab8f971e2606bc428887510aa49ac042836b0e560c1c136400b800600ac005808d02ae016c300812d0b02006414580ef03fa1b24011402b80b60a2c07781fd0006055c00580230b8a09440158e511cd600dc4368007033500ae2e28b270062215c410834700ea014c78b40238c0239dc7e890f31e3e16241ea400b847e180409c400380b603bc0fe85c5051602fc001802b004600dc42b882100160d1c1748f008017016c14580bf00160ba4835400b80b603bc145802b0046215441c85c503fa21b40058037017e177404f833f009212fc1748111201900ae05f82e91ef9000e02d80ef047e196c05f81a9069e015c03b808300fa00ac07d81fd0b8a199c78e8fd91f9e008c436812310aa215c048800b01323f5c935882d005200ec0018f8f0302040c393870d1f85015e32d834f00b603bc0fe85c5047e199c05f800d01ca0aec6ee8f1d1fb2376c7e7802310da048c427885510ae0244003800b013202547eb926124d620b401d80031f1e106c020805701f6269c1da83bf03020174393872b1f5a1e2438593030a5a049c13c40578352015a077c65b01de0d3c02d828b047e02fc0ac90ad1e76429c1289087035a07447d241ad817e08fc0ac80ef00570394015415981de016c145823f01d6407407780eb0cb60d3c11f901904a203bc075805b047e056480a81d11e55056611f80ef01d6039c7c940ef80b60a2c11f860101de06b40ab89a102b20944101422d80a20912101c08d00ca006421f8203078239a472a89011d29080e8428f3912023e8a0acc0e904ba05620d6c05b051608fc05f81ac81df)))) (q (q (ReplayFast.packedGroup 6 0x1a9400a88c9046a0102037c01100ba010c0da800d13660aec02c811300424d643ac801f04f617040d882cd06220b4c3fc40358022044c02c896111d6186c73088ad02161c5444a8011022601644b088ed265201b41b58285020e140415a839520ba00d202ec01100da044c02c896111da4ca4475861b0a020174730836b115a0ad4085828520ba1c541ca8107112a00d637786c901a61184075803480bb0a7c01093590536017429784bd0a760dd4099405d80420ae402e40639faa3deca9590aa80bb00849ac829b0eb21e5414f895d018604c202cc01104f600849ac84c50c3a09a42a4878d02263c1c475923f0f521c543eb88e9169e1d6400f82bb09520214151404f80223d9c20e915c8083090413284f501e100f6af48010806f1d648ef8170806b33840084027802257548954021807a15b401b80270042033412d4021804200f401a81bb006e03ca01ec011004208c401a4037806a05bc01b8041007a0014037403d8022010401e8167006e159401080350a9206ec8a188e911da2d3c99489c30f7e1c5417084e1065e01b40a3968b016a0232020c011004200d402093c302c5010601b8021006a009c027805903761a444e195830a76021c02080d30119010603b80410321016601b803502de1a4c03787e124c6009c2b28087043e1cd41c4404f806e008401a816f004e013c03780650d9205ea027c1bb01c100f60088037009e15b402c80210226142ca4588e9169e00d40dd8027074a051c4b3968b062202d402e8199007a018c330840280c706a43c986c90e8e1ac201ec03d0526058a02ec011006e00d4010804f0376044c013896706221e4c349868100c600f40d5805c80c706a402ec6c90d6101660138d2300420b3c01b8565004e1fac14c404f8aca00d40b7802700de1f840ad40378022008401a8231002200dc01a856d001e02443fc40378022008401a968d004e03346914021804e008401b8fed00b900de01a816f0ffe009c0328143071a0aa435180ad0c29008613d8011004201d401b8715006a11ec3ff9375108e186c456866b0a2a0352010c03708f600d402780af0041013e0088715006a05bc013804f070e07e41a0861500c6154413d93750f1a591a01bc47b013e185402e80b3006e09ec085803502de049c013937510922feca66811700b202742838e8e806f0044013803502de15442b58bf500b212bc13d814726ea1e34423883707e61b2401b40b3813e017401a816f0c2a1ffca6680ad80b20b14008816704d2009c085818107e6045c032838d257e0eb41a5409fa4c601d601a8021015e11ea01ac027006a103c2694035802201d415d800f094a027c15d803480eb004415d84d300ea14541c3805905ea0b7c72484a480eb00442ac802709a6201c03a800524c61f841a086930e2a07e417182df00b101d600884d3094a01d402c82f5028501d608d82c4804f01d42b680ad057602cc05e80c901a2032c40384a5063a009c25480d5ab3e599ca668737204601c2013c0110aa20fd42b48559095e1c7c013878d2aea1ea4085893f0cde22ca065c011019602f603a8709058a02f408d866a804f036c01340d1802201d41c38515057602b406884a505ea12a2068c01101975a3403a40c9802208c435f40b380ea0324059825f00e25672064c0750576016406480bd0d7d032600880750ada08c438480bd80220b140a1810b019102ce00880750ada019405e82310ffe02ca05ec07500ca0aec40380b380360232056c0751d22004403a847f100e5a343ff407580220aec0378075001e02b43fc84a5015f024413d40ad857601bc03a827b015a134c048847a815b004415d806f022615246fd88e9169e09ec03a82cf09564f0c090814701c203740b98019016a065203ac075002202b400780af0576054a057c0ad057602bc0dd809e815f1ffc11b40ad80221d9405780ad00420cec10a86a512a609bc36085650f260b040708083011a05d43f88258815f00440078637106608da056c011001e4a74252809f900e08da04cc16701b9025629b837c8123004418c93eb2bd101ee08582b280c7004418e82692786185202ec011001e185202cc0110cd65a34254404f83f20472008c04f00b20aec00880cb00ba4d6419c405d80c60174232807280bb013c00880cb01e6018c06e805d01060552031c04f00b2067c15d81f10022032c28480f70242018c49a806d000e23b43ee8bfb06720242031c04f00b2067c07b827b00bb0164027819f057607c449a88e9169e0044065814712ce5a2c18880b523be0ce40464059809e0044065818b08fd013e15d804f002201640fa935905aa08ca02cc06505a20b5402c87f3017a270c00287e1255e1a4c276827e80b3004400f8216809f0164027801100ba0f5c164846501ee02b41448063044d017600880d105920a22027c059009e0f5c94d80f7169e035447491d50305013e07982c9037603440274059802201ec16481f303b608da008c27b00b2019400883070f4a0ab404a80110576076c16481f305a2017204ac01100b2025419482d100ca02ca04ac14700220c54183878d2502211c0da888f12620bca02cd5b100b20aec3d28095013e026406681eb1fd219cc08d81828133004415d809f03b6026404a850d0f4a034409482d1044a07a204fc0990022025419480d08133004404a82c90576) (q (ReplayFast.packedGroup 6 0x92c025801e802b004400a80130576059c01580410042011c19f80d7002e048c01d40178022005c0b3823f009244b47ab912121b20db41b5809716ee02a41068825039642da024c00706920b92020c041000d0086069801100260aec0b3802b052a1edc01d804b0cce005400b80f1004201dc1d683f301ea327c085818116ed00ee008801502ce09040018f7b236242ac2e780d32a563f52015c6930bbe0162010c0110caa059c00a8087052a15943db802111820a32010c0f1010e00ac01082408057001c001825522d244a41a291888043010c147834c802b004400982bb02ce022404386010076008435285f1059600543338655130e00ac14a81090bf61de44928061254a210445e808101a638e429a80f117ba01b46a28932802b008400a824700d60ba2010c021008f021c023811502324724063804c80430084023c0f501a6117a010c01102ce00ec19f80dd00420054043815f02c2034c078807700d6084c108807d03fe0904023814b0f66015a00ac03b01a6005201dc5d3091d004e009803b0092016600881670496090432d8003026207b42de801721563dec43e80d31fa90126009803b008e0124069801104961a4c0b38241000603c40b2801521563dec0128fd480930044003801304960904001803b008e01243d9856502ce199c04380d301e201b403e8077069a015c3528109123a24945a788bd079a48ec11d40578042480c23084f70052040c1d5868c8093004400381670496021c8b891b30706362c01581e708bd011e008800702ce092c0918041a2e20d24898403b810e034c07883a900f201fc0e640378496021c0918037019a1f2419840378d2623041c440359a320042013c24b0482196c1a7812a8027012c00980f503ad005e008800702ce09ac0839128802b030411c40138022004c04c80728027004402380650026059c1d28027002a177c2ec85e307920cdc0cc808300f2536200ac0070026009c0438017030a05fc1a48007002200040a6823f002a1f34138831522a6105c7b140178022004c00b80070022004c0138167010e0d0c01b8035223100de00380110686004c0138167010e105c7a980358f9a0ac4195840501bd009e0038011076e0d2467540138022001c009913106920eda009c01f047e177c0b0815f010e004c00a87b30042150c20280d3043603c2010c4f10ff5005601f813b09e20252009c011000e057c0b093c3003e004c11f85df052a1f341388015062a455200ac349000d004e008823f0bbe44848878e0d1c163d5c86c8039083610440ff80970f661edc05488252452005489680a11f72003c890912f0b9a4364009910e802b193c45780150451007e00e80070692013c000401d804e3d5a00ac0070ad6051c0bb82eb1ee9004e392828f220d003e008800f0026059c0a14013802a0044003818f0025005600a801d001e00840a1801f000e1e940c3910f05ca09ac2e981ed047204c432d820f0069008600e87a5052a19542e9916900060afa00fc7a50075007600782a50022001c00787a50536004c18382b70f1a24fc00e801b017100760088157001e15443d2858101d615e47178e3322ce3dbc7188b5b0822174c459814103fd004e105800f800e004400987a504d200540008187001e0074135829b0042174c0f68197052a195c32d81e500e205f412487730ef20cec00f82bd006a05fc0a64035a2da43948ae8f67217a025c01c81cb24c900860088007003a1e940098269002a0004172805f0f9a0a5493f95970bba012200ec011003a004c134801500021e94887833d2222195405f82be803b00443d28269002a00042e9829500e2004c8878017a21a105c7a84013802200740098269002a00043d2801704a6196c0c3800f004202340698019054e0032010c2d90482084c11c401d8022004c134801500021e9400b82530cb6195c14a8187001e03a4120801d00121d643bc801f91920994107943e80270044134801500021e9400b82530cb60a54007801301d603a41208009038600fc00f925f09d60ae42018018803f0044003800f04d2005400087a5002e094c32d82410cae0aec38a829105fa0acc033893f05f62d3c94d8b78802700443d28269002a000400b82950025005e008800f04d2005400087a50ba6177c2cf813b002e134415f80eb00ad005e3d28155001a03a40294015819e001e010801f000e005c20c8015059a20ba00ac02126b206d401a8014802f00440109359053609ec00f80070c5208943ac800d0f1a131434582bb002e051c0908037016a034c0b98fe50d3d00de19d805d05a608043eb4007802200849ac8759003e09ec089805912c223a45a782bb0082001c25281b10242051c048831102e61fe401b80b500bb23ec1694007808200849ac8759026206fc003833b05a6031413a40078022001c13d80590f1a08f4089896111da2fec99488e9169e01740a380910fc60a0c115832103b90176008802126b209ec00380590a020bdc15d8105059a12aa020c1c1006b00843a085a10eb209ec14f81fb0fae0cec13a4007800e008401a859f0b4206f4268403580424d6400ac1b50261001e008805900de09ec3c6823d0e2a09a40109359053601740e080350572131417781b5001a03ac0e7835300f2010c4d982050226001c4b088ef124223b45fd850124be180405b8109023e) (ReplayFast.packedGroup 5 0x1c02482bb03ba008c13d8041007e003c15982ac8017000415f86550cae0904003804905760774011801d11f2002c066824904f60a9c188800e8017002c7bf401d80020afc32a8241000e012415d81dd00460994133820f0622003c13d4007857600040c3866703ba008c003815701d2007412085df004a1804047891d124a2d3c952803d004201dc14b8262804b0004003815701d203ac00e8241057e195400485df004a00b478c8f551cb23d2401f809b06ba00bc02881a102f23c8c435921b101a04343b8402d800e03a4075800102ae007415f8655004a090400485df005a3f0473780cd007e2bd415c80691f5100b6000800702ae03a4075801d057e024c0168829104a207c91481791d5e0144042402d81261dec05480391d85009686d8fbb1eb23b1c0c99134803b196c11f805b03da00c47dd8f59004a4252003c00103ba008c89880cd000e196c02d81ed2251001e3b48e0d030e0a6c120804b0bbe448401f81011fea0a4403a912e8003000414d81dd00460aec008824b019a012c003804904fa0a04020827b009e03a40758089003a01b401682e71f8900767b68f690f9a0a9c7b1804703d1001e3b48247014a092c025801d01d203ac0038dc71eaa00cc3ba85d905e23d7c1a98075024a3c8a019cf551cb200cc7ac82871eba1f341288f531e8209ec02181f6800f01b47618fb700a21dec414881f0109000600081dd00460aec125800700830124026827b036a003a003c00103ba008c8958f5b01d203ac7de8ec9012601443bd8829104a20ac40f88311132138c02081e3000e023405d4023805600dc014401180460042003c045000d003e00780a2812b004400780b08123003c09e408d87ae001a044c3250021021605580068103003c199407d8292004203bd29b000d01d6007869a80e74e74008407184620042037ce61002101b620e801080d70dac008406787ea0042030c54d0021017e2a4801080bb0b44003405985aa001a02bc2c9000d01361a28006809309ac0034047862a001a021c313000d0106007830c8077107c008403782d6004201ac167002100ae08980108053003c6cd4027801e3682010c00f17cd007e0078b7e802f003c5ed4015801e2e72009c011001e001c00a81430576004c00b801f17ce044c12582410262000c06b85d3010644a41358b7e803f001c00b8087002a050c15d80130aca01cc01380d7010601e403f80e5069a05141d4810b0a6e10141b2802901fe040c01b80351b1609ac38a8b79122e2dda00bc087002a005c03980d70aca0054021807901ca06e41d44017801e001c00a82bb0026035c04182d116fd00560088167002a))) (q (ReplayFast.packedGroup 4 0x3e0008057011a4d6411b8b9a801b000415d800d00e22aa4181888500ba0c9a006c2bb00b22f92005c0010f261cd43264003800206ac3c9800309621e44148824a8007000415d827b26b2002c0d58003049608bc34980ed00b2015c1578ce91736023423280350611002e00182408013015c1414001800215640328169000e0a6c006812f06961fc40db81e503da0152000c27b0536002402f8001228623ac30d82bb00ba00d40468057003e005404a880e80130aec00080210102002403b8847169e131430d88e9004e0174048807b00dd0026000800900320aec1308080801309ec0008013001200a41cb806705760204010803500ee211c424884b098a230c99488cd004e01cc030806b00fa0a1c01d40098026017c000914311d2232c15d805d006a09ec0468057002e007c00a806706760c5a003c0870035000e0da82ae8003050c000800700060b72003c0010389000e0008003047e003400880cd054e095c15540038002092c32d81ed001a020c02a400183ba008c00082bb000e002432d823f000607b412985bd0bba002c47c80e50791002e11d80490576018c0758053009a003c10c824d0116461a004c001030e090415f86550012020c072807f00f2029c132400980020afc32a82410096002c1e480e90012099c18880010bbe) (q (ReplayFast.packedGroup 2 0xd406e81570fc2001407c8693026d000e00093590576000c2d6827b0016015c004808d000208dc02c8b9a8017000400185ad0aca01641d1805719d1000e00082bb26b2000c004c465005600dc0098bd700e23662001c0010006002c9ac800d0012021c181400984f60aec442857f0002003c16b82370011) (ReplayFast.packedGroup 0 0x300ca050c00380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38364 : (runProg 6 (evenMask 217) (s38364,get4 s38364 0) p38364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h64 h70 h78 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,(R Z7260 u94 94),(R u1 Z3 1)⟩,⟨(R u28 Z1004 28),(R Z4362 u22 22),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z1925 109),(R Z5324 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,Z6438,Z2628,Z2628⟩⟩,⟨⟨Z183,Z3557,(R Z7399 u88 88),Z183⟩,⟨(R u90 Z1281 90),Z4610,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2079,(R Z5470 u22 22),Z2079,Z2079⟩,⟨Z2769,(R Z6755 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7626 u64 64),(R u65 Z437 65)⟩,⟨(R Z1515 u94 94),(R Z4841 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),Z5715,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2889 u88 88),Z6871,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4019 u8 8),(R (R Z7795 u64 64) u94 94),(R Z773 u111 111)⟩,⟨Z1770,(R Z5210 u22 22),Z1770,Z1770⟩,⟨Z2481,Z5814,Z2481,Z2481⟩,⟨(R Z3102 u92 92),(R Z7028 u70 70),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R (R Z7319 u16 16) u64 64),(R u65 Z28 65)⟩,⟨Z1042,Z4496,Z1042,Z1042⟩,⟨Z1966,Z5371,Z1966,Z1966⟩,⟨Z2661,(R Z6574 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R (R Z7460 u64 64) u94 94),(R u65 Z233 65)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z4684,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2095,(R Z5499 u22 22),Z2095,Z2095⟩,⟨Z2785,Z6790,Z2785,Z2785⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3829,(R Z7667 u88 88),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u127 Z1602 127),(R Z4859 u8 8),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R Z2294 u76 76),Z5744,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2960,(R Z6902 u70 70),Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4040 u8 8),Z7825,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1804 43),Z5259,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2508 113),Z5855,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3150 109),(R Z7070 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7347 u16 16),(R u65 Z63 65)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4534,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2000,Z5395,Z2000,Z2000⟩,⟨Z2678,Z6657,Z2678,Z2678⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3671,(R Z7535 u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨(R Z1410 u92 92),(R Z4776 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2175,Z5665,Z2175,Z2175⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z6821 u88 88),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z618,Z3874,(R (R Z7687 u64 64) u88 88),Z618⟩,⟨Z1625,(R Z4877 u8 8),Z1625,Z1625⟩,⟨(R u109 Z2327 109),Z5765,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2987 90),(R (R Z6947 u70 70) u88 88),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u90 Z927 90),Z4228,(R Z7847 u64 64),(R u90 Z927 90)⟩,⟨Z1853,Z5278,Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3210 u94 94),(R (R Z7117 u64 64) u88 88),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R Z7378 u16 16),(R u65 Z125 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4572,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R Z2047 u111 111),(R Z5448 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2720 113),(R Z6725 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3735,(R Z7587 u64 64),(R u87 Z346 87)⟩,⟨Z1469,(R Z4796 u8 8),Z1469,Z1469⟩,⟨(R u43 Z2222 43),Z5689,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2861 u64 64),(R Z6852 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z3990 u8 8) u22 22),(R Z7778 u94 94),(R u78 Z710 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4896 u8 8),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2363 109),Z5786,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z986,Z4274,Z986,Z986⟩,⟨Z1879,Z5301,Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z6182,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 Z3293 127),(R Z7181 u16 16),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7278,(R u1 Z9 1)⟩,⟨Z1008,Z4472,Z1008,Z1008⟩,⟨Z1943,Z5358,Z1943,Z1943⟩,⟨Z2639,(R Z6466 u88 88),Z2639,Z2639⟩⟩,⟨⟨Z190,Z3582,Z7406,Z190⟩,⟨(R u90 Z1287 90),Z4628,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2083,(R Z5476 u22 22),Z2083,Z2083⟩,⟨Z2773,Z6761,Z2773,Z2773⟩⟩,⟨⟨Z455,Z3800,(R (R Z7642 u64 64) u88 88),Z455⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4845 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2247 43),Z5722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2893,Z6875,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z805 78),(R Z4025 u8 8),Z7803,(R u78 Z805 78)⟩,⟨Z1775,(R Z5217 u22 22),Z1775,Z1775⟩,⟨(R Z2485 u111 111),Z5823,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R u45 Z3111 45),(R (R Z7035 u64 64) u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R Z7326 u16 16),(R u65 Z34 65)⟩,⟨(R Z1068 u23 23),Z4506,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1975,Z5376,Z1975,Z1975⟩,⟨Z2665,(R Z6586 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3632,Z7471,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u28 Z1364 28),Z4698,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2099,(R Z5504 u22 22),Z2099,Z2099⟩,⟨Z2793,Z6800,Z2793,Z2793⟩⟩,⟨⟨(R u43 Z532 43),Z3845,(R Z7673 u88 88),(R u43 Z532 43)⟩,⟨(R u87 Z1606 87),(R Z4863 u8 8),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2310 45),Z5750,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2971 u26 26),(R (R Z6916 u64 64) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4192,(R Z7831 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),Z5264,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z5863,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),(R Z7083 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R (R Z7364 u16 16) u94 94),(R u65 Z70 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4542,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2015,Z5403,Z2015,Z2015⟩,⟨(R u49 Z2682 49),Z6682,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z3677,Z7552,Z331⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z4781 u8 8),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2201,Z5669,Z2201,Z2201⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z6825 u88 88),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u45 Z637 45),Z3878,(R (R Z7704 u64 64) u94 94),(R u45 Z637 45)⟩,⟨(R u28 Z1636 28),(R Z4881 u8 8),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u45 Z2331 45),Z5770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2991 90),(R (R Z6959 u70 70) u88 88),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z958 u23 23),Z4238,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1859,Z5282,Z1859,Z1859⟩,⟨(R u49 Z2528 49),(R (R Z6066 u70 70) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u127 Z3242 127),(R Z7141 u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R Z7383 u16 16),(R u65 Z130 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4576,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2051,(R Z5452 u22 22),Z2051,Z2051⟩,⟨Z2736,Z6733,Z2736,Z2736⟩⟩,⟨⟨Z388,Z3758,(R Z7601 u94 94),Z388⟩,⟨Z1473,(R (R Z4803 u8 8) u22 22),Z1473,Z1473⟩,⟨(R u107 Z2226 107),Z5699,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2867,Z6856,Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R Z4005 u8 8),(R Z7782 u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1731,(R Z5193 u22 22),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5793,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3052,(R (R Z7004 u70 70) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z992,(R Z4322 u22 22),Z992,Z992⟩,⟨Z1885,Z5307,Z1885,Z1885⟩,⟨(R u49 Z2578 49),Z6298,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u127 Z3297 127),(R (R Z7187 u16 16) u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R Z7282 u64 64),(R u65 Z20 65)⟩,⟨Z1025,Z4476,Z1025,Z1025⟩,⟨Z1950,Z5363,Z1950,Z1950⟩,⟨Z2648,(R Z6482 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z194,Z3595,(R Z7427 u88 88),Z194⟩,⟨(R u90 Z1342 90),Z4640,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2087,(R Z5483 u22 22),Z2087,Z2087⟩,⟨Z2777,(R Z6775 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3814,(R (R Z7655 u88 88) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1572,(R Z4850 u8 8),Z1572,Z1572⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5729,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u113 Z2934 113),(R Z6883 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z813,(R Z4030 u8 8),Z7810,Z813⟩,⟨Z1781,Z5248,Z1781,Z1781⟩,⟨(R u49 Z2492 49),Z5830,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3125 45),(R Z7052 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R (R Z7336 u16 16) u88 88),(R u1 Z38 1)⟩,⟨Z1076,Z4515,Z1076,Z1076⟩,⟨Z1986,Z5380,Z1986,Z1986⟩,⟨Z2670,(R (R Z6598 u64 64) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3641,(R Z7500 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨Z1397,Z4712,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5655,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u127 Z2815 127),Z6807,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z557 107),Z3855,(R (R Z7677 u64 64) u88 88),(R u107 Z557 107)⟩,⟨(R u127 Z1611 127),(R Z4868 u8 8),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2315 109),Z5756,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2976 90),(R (R Z6929 u16 16) u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z906 u22 22),Z4208,Z7835,(R Z906 u22 22)⟩,⟨Z1833,Z5269,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R Z5954 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3184 u64 64),Z7102,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z1187 87),Z4556,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,Z5410,Z2021,Z2021⟩,⟨(R u49 Z2699 49),(R Z6713 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z335,Z3708,Z7562,Z335⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z4788 u8 8),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2205,Z5676,Z2205,Z2205⟩,⟨Z2844,(R Z6830 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3934,Z7724,(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z4886 u8 8),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2337 45),Z5775,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3009 43),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u87 Z968 87),Z4248,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1866,Z5288,Z1866,Z1866⟩,⟨(R u49 Z2532 49),(R Z6094 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u127 Z3255 127),Z7155,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3525,(R (R Z7387 u16 16) u64 64),(R u12 Z156 12)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4584,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2057,(R Z5461 u22 22),Z2057,Z2057⟩,⟨Z2748,(R Z6739 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3762,(R Z7611 u64 64),(R (R Z402 u70 70) u88 88)⟩,⟨Z1489,(R (R Z4807 u8 8) u22 22),Z1489,Z1489⟩,⟨(R u107 Z2232 107),Z5705,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2872,Z6861,Z2872,Z2872⟩⟩,⟨⟨Z738,(R Z4009 u8 8),(R (R Z7786 u64 64) u94 94),Z738⟩,⟨Z1746,Z5199,Z1746,Z1746⟩,⟨(R Z2457 u16 16),Z5799,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3073 u64 64),(R Z7010 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z996,(R Z4330 u22 22),Z996,Z996⟩,⟨Z1889,(R Z5316 u22 22),Z1889,Z1889⟩,⟨(R u113 Z2602 113),(R Z6366 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3301,Z7222,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7300 u16 16),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),Z4488,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1959,Z5367,Z1959,Z1959⟩,⟨Z2653,Z6518,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z201 1),Z3602,(R (R Z7433 u64 64) u88 88),(R u1 Z201 1)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z4664,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2091,(R Z5492 u22 22),Z2091,Z2091⟩,⟨Z2781,(R Z6784 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z503 78),Z3823,(R Z7660 u88 88),(R u78 Z503 78)⟩,⟨Z1584,(R Z4854 u8 8),Z1584,Z1584⟩,⟨(R u107 Z2271 107),Z5738,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2949,(R (R Z6889 u70 70) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z823,(R Z4035 u8 8),Z7818,Z823⟩,⟨(R u43 Z1792 43),Z5254,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2499 49),Z5844,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3141 109),(R Z7065 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z7340 u16 16) u88 88),(R u1 Z42 1)⟩,⟨(R u87 Z1083 87),Z4522,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1993 u70 70),Z5387,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2674,Z6637,Z2674,Z2674⟩⟩,⟨⟨Z318,Z3654,(R Z7507 u88 88),Z318⟩,⟨Z1404,(R (R Z4769 u8 8) u22 22),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5660,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 Z2821 127),Z6813,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3863,(R (R Z7681 u64 64) u88 88),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u87 Z1615 87),(R Z4872 u8 8),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2323 109),Z5761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2983,(R Z6939 u70 70),Z2983,Z2983⟩⟩,⟨⟨Z922,Z4218,(R Z7841 u64 64),Z922⟩,⟨Z1847,Z5273,Z1847,Z1847⟩,⟨(R u113 Z2520 113),Z5986,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3206 u94 94),(R Z7112 u88 88),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R Z7374 u16 16),(R u65 Z115 65)⟩,⟨(R u87 Z1191 87),Z4564,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2041,(R Z5444 u22 22),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R (R Z6719 u70 70) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3716,(R Z7572 u88 88),(R u87 Z342 87)⟩,⟨(R u28 (R Z1435 u26 26) 28),(R Z4792 u8 8),(R u28 (R Z1435 u26 26) 28),(R u28 (R Z1435 u26 26) 28)⟩,⟨(R u43 Z2216 43),Z5682,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2852,(R Z6848 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z660 109),(R Z3983 u8 8),(R Z7772 u94 94),(R u109 Z660 109)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R Z4891 u8 8),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5780,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z6977 u70 70) u88 88),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u87 Z979 87),Z4269,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1875,Z5294,Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R Z6134 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7162 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z174,Z3550,(R Z7392 u16 16),Z174⟩,⟨Z1266,Z4602,Z1266,Z1266⟩,⟨Z2066,(R Z5466 u22 22),Z2066,Z2066⟩,⟨(R Z2760 u22 22),(R Z6747 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z406,Z3769,Z7618,Z406⟩,⟨Z1507,(R (R Z4811 u8 8) u22 22),Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z5711,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2880,Z6866,Z2880,Z2880⟩⟩,⟨⟨(R Z749 u16 16),(R Z4014 u8 8),(R (R Z7790 u64 64) u94 94),(R Z749 u16 16)⟩,⟨Z1755,Z5203,Z1755,Z1755⟩,⟨Z2476,Z5808,Z2476,Z2476⟩,⟨Z3095,(R (R Z7021 u64 64) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4348 u22 22),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u45 Z1899 45),(R Z5320 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3305,(R (R Z7237 u64 64) u88 88),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,(R Z7261 u94 94),(R u1 Z4 1)⟩,⟨Z1005,(R Z4364 u22 22),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R Z5325 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2633,Z6442,Z2633,Z2633⟩⟩,⟨⟨Z186,Z3559,Z7403,Z186⟩,⟨(R u90 Z1283 90),Z4612,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2080,(R Z5471 u22 22),Z2080,Z2080⟩,⟨Z2770,Z6756,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R (R Z7634 u88 88) u94 94),(R u65 Z440 65)⟩,⟨(R Z1516 u94 94),(R Z4842 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),Z5718,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2890 u88 88),Z6872,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4020 u8 8),(R (R Z7796 u64 64) u94 94),(R Z774 u111 111)⟩,⟨Z1771,(R Z5211 u22 22),Z1771,Z1771⟩,⟨(R Z2482 u111 111),Z5819,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3103 u92 92),(R (R Z7030 u64 64) u70 70),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7321 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4498,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1967,Z5373,Z1967,Z1967⟩,⟨Z2662,(R Z6578 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),Z3618,Z7462,(R u65 Z237 65)⟩,⟨Z1360,Z4688,Z1360,Z1360⟩,⟨Z2096,(R Z5500 u22 22),Z2096,Z2096⟩,⟨Z2786,(R Z6792 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3830,(R Z7668 u88 88),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u87 Z1603 87),(R Z4860 u8 8),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2299 45),Z5745,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2963,(R (R Z6905 u70 70) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4042 u8 8),(R Z7826 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1807,Z5260,Z1807,Z1807⟩,⟨(R u113 Z2509 113),Z5857,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3151 109),Z7075,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R (R Z7352 u16 16) u64 64),(R u65 Z64 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4536,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2006,Z5398,Z2006,Z2006⟩,⟨Z2679,Z6658,Z2679,Z2679⟩⟩,⟨⟨Z328,Z3672,(R Z7536 u94 94),Z328⟩,⟨(R Z1411 u92 92),(R Z4778 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2176,Z5666,Z2176,Z2176⟩,⟨(R u127 Z2830 127),(R Z6822 u88 88),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u45 Z631 45),Z3875,(R Z7700 u94 94),(R u45 Z631 45)⟩,⟨(R u28 Z1626 28),(R Z4878 u8 8),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5766,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u90 Z2988 90),(R (R Z6950 u70 70) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z932,Z4232,(R Z7848 u64 64),Z932⟩,⟨Z1856,Z5279,Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z6022,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u127 Z3238 127),Z7122,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R Z7379 u16 16),(R u65 Z126 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4573,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2048 u111 111),(R Z5449 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2726 113),(R Z6726 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,Z3737,(R Z7598 u94 94),Z348⟩,⟨Z1470,(R Z4797 u8 8),Z1470,Z1470⟩,⟨(R u43 Z2223 43),Z5693,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2864 u64 64),(R Z6853 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R Z3992 u8 8) u22 22),(R Z7779 u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4898 u8 8),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5789,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7001 u70 70) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z989,Z4276,Z989,Z989⟩,⟨Z1882,Z5303,Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z6209,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 Z3294 127),(R Z7182 u16 16),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7279,(R u1 Z12 1)⟩,⟨(R u28 Z1009 28),Z4473,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1944,Z5359,Z1944,Z1944⟩,⟨Z2645,(R Z6469 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z191 u76 76),Z3585,(R Z7410 u64 64),(R Z191 u76 76)⟩,⟨(R u90 Z1290 90),Z4630,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2084,(R Z5479 u22 22),Z2084,Z2084⟩,⟨Z2774,(R (R Z6767 u16 16) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3810,(R (R Z7652 u88 88) u94 94),Z459⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4846 u8 8),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2248 43),Z5723,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u49 Z2895 49),(R Z6880 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4026 u8 8),(R Z7807 u64 64),(R u78 Z806 78)⟩,⟨Z1778,(R Z5219 u22 22),Z1778,Z1778⟩,⟨(R Z2486 u111 111),Z5825,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨(R u45 Z3113 45),Z7040,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z35,Z3376,(R Z7330 u16 16),Z35⟩,⟨(R u87 Z1070 87),Z4508,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1980,Z5377,Z1980,Z1980⟩,⟨Z2667,(R Z6587 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3633,Z7474,(R (R Z269 u8 8) u14 14)⟩,⟨(R u28 Z1365 28),Z4700,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2100,(R Z5506 u22 22),Z2100,Z2100⟩,⟨(R (R Z2809 u23 23) u63 63),Z6801,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z551 107),Z3847,(R Z7674 u88 88),(R u107 Z551 107)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z4864 u8 8),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 Z2311 45),Z5753,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2972 u26 26),(R (R Z6917 u16 16) u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4194 u22 22),(R Z7832 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),Z5265,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z5864,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),(R Z7086 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R (R Z7365 u16 16) u94 94),(R u65 Z71 65)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z4544,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2017,Z5404,Z2017,Z2017⟩,⟨(R u49 Z2687 49),Z6693,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3680,(R Z7556 u64 64),(R u87 Z332 87)⟩,⟨(R u28 Z1420 28),(R Z4782 u8 8),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2202,Z5670,Z2202,Z2202⟩,⟨Z2840,(R Z6826 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z638 45),Z3881,Z7708,(R u45 Z638 45)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4883 u8 8),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z5771,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u90 Z2992 90),(R (R Z6962 u70 70) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z959 u23 23),Z4240,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1860,Z5283,Z1860,Z1860⟩,⟨(R u49 Z2529 49),(R Z6074 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u127 Z3244 127),(R (R Z7144 u64 64) u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R Z7384 u16 16),Z139⟩,⟨Z1219,Z4578,Z1219,Z1219⟩,⟨Z2052,(R Z5454 u22 22),Z2052,Z2052⟩,⟨Z2737,Z6734,Z2737,Z2737⟩⟩,⟨⟨Z397,Z3759,(R (R Z7604 u64 64) u94 94),Z397⟩,⟨Z1475,(R (R Z4804 u8 8) u22 22),Z1475,Z1475⟩,⟨(R u107 Z2228 107),Z5700,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2868,Z6857,Z2868,Z2868⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4006 u8 8),(R Z7783 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1742,Z5196,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5796,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u28 Z3056 28),(R (R Z7005 u70 70) u94 94),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z993,(R Z4324 u22 22),Z993,Z993⟩,⟨Z1886,Z5308,Z1886,Z1886⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u127 Z3298 127),Z7195,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7284,(R u65 Z21 65)⟩,⟨Z1031,Z4478,Z1031,Z1031⟩,⟨Z1953,Z5364,Z1953,Z1953⟩,⟨Z2650,(R Z6486 u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z195 1),Z3598,(R Z7428 u88 88),(R u1 Z195 1)⟩,⟨(R u90 Z1343 90),Z4644,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2088,(R Z5484 u22 22),Z2088,Z2088⟩,⟨Z2778,(R (R Z6778 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3816,(R (R Z7656 u88 88) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1573,(R Z4851 u8 8),Z1573,Z1573⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5733,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2942,(R (R Z6885 u16 16) u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z817 78),(R Z4031 u8 8),(R Z7811 u64 64),(R u78 Z817 78)⟩,⟨Z1782,Z5249,Z1782,Z1782⟩,⟨(R u49 Z2494 49),Z5832,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7053 u16 16),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R (R Z7337 u16 16) u88 88),(R u1 Z39 1)⟩,⟨Z1077,Z4516,Z1077,Z1077⟩,⟨Z1990,Z5382,Z1990,Z1990⟩,⟨Z2671,(R (R Z6599 u64 64) u94 94),Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3642,(R (R Z7503 u88 88) u94 94),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1400,Z4716,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5657,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u127 Z2818 127),(R Z6809 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z558 107),Z3859,(R Z7678 u88 88),(R u107 Z558 107)⟩,⟨(R u87 Z1612 87),(R Z4869 u8 8),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2316 109),Z5757,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2978,Z2978⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4212,(R Z7836 u64 64),(R (R Z908 u22 22) u26 26)⟩,⟨Z1837,Z5270,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z5974,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3186,Z7105,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7371 u16 16),(R u1 Z91 1)⟩,⟨(R u87 Z1188 87),Z4558,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2029,Z5413,Z2029,Z2029⟩,⟨(R u49 Z2700 49),(R (R Z6715 u16 16) u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3710,(R Z7563 u64 64),(R u87 Z336 87)⟩,⟨(R u28 Z1431 28),(R Z4789 u8 8),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨Z2206,Z5677,Z2206,Z2206⟩,⟨Z2846,Z6831,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3962,(R Z7769 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z4887 u8 8),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u109 Z2356 109),Z5776,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u43 Z3019 43),(R (R Z6974 u70 70) u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4254 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1869,Z5289,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7157 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3545,(R Z7388 u16 16),(R u12 Z161 12)⟩,⟨(R (R Z1226 u8 8) u23 23),Z4592,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2060,(R Z5462 u22 22),Z2060,Z2060⟩,⟨(R Z2756 u22 22),Z6741,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3763,Z7612,(R (R Z403 u70 70) u88 88)⟩,⟨Z1490,(R (R Z4808 u8 8) u22 22),Z1490,Z1490⟩,⟨(R u107 Z2233 107),Z5708,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2874,(R Z6862 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z746 u16 16),(R Z4010 u8 8),(R Z7787 u94 94),(R Z746 u16 16)⟩,⟨Z1748,Z5200,Z1748,Z1748⟩,⟨(R (R Z2458 u16 16) u64 64),Z5800,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3083,(R Z7011 u70 70),Z3083,Z3083⟩⟩,⟨⟨(R u28 Z997 28),(R Z4331 u22 22),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1890,(R Z5317 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z6386,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3302,(R Z7231 u88 88),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7301 u16 16),(R u65 Z25 65)⟩,⟨(R Z1039 u92 92),Z4490,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1961,Z5368,Z1961,Z1961⟩,⟨Z2654,Z6522,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z206 1),Z3604,(R Z7455 u94 94),(R u1 Z206 1)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z4668,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2092,(R Z5494 u22 22),Z2092,Z2092⟩,⟨Z2782,Z6786,Z2782,Z2782⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3825,(R Z7662 u88 88),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1599,(R Z4855 u8 8),Z1599,Z1599⟩,⟨(R u107 Z2273 107),Z5740,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2952,(R (R Z6892 u70 70) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z828 u76 76),(R Z4036 u8 8),Z7820,(R Z828 u76 76)⟩,⟨(R u43 Z1793 43),Z5255,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2505 49),Z5845,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7066 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R (R (R Z7342 u16 16) u64 64) u88 88),(R u1 Z43 1)⟩,⟨(R u87 Z1084 87),Z4524,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z1994 u70 70),Z5388,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2675,Z6638,Z2675,Z2675⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3656,(R (R Z7511 u64 64) u88 88),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1407 u92 92),(R Z4772 u8 8),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5661,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 (R u87 Z2822 87) 127),Z6816,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3866,(R Z7682 u88 88),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z4873 u8 8),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u109 Z2324 109),Z5762,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2984,(R Z6940 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u90 Z923 90),Z4220,Z7843,(R u90 Z923 90)⟩,⟨Z1849,Z5274,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z5994 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3207 u94 94),(R Z7113 u88 88),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7375 u16 16),(R u65 Z116 65)⟩,⟨(R u87 Z1192 87),Z4566,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2043 u111 111),(R Z5445 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2714 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3719,(R Z7573 u88 88),(R u87 Z343 87)⟩,⟨Z1466,(R Z4793 u8 8),Z1466,Z1466⟩,⟨(R u43 Z2217 43),Z5683,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2853,(R Z6849 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z663 109),(R Z3984 u8 8),(R (R Z7775 u64 64) u94 94),(R u109 Z663 109)⟩,⟨Z1678,(R Z4892 u8 8),Z1678,Z1678⟩,⟨(R u109 Z2360 109),Z5781,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3033 107),(R (R Z6978 u70 70) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4270,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1876,Z5296,Z1876,Z1876⟩,⟨(R u113 Z2553 113),Z6145,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7164,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z177,Z3551,(R Z7393 u16 16),Z177⟩,⟨(R Z1275 u26 26),Z4604,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2076,(R Z5467 u22 22),Z2076,Z2076⟩,⟨Z2762,(R Z6748 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z414 1),Z3771,(R Z7622 u64 64),(R u1 Z414 1)⟩,⟨Z1510,(R Z4838 u8 8),Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z5712,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2883,(R Z6868 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z750,(R Z4015 u8 8),(R Z7791 u94 94),Z750⟩,⟨Z1756,Z5204,Z1756,Z1756⟩,⟨Z2478,Z5809,Z2478,Z2478⟩,⟨Z3099,(R Z7022 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z1001,(R Z4350 u22 22),Z1001,Z1001⟩,⟨(R u45 Z1904 45),(R Z5321 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2616 113),(R Z6414 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3306,Z7242,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R (R Z7264 u64 64) u94 94),(R u1 Z5 1)⟩,⟨(R u28 Z1006 28),Z4469,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1931 109),Z5352,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2634,(R Z6450 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R Z188 u76 76),Z3560,Z7404,(R Z188 u76 76)⟩,⟨(R u90 Z1284 90),Z4616,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2081,(R Z5473 u22 22),Z2081,Z2081⟩,⟨Z2771,Z6757,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R Z7635 u88 88),(R u65 Z446 65)⟩,⟨(R Z1517 u94 94),(R Z4843 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2245 43),Z5720,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2891 u88 88),(R Z6873 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4023 u8 8),Z7797,(R Z775 u111 111)⟩,⟨Z1772,(R Z5212 u22 22),Z1772,Z1772⟩,⟨(R Z2483 u111 111),Z5820,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R Z3104 u92 92),(R Z7032 u70 70),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R (R Z7323 u16 16) u94 94),(R u65 Z30 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4500,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1969,Z5374,Z1969,Z1969⟩,⟨Z2663,(R Z6582 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7463,(R u65 Z239 65)⟩,⟨(R u28 Z1361 28),Z4694,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2097,(R Z5501 u22 22),Z2097,Z2097⟩,⟨Z2787,(R Z6794 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z528 43),Z3831,(R Z7669 u88 88),(R u43 Z528 43)⟩,⟨Z1604,(R Z4861 u8 8),Z1604,Z1604⟩,⟨(R u45 Z2300 45),Z5747,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2968 u26 26),(R Z6910 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4043 u8 8),Z7828,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),Z5262,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),Z5858,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,Z7076,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7362 u16 16) u94 94),(R u65 Z65 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4538,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2009,Z5399,Z2009,Z2009⟩,⟨Z2680,Z6674,Z2680,Z2680⟩⟩,⟨⟨(R u87 Z329 87),Z3674,(R (R Z7538 u64 64) u94 94),(R u87 Z329 87)⟩,⟨Z1412,(R Z4779 u8 8),Z1412,Z1412⟩,⟨Z2177,Z5667,Z2177,Z2177⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z6823 u88 88),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u45 Z633 45),Z3876,(R Z7701 u94 94),(R u45 Z633 45)⟩,⟨Z1627,(R Z4879 u8 8),Z1627,Z1627⟩,⟨Z2329,Z5768,Z2329,Z2329⟩,⟨Z2989,(R Z6951 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z936,Z4234,(R Z7850 u64 64),Z936⟩,⟨Z1857,Z5280,Z1857,Z1857⟩,⟨(R u49 Z2526 49),(R Z6050 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u127 Z3239 127),(R Z7138 u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R Z7380 u16 16),(R u65 Z127 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4574,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2049,(R Z5450 u22 22),Z2049,Z2049⟩,⟨Z2731,(R Z6728 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z384,Z3739,(R Z7599 u94 94),Z384⟩,⟨Z1471,(R (R Z4801 u8 8) u22 22),Z1471,Z1471⟩,⟨(R u43 Z2224 43),Z5694,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2865 u64 64),(R Z6854 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4003 u8 8),(R Z7780 u94 94),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4899 u8 8),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5791,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7002 u70 70) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z990,Z4304,Z990,Z990⟩,⟨Z1883,Z5304,Z1883,Z1883⟩,⟨(R u113 Z2558 113),(R Z6242 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 Z3295 127),(R Z7183 u16 16),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z7280,(R u1 Z18 1)⟩,⟨Z1018,Z4474,Z1018,Z1018⟩,⟨Z1946,Z5360,Z1946,Z1946⟩,⟨Z2646,(R Z6470 u88 88),Z2646,Z2646⟩⟩,⟨⟨(R Z192 u76 76),Z3589,(R (R Z7425 u88 88) u94 94),(R Z192 u76 76)⟩,⟨Z1306,Z4632,Z1306,Z1306⟩,⟨Z2085,(R Z5481 u22 22),Z2085,Z2085⟩,⟨Z2775,(R (R Z6770 u16 16) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z463 12),Z3811,(R (R Z7653 u88 88) u94 94),(R u12 Z463 12)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4847 u8 8),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5726,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u49 Z2902 49),Z6881,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4027 u8 8),Z7808,(R u78 Z807 78)⟩,⟨Z1779,(R Z5220 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2490 49),Z5826,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3115 45),(R Z7041 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R (R Z7334 u16 16) u88 88) u94 94),(R u1 Z36 1)⟩,⟨(R u87 Z1071 87),Z4513,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1981,Z5378,Z1981,Z1981⟩,⟨Z2668,(R Z6590 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3635,Z7476,(R (R Z270 u8 8) u22 22)⟩,⟨(R u28 Z1366 28),Z4704,(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨Z2101,Z5653,Z2101,Z2101⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6805 u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z554 107),Z3849,(R Z7675 u88 88),(R u107 Z554 107)⟩,⟨(R u127 Z1608 127),(R Z4865 u8 8),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 Z2312 45),Z5754,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2973,(R (R (R Z6920 u16 16) u70 70) u88 88),Z2973,Z2973⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4196 u22 22),Z7833,(R (R Z904 u22 22) u26 26)⟩,⟨(R u107 Z1828 107),Z5266,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),Z5866,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3181 u64 64),Z7089,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3465,(R (R Z7366 u16 16) u94 94),(R Z87 u70 70)⟩,⟨(R u87 Z1185 87),Z4548,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,Z5408,Z2018,Z2018⟩,⟨(R u49 Z2688 49),(R Z6698 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z333,Z3684,Z7558,Z333⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z4784 u8 8) u22 22),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2203,Z5672,Z2203,Z2203⟩,⟨Z2841,(R Z6827 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z3895 u8 8),(R Z7711 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1661,(R Z4884 u8 8),Z1661,Z1661⟩,⟨(R u45 Z2334 45),Z5772,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2993,(R Z6966 u70 70),Z2993,Z2993⟩⟩,⟨⟨Z960,Z4244,Z960,Z960⟩,⟨Z1862,Z5286,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6078 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 Z3246 127),Z7147,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z141,Z3522,(R Z7385 u16 16),Z141⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4580,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2054,(R Z5458 u22 22),Z2054,Z2054⟩,⟨Z2742,Z6735,Z2742,Z2742⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3760,Z7607,(R (R Z400 u70 70) u88 88)⟩,⟨Z1477,(R (R Z4805 u8 8) u22 22),Z1477,Z1477⟩,⟨(R u107 Z2229 107),Z5702,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2869,Z6858,Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4007 u8 8),(R Z7784 u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1744,Z5197,Z1744,Z1744⟩,⟨Z2435,Z5797,Z2435,Z2435⟩,⟨(R u28 Z3061 28),(R (R Z7006 u70 70) u94 94),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u28 Z994 28),(R Z4326 u22 22),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1887,Z5310,Z1887,Z1887⟩,⟨(R u49 Z2587 49),(R Z6354 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u127 Z3299 127),Z7196,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R Z7293 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4480,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1955,Z5365,Z1955,Z1955⟩,⟨Z2651,(R (R Z6490 u64 64) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z199 1),Z3599,(R Z7429 u88 88),(R u1 Z199 1)⟩,⟨(R u90 Z1353 90),Z4652,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2089,(R Z5486 u22 22),Z2089,Z2089⟩,⟨Z2779,Z6779,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z492 78),Z3817,(R (R Z7657 u88 88) u94 94),(R u78 Z492 78)⟩,⟨Z1575,(R Z4852 u8 8),Z1575,Z1575⟩,⟨(R u107 Z2269 107),Z5734,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,(R Z6886 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z818 78),(R Z4032 u8 8),Z7812,(R u78 Z818 78)⟩,⟨Z1784,Z5250,Z1784,Z1784⟩,⟨(R u49 Z2495 49),Z5833,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3137 109),(R (R Z7056 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3401,(R (R Z7338 u16 16) u88 88),(R u1 Z40 1)⟩,⟨Z1078,Z4518,Z1078,Z1078⟩,⟨(R Z1991 u70 70),Z5385,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2672,Z6630,Z2672,Z2672⟩⟩,⟨⟨Z300,Z3652,(R Z7504 u88 88),Z300⟩,⟨Z1401,Z4724,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5658,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2819,Z6811,Z2819,Z2819⟩⟩,⟨⟨(R Z559 u76 76),Z3860,(R Z7679 u88 88),(R Z559 u76 76)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z4870 u8 8),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u109 Z2317 109),Z5758,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2979 90),(R Z6932 u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4214,Z7837,(R u90 Z920 90)⟩,⟨Z1840,Z5271,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z5978,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3189,(R (R Z7109 u88 88) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,(R Z7372 u16 16),(R u1 Z92 1)⟩,⟨(R u87 Z1189 87),Z4560,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,Z5415,Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R Z6716 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3712,(R Z7565 u64 64),(R u87 Z340 87)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z4790 u8 8),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u43 Z2212 43),Z5678,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2847,Z6833,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z657 109),Z3966,(R Z7770 u94 94),(R u109 Z657 109)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z4889 u8 8),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 Z2357 109),Z5777,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3021 u63 63),(R (R Z6975 u70 70) u88 88),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z970,(R Z4256 u22 22),Z970,Z970⟩,⟨Z1870,Z5290,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R Z6122 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7158,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3546,(R Z7389 u16 16),(R Z164 u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4594,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2061,(R Z5464 u22 22),Z2061,Z2061⟩,⟨(R Z2757 u22 22),Z6742,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z404 u88 88),Z3764,Z7613,(R Z404 u88 88)⟩,⟨Z1503,(R (R Z4809 u8 8) u22 22),Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z5709,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2877,Z6863,Z2877,Z2877⟩⟩,⟨⟨(R Z747 u16 16),(R Z4011 u8 8),(R Z7788 u94 94),(R Z747 u16 16)⟩,⟨Z1749,Z5201,Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),Z5802,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3089,(R Z7016 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R u28 Z998 28),(R Z4332 u22 22),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u45 Z1892 45),(R Z5318 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6394,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3303,(R Z7232 u88 88),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R Z7304 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4492,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1962,Z5369,Z1962,Z1962⟩,⟨Z2659,Z6526,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z231 65),Z3613,(R Z7456 u94 94),(R u65 Z231 65)⟩,⟨(R (R u90 Z1357 90) u92 92),Z4676,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2093,(R Z5496 u22 22),Z2093,Z2093⟩,⟨Z2783,Z6787,Z2783,Z2783⟩⟩,⟨⟨(R u90 Z505 90),Z3826,(R Z7663 u88 88),(R u90 Z505 90)⟩,⟨(R u87 Z1600 87),(R Z4856 u8 8),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2274 107),Z5741,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2957,(R Z6895 u70 70),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4038 u8 8),(R Z7822 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1801 43),Z5256,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2506 113),Z5853,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7067 u16 16) u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R (R Z7344 u16 16) u94 94),(R u1 Z44 1)⟩,⟨Z1093,Z4528,Z1093,Z1093⟩,⟨(R Z1995 u70 70),Z5392,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2676,Z6646,Z2676,Z2676⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3658,(R Z7533 u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1408 u92 92),(R Z4773 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5663,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2823 87),(R Z6817 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z3868,(R (R Z7684 u64 64) u88 88),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u127 Z1617 127),(R Z4874 u8 8),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2325 109),Z5763,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2985 90),(R Z6941 u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z924 90),Z4222,(R Z7845 u64 64),(R u90 Z924 90)⟩,⟨Z1850,Z5275,Z1850,Z1850⟩,⟨Z2522,Z6002,Z2522,Z2522⟩,⟨(R Z3208 u94 94),(R Z7114 u88 88),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R (R Z7376 u16 16) u64 64),(R u65 Z117 65)⟩,⟨(R u87 Z1193 87),Z4568,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2044 u111 111),(R Z5446 u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2718 113),(R Z6723 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z3721,(R (R Z7577 u64 64) u88 88),Z344⟩,⟨Z1467,(R Z4794 u8 8),Z1467,Z1467⟩,⟨(R u43 Z2218 43),Z5684,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2856,(R Z6850 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z664 109),(R Z3986 u8 8),(R Z7776 u94 94),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4894 u8 8),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2361 109),Z5783,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3035 107),(R (R Z6979 u70 70) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u87 Z981 87),Z4271,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1877,Z5298,Z1877,Z1877⟩,⟨(R u113 Z2554 113),Z6147,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 Z3291 127),(R Z7166 u64 64),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z179,Z3553,(R (R Z7394 u16 16) u64 64),Z179⟩,⟨(R Z1276 u26 26),Z4606,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2077,(R Z5468 u22 22),Z2077,Z2077⟩,⟨Z2764,Z6751,Z2764,Z2764⟩⟩,⟨⟨Z429,Z3773,Z7624,Z429⟩,⟨(R Z1513 u94 94),(R Z4839 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5713,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2887,Z6869,Z2887,Z2887⟩⟩,⟨⟨Z758,(R Z4016 u8 8),(R Z7792 u94 94),Z758⟩,⟨Z1768,Z5205,Z1768,Z1768⟩,⟨Z2479,Z5811,Z2479,Z2479⟩,⟨(R Z3100 u92 92),(R Z7024 u70 70),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1002,(R Z4352 u22 22),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R Z5322 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),Z6418,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3307,(R Z7258 u94 94),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7267,(R u1 Z8 1)⟩,⟨(R u28 Z1007 28),Z4471,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1939,Z5353,Z1939,Z1939⟩,⟨Z2638,(R (R Z6458 u88 88) u94 94),Z2638,Z2638⟩⟩,⟨⟨(R Z189 u76 76),Z3581,Z7405,(R Z189 u76 76)⟩,⟨(R u90 Z1286 90),Z4626,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2082,(R Z5474 u22 22),Z2082,Z2082⟩,⟨Z2772,Z6758,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),Z3799,(R Z7637 u88 88),(R u65 Z449 65)⟩,⟨Z1523,(R Z4844 u8 8),Z1523,Z1523⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5721,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R Z2892 u88 88),Z6874,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4024 u8 8),Z7798,(R Z776 u111 111)⟩,⟨Z1774,(R Z5216 u22 22),Z1774,Z1774⟩,⟨(R Z2484 u111 111),Z5821,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3105,(R (R Z7033 u64 64) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7324 u16 16),(R u65 Z32 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4504,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1972,Z5375,Z1972,Z1972⟩,⟨Z2664,(R Z6585 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R Z244 u70 70),Z3620,Z7468,(R Z244 u70 70)⟩,⟨(R u28 Z1362 28),Z4696,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2098,(R Z5503 u22 22),Z2098,Z2098⟩,⟨Z2790,(R Z6797 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u43 Z531 43),Z3842,(R (R Z7672 u64 64) u88 88),(R u43 Z531 43)⟩,⟨(R u127 Z1605 127),(R Z4862 u8 8),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2309 45),Z5748,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2970 u26 26),(R Z6912 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4044 u8 8),(R Z7829 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z5263,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z5860,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3176,Z7079,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R (R Z7363 u16 16) u94 94),(R u65 Z69 65)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4540,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2012,Z5400,Z2012,Z2012⟩,⟨Z2681,Z6678,Z2681,Z2681⟩⟩,⟨⟨Z330,Z3675,Z7541,Z330⟩,⟨(R u28 Z1418 28),(R Z4780 u8 8),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2178,Z5668,Z2178,Z2178⟩,⟨(R u87 Z2832 87),(R Z6824 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3877,(R Z7702 u94 94),(R u45 Z634 45)⟩,⟨(R u28 Z1630 28),(R Z4880 u8 8),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 Z2330 45),Z5769,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2990 90),(R (R Z6958 u64 64) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z957 u23 23),Z4236,(R Z7851 u64 64),(R Z957 u23 23)⟩,⟨Z1858,Z5281,Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R (R Z6054 u70 70) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u127 Z3241 127),(R Z7140 u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R (R Z7382 u16 16) u64 64),(R u65 Z128 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4575,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2050,(R Z5451 u22 22),Z2050,Z2050⟩,⟨Z2734,(R (R Z6730 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z386,Z3756,(R Z7600 u94 94),Z386⟩,⟨Z1472,(R (R Z4802 u8 8) u22 22),Z1472,Z1472⟩,⟨(R u43 Z2225 43),Z5698,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2866 u64 64),(R (R Z6855 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4004 u8 8),(R (R Z7781 u64 64) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4901 u8 8),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5792,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3045 107),(R (R Z7003 u70 70) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u28 Z991 28),Z4308,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1884,Z5305,Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u127 Z3296 127),(R Z7184 u16 16),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z7281,(R u65 Z19 65)⟩,⟨Z1019,Z4475,Z1019,Z1019⟩,⟨Z1949,Z5361,Z1949,Z1949⟩,⟨Z2647,(R Z6478 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z193 u76 76),Z3591,(R Z7426 u88 88),(R Z193 u76 76)⟩,⟨(R u90 Z1341 90),Z4636,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2086,(R Z5482 u22 22),Z2086,Z2086⟩,⟨Z2776,(R Z6773 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z474 12),Z3813,(R (R Z7654 u88 88) u94 94),(R u12 Z474 12)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4849 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2250 43),Z5727,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2928 113),(R Z6882 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z811,(R Z4028 u8 8),Z7809,Z811⟩,⟨Z1780,Z5247,Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z5829,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3124 45),Z7047,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R Z7335 u16 16) u88 88),(R u1 Z37 1)⟩,⟨(R u87 Z1072 87),Z4514,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1983,Z5379,Z1983,Z1983⟩,⟨Z2669,(R (R Z6597 u64 64) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3637,(R Z7478 u64 64),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u28 Z1367 28),Z4710,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5654,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z6806 u88 88),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z556 107),Z3854,(R Z7676 u88 88),(R u107 Z556 107)⟩,⟨(R u87 Z1609 87),(R Z4866 u8 8),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2314 109),Z5755,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2975,(R (R Z6926 u16 16) u70 70),Z2975,Z2975⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4206,Z7834,(R (R Z905 u22 22) u26 26)⟩,⟨(R u107 Z1830 107),Z5268,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),Z5869,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),Z7100,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R (R Z7367 u16 16) u94 94),Z88⟩,⟨(R u87 Z1186 87),Z4554,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,Z5409,Z2020,Z2020⟩,⟨(R u49 Z2694 49),(R Z6710 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3707,(R Z7560 u64 64),(R u87 Z334 87)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R Z4787 u8 8),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨Z2843,(R (R Z6828 u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3930,(R Z7722 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z4885 u8 8),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2335 45),Z5774,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2999,(R (R Z6970 u64 64) u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z967 87),Z4246,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1863,Z5287,Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z6082 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3252 127),Z7152,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3524,(R Z7386 u16 16),(R u12 Z150 12)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4582,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2055,(R Z5459 u22 22),Z2055,Z2055⟩,⟨Z2745,(R Z6736 u88 88),Z2745,Z2745⟩⟩,⟨⟨(R Z401 u70 70),Z3761,Z7608,(R Z401 u70 70)⟩,⟨Z1480,(R (R Z4806 u8 8) u22 22),Z1480,Z1480⟩,⟨(R u107 Z2230 107),Z5703,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2871,Z6860,Z2871,Z2871⟩⟩,⟨⟨Z724,(R Z4008 u8 8),(R Z7785 u94 94),Z724⟩,⟨Z1745,Z5198,Z1745,Z1745⟩,⟨(R Z2456 u64 64),Z5798,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u28 Z3067 28),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z995,(R Z4329 u22 22),Z995,Z995⟩,⟨Z1888,(R Z5315 u22 22),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6358,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u127 Z3300 127),Z7209,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R (R Z7295 u16 16) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4484,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1956,Z5366,Z1956,Z1956⟩,⟨Z2652,Z6514,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3601,(R Z7431 u88 88),(R u1 Z200 1)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z4656,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2090,(R Z5489 u22 22),Z2090,Z2090⟩,⟨Z2780,(R Z6781 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3818,(R (R (R Z7659 u64 64) u88 88) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1578,(R Z4853 u8 8),Z1578,Z1578⟩,⟨(R u107 Z2270 107),Z5735,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2947,(R Z6887 u70 70),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z819 78),(R Z4034 u8 8),(R Z7814 u64 64),(R u78 Z819 78)⟩,⟨(R u43 Z1789 43),Z5253,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),Z5835,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3139 109),(R Z7061 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3405,(R (R Z7339 u16 16) u88 88),(R u1 Z41 1)⟩,⟨(R u87 Z1082 87),Z4520,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1992 u70 70),Z5386,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2673,Z6634,Z2673,Z2673⟩⟩,⟨⟨Z315,Z3653,(R Z7506 u88 88),Z315⟩,⟨Z1403,(R Z4768 u8 8),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5659,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2820 87),Z6812,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3861,(R Z7680 u88 88),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u127 Z1614 127),(R Z4871 u8 8),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2982 90),(R (R Z6934 u70 70) u88 88),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z921,Z4216,(R Z7839 u64 64),Z921⟩,⟨Z1841,Z5272,Z1841,Z1841⟩,⟨(R u113 Z2519 113),(R Z5982 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3195,(R Z7111 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7373 u16 16),(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),Z4562,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,(R Z5443 u22 22),Z2038,Z2038⟩,⟨(R u113 Z2712 113),(R Z6718 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,Z3713,(R (R Z7569 u88 88) u94 94),Z341⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z4791 u8 8),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u43 Z2214 43),Z5681,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2850,Z6836,Z2850,Z2850⟩⟩,⟨⟨(R u109 Z659 109),(R Z3982 u8 8),(R Z7771 u94 94),(R u109 Z659 109)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z4890 u8 8),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u109 Z2358 109),Z5779,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3028 107),(R (R Z6976 u70 70) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z971,Z4266,Z971,Z971⟩,⟨Z1873,Z5293,Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z6126,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7161,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z173,Z3547,(R (R Z7391 u16 16) u64 64),Z173⟩,⟨Z1254,Z4600,Z1254,Z1254⟩,⟨Z2063,(R Z5465 u22 22),Z2063,Z2063⟩,⟨(R Z2759 u22 22),Z6745,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3765,(R Z7617 u64 64),(R (R Z405 u70 70) u88 88)⟩,⟨Z1506,(R (R Z4810 u8 8) u22 22),Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z5710,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2878,Z6864,Z2878,Z2878⟩⟩,⟨⟨(R Z748 u16 16),(R Z4012 u8 8),(R Z7789 u94 94),(R Z748 u16 16)⟩,⟨Z1754,Z5202,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z5805,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3090,(R Z7019 u70 70),Z3090,Z3090⟩⟩,⟨⟨Z999,(R Z4340 u22 22),Z999,Z999⟩,⟨(R u45 Z1898 45),(R Z5319 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2605 113),(R Z6402 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3304,(R Z7233 u88 88),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7314 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4494,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1964,Z5370,Z1964,Z1964⟩,⟨Z2660,(R Z6570 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7457 u94 94),(R u65 Z232 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4680,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2094,(R Z5497 u22 22),Z2094,Z2094⟩,⟨Z2784,Z6788,Z2784,Z2784⟩⟩,⟨⟨Z512,Z3828,(R Z7664 u88 88),Z512⟩,⟨Z1601,(R Z4857 u8 8),Z1601,Z1601⟩,⟨(R u107 Z2276 107),Z5743,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2958,(R Z6898 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4039 u8 8),Z7824,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),Z5258,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2507 113),Z5854,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7068,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R Z7345 u16 16),(R u1 Z45 1)⟩,⟨Z1128,Z4532,Z1128,Z1128⟩,⟨Z1996,Z5394,Z1996,Z1996⟩,⟨Z2677,(R Z6650 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3660,(R Z7534 u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1409 u92 92),(R Z4774 u8 8),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2155,Z5664,Z2155,Z2155⟩,⟨(R u127 Z2827 127),(R (R Z6820 u88 88) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3873,(R (R Z7686 u64 64) u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z4876 u8 8),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u109 Z2326 109),Z5764,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2986,(R Z6943 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z926 90),Z4224,Z7846,(R u90 Z926 90)⟩,⟨Z1851,Z5277,Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z6006,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3209 u94 94),(R Z7116 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7377 u16 16),(R u65 Z118 65)⟩,⟨(R u87 Z1194 87),Z4570,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2046 u111 111),(R Z5447 u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2719 113),(R Z6724 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3733,Z7584,(R u87 Z345 87)⟩,⟨Z1468,(R Z4795 u8 8),Z1468,Z1468⟩,⟨(R u43 Z2219 43),Z5685,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2859,(R Z6851 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z698 78),(R Z3988 u8 8),(R Z7777 u94 94),(R u78 Z698 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4895 u8 8),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5784,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z6980 u70 70) u88 88),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z982,Z4272,Z982,Z982⟩,⟨Z1878,Z5299,Z1878,Z1878⟩,⟨(R u113 Z2555 113),(R Z6169 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 Z3292 127),(R Z7169 u64 64),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z180,Z3555,(R (R Z7397 u16 16) u64 64),Z180⟩,⟨(R Z1278 u26 26),Z4608,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2078,(R Z5469 u22 22),Z2078,Z2078⟩,⟨Z2768,(R Z6752 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7625,(R u65 Z434 65)⟩,⟨(R Z1514 u94 94),(R Z4840 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨(R Z2888 u88 88),Z6870,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4018 u8 8),(R (R Z7793 u64 64) u94 94),(R Z772 u111 111)⟩,⟨Z1769,Z5206,Z1769,Z1769⟩,⟨Z2480,Z5812,Z2480,Z2480⟩,⟨(R Z3101 u92 92),(R (R Z7026 u64 64) u70 70),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4360 u22 22),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z1924 109),(R Z5323 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z6430,Z2626,Z2626⟩,⟨Z3309,(R Z7259 u94 94),Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38364 ok38364)
