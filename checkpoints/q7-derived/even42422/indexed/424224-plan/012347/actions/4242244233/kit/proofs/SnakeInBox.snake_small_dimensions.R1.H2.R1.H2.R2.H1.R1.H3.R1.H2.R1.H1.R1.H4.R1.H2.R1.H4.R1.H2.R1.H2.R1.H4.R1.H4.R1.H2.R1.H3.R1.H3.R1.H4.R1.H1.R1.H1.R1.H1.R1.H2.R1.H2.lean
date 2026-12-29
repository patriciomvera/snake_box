import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34294 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209815) (lf 3589) (lf 3589)) (node (lf 85667) (lf 23126890526) (lf 85667) (lf 85667)) (node (lf 8036082504795268) (lf 14525088692272) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198025) (lf 6908251439390740) (lf 61198025) (lf 61198025))) (node (node (lf 4758337232222555140) (lf 215971) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8200149517) (lf 66123822) (lf 8200149517) (lf 8200149517)) (node (lf 16385086166214) (lf 6624438387743752) (lf 16385086166214) (lf 16385086166214)) (node (lf 34557255345) (lf 9020278000614436) (lf 34557255345) (lf 34557255345))) (node (node (lf 27821153927) (lf 99936) (lf 27821153927) (lf 27821153927)) (node (lf 32258742416) (lf 17349552955488) (lf 32258742416) (lf 32258742416)) (node (lf 114327) (lf 8386955540200456) (lf 114327) (lf 114327)) (node (lf 129787) (lf 12942099642410) (lf 129787) (lf 129787))) (node (node (lf 12389946041476) (lf 39895064) (lf 12389946041476) (lf 12389946041476)) (node (lf 47802520) (lf 14522665423892) (lf 47802520) (lf 47802520)) (node (lf 52837) (lf 12938073110540) (lf 52837) (lf 52837)) (node (lf 204045) (lf 17623358165072) (lf 204045) (lf 204045)))) (node (node (node (lf 83595) (lf 216399) (lf 83595) (lf 83595)) (node (lf 8034429470852228) (lf 8880639217540126) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132489) (lf 17620552712242) (lf 14114132489) (lf 14114132489)) (node (lf 32825963) (lf 17612083863572) (lf 32825963) (lf 32825963))) (node (node (lf 71179) (lf 26210220048) (lf 71179) (lf 71179)) (node (lf 25412586125) (lf 32259498036) (lf 25412586125) (lf 25412586125)) (node (lf 15187876425) (lf 6274106492733448) (lf 15187876425) (lf 15187876425)) (node (lf 16807945781) (lf 8174478943081510) (lf 16807945781) (lf 16807945781))) (node (node (lf 10876100105) (lf 19337852944) (lf 10876100105) (lf 10876100105)) (node (lf 8201201189) (lf 29966245896) (lf 8201201189) (lf 8201201189)) (node (lf 111257) (lf 5850795049756684) (lf 111257) (lf 111257)) (node (lf 34021423805) (lf 12942904948784) (lf 34021423805) (lf 34021423805))) (node (node (lf 48053911) (lf 27400359964) (lf 48053911) (lf 48053911)) (node (lf 17205419926698) (lf 14523474927652) (lf 17205419926698) (lf 17205419926698)) (node (lf 124651) (lf 9023573314296844) (lf 124651) (lf 124651)) (lf 217375))) (node (node (node (lf 37032581) (lf 215393) (lf 37032581) (lf 37032581)) (node (lf 6587436553) (lf 14045636759592) (lf 6587436553) (lf 6587436553)) (node (lf 104011) (lf 15971289976900) (lf 104011) (lf 104011)) (node (lf 6597710796861000750) (lf 6204153822991396) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 10346570253) (lf 28505319452) (lf 10346570253) (lf 10346570253)) (node (lf 14911036943) (lf 52478024) (lf 14911036943) (lf 14911036943)) (node (lf 15725791765) (lf 8174200038640648) (lf 15725791765) (lf 15725791765)) (node (lf 64342709) (lf 6697972254930982) (lf 64342709) (lf 64342709))) (node (node (lf 23794622089) (lf 24196966416) (lf 23794622089) (lf 23794622089)) (node (lf 32930883237) (lf 14525079255052) (lf 32930883237) (lf 32930883237)) (node (lf 128723) (lf 8596275604768780) (lf 128723) (lf 128723)) (node (lf 34290392767) (lf 9020142440708146) (lf 34290392767) (lf 34290392767))) (node (node (lf 81563) (lf 33855396892) (lf 81563) (lf 81563)) (node (lf 66419373) (lf 17614231348772) (lf 66419373) (lf 66419373)) (node (lf 30722597) (lf 8386818906552334) (lf 30722597) (lf 30722597)) (lf 199979))) (node (node (node (lf 39654023) (lf 207213) (lf 39654023) (lf 39654023)) (node (lf 61691531) (lf 45137964) (lf 61691531) (lf 61691531)) (node (lf 29581743300) (lf 17624990548084) (lf 29581743300) (lf 29581743300)) (node (lf 29679209) (lf 8597103459721252) (lf 29679209) (lf 29679209))) (node (node (lf 14038137640068) (lf 33855407662) (lf 14038137640068) (lf 14038137640068)) (node (lf 6589010449) (lf 32267886676) (lf 6589010449) (lf 6589010449)) (node (lf 45591) (lf 8385993467518984) (lf 45591) (lf 45591)) (node (lf 126697) (lf 8389845784776742) (lf 126697) (lf 126697))) (node (node (lf 11422411283) (lf 14039194286104) (lf 11422411283) (lf 11422411283)) (node (lf 10915272581735462) (lf 15348102881294) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 32815645) (lf 6907838048785420) (lf 32815645) (lf 32815645)) (node (lf 197891) (lf 8389848737566780) (lf 197891) (lf 197891))) (node (node (lf 15281266961550) (lf 14183076237340) (lf 15281266961550) (lf 15281266961550)) (node (lf 102083) (lf 16385209588774) (lf 102083) (lf 102083)) (node (lf 64872167) (lf 8596276678510612) (lf 64872167) (lf 64872167)) (lf 202035)))) (node (node (node (node (lf 9739) (lf 202053) (lf 9739) (lf 9739)) (node (lf 7125357093) (lf 17475986545694) (lf 7125357093) (lf 7125357093)) (node (lf 20746823) (lf 15972895346736) (lf 20746823) (lf 20746823)) (node (lf 63296201) (lf 9019313780449300) (lf 63296201) (lf 63296201))) (node (node (lf 20573393543) (lf 212349) (lf 20573393543) (lf 20573393543)) (node (lf 16013861) (lf 17344989535278) (lf 16013861) (lf 16013861)) (node (lf 8389164117101710) (lf 8172550771186696) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408981680) (lf 15964957614116) (lf 32408981680) (lf 32408981680))) (node (node (lf 10877042234502) (lf 66123843) (lf 10877042234502) (lf 10877042234502)) (node (lf 10770135703634962) (lf 14519709476872) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 8670640303869078) (lf 16373517950984) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 128755) (lf 9020278805920810) (lf 128755) (lf 128755))) (node (node (lf 14592727393412) (lf 7472851201331224) (lf 14592727393412) (lf 14592727393412)) (node (lf 65896125) (lf 14526155098132) (lf 65896125) (lf 65896125)) (node (lf 58987) (lf 9020137340434444) (lf 58987) (lf 58987)) (node (lf 208143) (lf 9023997979191400) (lf 208143) (lf 208143)))) (node (node (node (lf 6836920372497540) (lf 206161) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5299825684777029154) (lf 27400363048) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 27030030985) (lf 28369264700) (lf 27030030985) (lf 27030030985)) (node (lf 29661741) (lf 9023986704902164) (lf 29661741) (lf 29661741))) (node (node (lf 37558923) (lf 51191824) (lf 37558923) (lf 37558923)) (node (lf 12942929384588) (lf 26891292726) (lf 12942929384588) (lf 12942929384588)) (node (lf 15187876369) (lf 11288268785672) (lf 15187876369) (lf 15187876369)) (node (lf 13097123365570612) (lf 6626778876502054) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 4463113) (lf 16512031143952) (lf 4463113) (lf 4463113)) (node (lf 15717393957) (lf 16795907975176) (lf 15717393957) (lf 15717393957)) (node (lf 38427) (lf 10189294020620) (lf 38427) (lf 38427)) (node (lf 17626208778428) (lf 9020142172272688) (lf 17626208778428) (lf 17626208778428))) (node (node (lf 9857674860046344) (lf 32241635356) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17205417301146) (lf 14525085546532) (lf 17205417301146) (lf 17205417301146)) (node (lf 124579) (lf 8174063404992526) (lf 124579) (lf 124579)) (lf 199973))) (node (node (node (lf 39131781) (lf 197987) (lf 39131781) (lf 39131781)) (node (lf 14105727525) (lf 14595931543592) (lf 14105727525) (lf 14105727525)) (node (lf 53843595) (lf 31193878608) (lf 53843595) (lf 53843595)) (node (lf 34288819943) (lf 6907841270010916) (lf 34288819943) (lf 34288819943))) (node (node (lf 4830535838627795972) (lf 42810398) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8468059663) (lf 27702369356) (lf 8468059663) (lf 8468059663)) (node (lf 6128983214008076308) (lf 6204150064894984) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 8883330578753716) (lf 8386822127777830) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 12114126772360) (lf 27418204176) (lf 12114126772360) (lf 12114126772360)) (node (lf 64322229) (lf 14526153000972) (lf 64322229) (lf 64322229)) (node (lf 128667) (lf 6274244468558860) (lf 128667) (lf 128667)) (node (lf 9024755801373886) (lf 17616110395442) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 16005653) (lf 14180391872540) (lf 16005653) (lf 16005653)) (node (lf 8470158879) (lf 14522670142502) (lf 8470158879) (lf 8470158879)) (node (lf 61196965) (lf 15962004824078) (lf 61196965) (lf 61196965)) (lf 208171))) (node (node (node (lf 43851399) (lf 203119) (lf 43851399) (lf 43851399)) (node (lf 8200149547) (lf 7191378906877996) (lf 8200149547) (lf 8200149547)) (node (lf 15145852569740) (lf 5990982246471688) (lf 15145852569740) (lf 15145852569740)) (node (lf 15195755089) (lf 8175028430464036) (lf 15195755089) (lf 15195755089))) (node (node (lf 14041896524420) (lf 51211318) (lf 14041896524420) (lf 14041896524420)) (node (lf 15179471401) (lf 66123872) (lf 15179471401) (lf 15179471401)) (node (lf 60951) (lf 8175024672367624) (lf 60951) (lf 60951)) (node (lf 125673) (lf 9023576803957798) (lf 125673) (lf 125673))) (node (node (lf 11422415381) (lf 39866392) (lf 11422415381) (lf 11422415381)) (node (lf 48064167) (lf 14526153525262) (lf 48064167) (lf 48064167)) (node (lf 33880910028) (lf 9018900389843980) (lf 33880910028) (lf 33880910028)) (node (lf 203659) (lf 9023992073611324) (lf 203659) (lf 203659))) (node (node (lf 25443869) (lf 14596199980060) (lf 25443869) (lf 25443869)) (node (lf 5840188786643076100) (lf 14523476500522) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 60657319) (lf 6626089265810452) (lf 60657319) (lf 60657319)) (lf 220469)))) (node (node (node (node (lf 75397) (lf 213321) (lf 75397) (lf 75397)) (node (lf 5263725831013024772) (lf 26885001246) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 60661447) (lf 17622162800688) (lf 60661447) (lf 60661447)) (node (lf 54827) (lf 9019451219403796) (lf 54827) (lf 54827))) (node (node (lf 27015844485) (lf 210303) (lf 27015844485) (lf 27015844485)) (node (lf 25413638827) (lf 32241664046) (lf 25413638827) (lf 25413638827)) (node (lf 10892384785) (lf 6273006981097480) (lf 10892384785) (lf 10892384785)) (node (lf 124531) (lf 8389845516341284) (lf 124531) (lf 124531))) (node (node (lf 14177456430726) (lf 14595423774792) (lf 14177456430726) (lf 14177456430726)) (node (lf 24609384083) (lf 15346759126024) (lf 24609384083) (lf 24609384083)) (node (lf 25473609) (lf 9023160460562440) (lf 25473609) (lf 25473609)) (node (lf 33880693) (lf 16378081353770) (lf 33880693) (lf 33880693))) (node (node (lf 14433815) (lf 8458288505067544) (lf 14433815) (lf 14433815)) (node (lf 49632923) (lf 16385204870164) (lf 49632923) (lf 49632923)) (node (lf 120549) (lf 8176262159829004) (lf 120549) (lf 120549)) (lf 206101))) (node (node (node (lf 9703941) (lf 217429) (lf 9703941) (lf 9703941)) (node (lf 24471487622) (lf 52465704) (lf 24471487622) (lf 24471487622)) (node (lf 31325522569) (lf 16795921606716) (lf 31325522569) (lf 31325522569)) (node (lf 12815646908782636) (lf 6626091413294116) (lf 12815646908782636) (lf 12815646908782636))) (node (node (lf 44899979) (lf 51195928) (lf 44899979) (lf 44899979)) (node (lf 8468586027) (lf 47759414) (lf 8468586027) (lf 8468586027)) (node (lf 15192072721) (lf 9018487536109576) (lf 15192072721) (lf 15192072721)) (node (lf 66448115) (lf 8597103728156710) (lf 66448115) (lf 66448115))) (node (node (lf 21242381) (lf 37769232) (lf 21242381) (lf 21242381)) (node (lf 15719492117) (lf 14519710525452) (lf 15719492117) (lf 15719492117)) (node (lf 113355) (lf 5992632050796556) (lf 113355) (lf 113355)) (node (lf 17347436095) (lf 9020691928090672) (lf 17347436095) (lf 17347436095))) (node (node (lf 40184457) (lf 45111324) (lf 40184457) (lf 40184457)) (node (lf 16793233949) (lf 14526159292452) (lf 16793233949) (lf 16793233949)) (node (lf 53861) (lf 6907563439311886) (lf 53861) (lf 53861)) (lf 208165))) (node (node (node (lf 51718789) (lf 201065) (lf 51718789) (lf 51718789)) (node (lf 10421727417093156) (lf 24204306476) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 105037) (lf 34418262096) (lf 105037) (lf 105037)) (node (lf 34288291535) (lf 8596691142857764) (lf 34288291535) (lf 34288291535))) (node (node (lf 23257750155) (lf 42778664) (lf 23257750155) (lf 23257750155)) (node (lf 14914706983) (lf 33876408396) (lf 14914706983) (lf 14914706983)) (node (lf 32939281045) (lf 11700585649160) (lf 32939281045) (lf 32939281045)) (node (lf 126695) (lf 9020278269049894) (lf 126695) (lf 126695))) (node (node (lf 75283) (lf 32250060816) (lf 75283) (lf 75283)) (node (lf 25414683285) (lf 16385202773004) (lf 25414683285) (lf 25414683285)) (node (lf 25475661) (lf 8174200575511564) (lf 25475661) (lf 25475661)) (node (lf 17347443297) (lf 8175856285416508) (lf 17347443297) (lf 17347443297))) (node (node (lf 81439) (lf 53516316) (lf 81439) (lf 81439)) (node (lf 21869721578542) (lf 14525086070822) (lf 21869721578542) (lf 21869721578542)) (node (lf 118375) (lf 5992633124538388) (lf 118375) (lf 118375)) (lf 220463))) (node (node (node (lf 6977933276680327) (lf 216433) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6051088909) (lf 47737902) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485732934) (lf 9639001331720) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29676081) (lf 6909078220601380) (lf 29676081) (lf 29676081))) (node (node (lf 10611335695) (lf 53577292) (lf 10611335695) (lf 10611335695)) (node (lf 10703752285149224) (lf 34157427836) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 111303) (lf 12937536239624) (lf 111303) (lf 111303)) (node (lf 131801) (lf 6697148158074922) (lf 131801) (lf 131801))) (node (node (lf 4974933053049678340) (lf 17475181236248) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 50163351) (lf 16385203297294) (lf 50163351) (lf 50163351)) (node (lf 48671) (lf 12113439383564) (lf 48671) (lf 48671)) (node (lf 220075) (lf 15968447275070) (lf 220075) (lf 220075))) (node (node (lf 25442841) (lf 28479367196) (lf 25442841) (lf 25442841)) (node (lf 30789702341) (lf 14525355555882) (lf 30789702341) (lf 30789702341)) (node (lf 15194165801) (lf 8385307883359252) (lf 15194165801) (lf 15194165801)) (lf 217399)))) (node (node (node (node (lf 75399) (lf 216397) (lf 75399) (lf 75399)) (node (lf 12392634598532) (lf 41467934) (lf 12392634598532) (lf 12392634598532)) (node (lf 102985) (lf 28366643250) (lf 102985) (lf 102985)) (node (lf 62772907) (lf 9020138414176276) (lf 62772907) (lf 62772907))) (node (node (lf 13763258682500) (lf 217471) (lf 13763258682500) (lf 13763258682500)) (node (lf 25412589197) (lf 27427641396) (lf 25412589197) (lf 25412589197)) (node (lf 15192072783) (lf 8595175556261896) (lf 15192072783) (lf 15192072783)) (node (lf 65922739) (lf 9023988852385828) (lf 65922739) (lf 65922739))) (node (node (lf 4464141) (lf 20438855696) (lf 4464141) (lf 4464141)) (node (lf 63794867) (lf 14525078206472) (lf 63794867) (lf 63794867)) (node (lf 111317) (lf 6624438924614668) (lf 111317) (lf 111317)) (node (lf 34560407229) (lf 8175030041076784) (lf 34560407229) (lf 34560407229))) (node (node (lf 48050839) (lf 14177439071260) (lf 48050839) (lf 48050839)) (node (lf 65896107) (lf 14522132745252) (lf 65896107) (lf 65896107)) (node (lf 120551) (lf 17611010121740) (lf 120551) (lf 120551)) (lf 215325))) (node (node (node (lf 18094597) (lf 218455) (lf 18094597) (lf 18094597)) (node (lf 15829951136902) (lf 49192) (lf 15829951136902) (lf 15829951136902)) (node (lf 15969948371080) (lf 29980401726) (lf 15969948371080) (lf 15969948371080)) (node (lf 17075330607) (lf 8174203796737060) (lf 17075330607) (lf 17075330607))) (node (node (lf 7118946179815563) (lf 83484) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6589009423) (lf 7262023871666230) (lf 6589009423) (lf 6589009423)) (node (lf 108227) (lf 6626087655197704) (lf 108227) (lf 108227)) (node (lf 66448101) (lf 12254367999014) (lf 66448101) (lf 66448101))) (node (node (lf 10884489737) (lf 17474107494416) (lf 10884489737) (lf 10884489737)) (node (lf 49638067) (lf 14522663326732) (lf 49638067) (lf 49638067)) (node (lf 114379) (lf 6696319497816076) (lf 114379) (lf 114379)) (node (lf 6886012573489609790) (lf 8389847126954032) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 14863981684872) (lf 27400363036) (lf 14863981684872) (lf 14863981684872)) (node (lf 11126790996121628) (lf 16383598451748) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 60005) (lf 9019312975142926) (lf 60005) (lf 60005)) (lf 208167))) (node (node (node (lf 3936775) (lf 199021) (lf 3936775) (lf 3936775)) (node (lf 5372023466279846922) (lf 26888671276) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20220429) (lf 17623383081064) (lf 20220429) (lf 20220429)) (node (lf 17487022118094) (lf 6697147352768548) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 27552717445) (lf 83502) (lf 27552717445) (lf 27552717445)) (node (lf 5444222897720151054) (lf 32266313806) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 8599858840176788) (lf 6697143594672136) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973415) (lf 15965226049574) (lf 66973415) (lf 66973415))) (node (node (lf 47000211) (lf 13763247902736) (lf 47000211) (lf 47000211)) (node (lf 93751) (lf 14521858541582) (lf 93751) (lf 93751)) (node (lf 32815701) (lf 6204150601765900) (lf 32815701) (lf 32815701)) (node (lf 34560932593) (lf 9020693538703420) (lf 34560932593) (lf 34560932593))) (node (node (lf 25677344399) (lf 62971932) (lf 25677344399) (lf 25677344399)) (node (lf 34275683999) (lf 28363497510) (lf 34275683999) (lf 34275683999)) (node (lf 62771943) (lf 6696320571557908) (lf 62771943) (lf 62771943)) (lf 207153))) (node (node (node (lf 9808650761) (lf 202101) (lf 9808650761) (lf 9808650761)) (node (lf 11818509) (lf 54041646) (lf 11818509) (lf 11818509)) (node (lf 6020685853350202382) (lf 5780013451320328) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 15194169905) (lf 8597928093448228) (lf 15194169905) (lf 15194169905))) (node (node (lf 4866635141830415366) (lf 55674452) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32392960657) (lf 8458845508642894) (lf 32392960657) (lf 32392960657)) (node (lf 126675) (lf 9020136803563528) (lf 126675) (lf 126675)) (node (lf 33356411) (lf 9019316733239338) (lf 33356411) (lf 33356411))) (node (node (lf 24333593221) (lf 26883428376) (lf 24333593221) (lf 24333593221)) (node (lf 48065177) (lf 14521860114452) (lf 48065177) (lf 48065177)) (node (lf 25473617) (lf 8175025209238540) (lf 25473617) (lf 25473617)) (node (lf 208137) (lf 8389849811308612) (lf 208137) (lf 208137))) (node (node (lf 20003) (lf 17349552955420) (lf 20003) (lf 20003)) (node (lf 30791801541) (lf 15971283161130) (lf 30791801541) (lf 30791801541)) (node (lf 12674084653010984) (lf 6626364143719444) (lf 12674084653010984) (lf 12674084653010984)) (lf 203069))))) (node (node (node (node (node (lf 5637) (lf 222127) (lf 5637) (lf 5637)) (node (lf 87715) (lf 12390725868574) (lf 87715) (lf 87715)) (node (lf 8036632260609156) (lf 15349722413104) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 63296229) (lf 8174888844025876) (lf 63296229) (lf 63296229))) (node (node (lf 4758337233296296964) (lf 199555) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16015917) (lf 66649134) (lf 16015917) (lf 16015917)) (node (lf 15283559959694) (lf 6694807132445704) (lf 15283559959694) (lf 15283559959694)) (node (lf 34557252273) (lf 13491050154020) (lf 34557252273) (lf 34557252273))) (node (node (lf 27824824975) (lf 62998128) (lf 27824824975) (lf 27824824975)) (node (lf 63005328) (lf 14518635730952) (lf 63005328) (lf 63005328)) (node (lf 126663) (lf 9020274242518024) (lf 126663) (lf 126663)) (node (lf 66975475) (lf 8175716430542890) (lf 66975475) (lf 66975475))) (node (node (lf 14588969297028) (lf 32252157976) (lf 14588969297028) (lf 14588969297028)) (node (lf 50166451) (lf 14523470733332) (lf 50166451) (lf 50166451)) (node (lf 54885) (lf 8175712404011020) (lf 54885) (lf 54885)) (node (lf 206093) (lf 17624163474512) (lf 206093) (lf 206093)))) (node (node (node (lf 99979) (lf 218447) (lf 99979) (lf 99979)) (node (lf 85543) (lf 45111336) (lf 85543) (lf 85543)) (node (lf 5912387943877872708) (lf 17622163324978) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32822861) (lf 8389843368857620) (lf 32822861) (lf 32822861))) (node (node (lf 3938827) (lf 13421542128656) (lf 3938827) (lf 3938827)) (node (lf 6626779844921484) (lf 33870116916) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 10891858449) (lf 6625950216243208) (lf 10891858449) (lf 10891858449)) (node (lf 16807938645) (lf 8596691411293222) (lf 16807938645) (lf 16807938645))) (node (node (lf 12853775) (lf 19339425808) (lf 12853775) (lf 12853775)) (node (lf 8201201173) (lf 15971274248200) (lf 8201201173) (lf 8201201173)) (node (lf 47691) (lf 5991532539160588) (lf 47691) (lf 47691)) (node (lf 17626208790748) (lf 8175717235849264) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 48049799) (lf 27669319708) (lf 48049799) (lf 48049799)) (node (lf 17205419926682) (lf 15348108648484) (lf 17205419926682) (lf 17205419926682)) (node (lf 120515) (lf 9023985631160332) (lf 120515) (lf 120515)) (lf 218399))) (node (node (node (lf 39129733) (lf 217441) (lf 39129733) (lf 39129733)) (node (lf 14105727527) (lf 14183076237352) (lf 14105727527) (lf 14105727527)) (node (lf 20748875) (lf 16383606840388) (lf 20748875) (lf 20748875)) (node (lf 6597218146260130862) (lf 6274522567693348) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10346576397) (lf 51167260) (lf 10346576397) (lf 10346576397)) (node (lf 8468059687) (lf 32264740936) (lf 8468059687) (lf 8468059687)) (node (lf 6128983214411523140) (lf 8385306272746504) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64334517) (lf 6909078489036838) (lf 64334517) (lf 64334517))) (node (node (lf 23794621065) (lf 7260369503938576) (lf 23794621065) (lf 23794621065)) (node (lf 32930883221) (lf 15349712975884) (lf 32930883221) (lf 32930883221)) (node (lf 108187) (lf 9018488072980492) (lf 108187) (lf 108187)) (node (lf 9024756340350174) (lf 9020279879662642) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 79507) (lf 34124356636) (lf 79507) (lf 79507)) (node (lf 34006723245) (lf 17620549042212) (lf 34006723245) (lf 34006723245)) (node (lf 26511909) (lf 9020137608869902) (lf 26511909) (lf 26511909)) (lf 203051))) (node (node (node (lf 43848327) (lf 209261) (lf 43848327) (lf 43848327)) (node (lf 16103487915146) (lf 32257400876) (lf 16103487915146) (lf 16103487915146)) (node (lf 15145852569740) (lf 17624993693812) (lf 15145852569740) (lf 15145852569740)) (node (lf 33874543) (lf 9019315927932964) (lf 33874543) (lf 33874543))) (node (node (lf 7189451020506244) (lf 47269428) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 15179472425) (lf 33878505556) (lf 15179472425) (lf 15179472425)) (node (lf 42519) (lf 9019312169836552) (lf 42519) (lf 42519)) (node (lf 67496681) (lf 8600952018882598) (lf 67496681) (lf 67496681))) (node (node (lf 7121154581) (lf 20426274840) (lf 7121154581) (lf 7121154581)) (node (lf 10915272581735446) (lf 14525079779342) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 58043085) (lf 11701122520076) (lf 58043085) (lf 58043085)) (node (lf 199555) (lf 8600954971672636) (lf 199555) (lf 199555))) (node (node (lf 7824008685366414) (lf 14183613110300) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 104131) (lf 16795915839526) (lf 104131) (lf 104131)) (node (lf 62770887) (lf 9018489146722324) (lf 62770887) (lf 62770887)) (lf 207155)))) (node (node (node (node (lf 4650039322884967428) (lf 204101) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7124306437) (lf 24200636446) (lf 7124306437) (lf 7124306437)) (node (lf 54366919) (lf 16385212210224) (lf 54366919) (lf 54366919)) (node (lf 16524007557320) (lf 6626913899537428) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 27015844487) (lf 213919) (lf 27015844487) (lf 27015844487)) (node (lf 11815437) (lf 17482429013038) (lf 11815437) (lf 11815437)) (node (lf 10892384841) (lf 8383657005292552) (lf 10892384841) (lf 10892384841)) (node (lf 34423037104) (lf 16377276047396) (lf 34423037104) (lf 34423037104))) (node (node (lf 7258857692533894) (lf 66160252) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 10774259140945442) (lf 14521856968712) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 25473621) (lf 16785836384264) (lf 25473621) (lf 25473621)) (node (lf 128747) (lf 13491855460394) (lf 128747) (lf 128747))) (node (node (lf 14592728181380) (lf 13764321644568) (lf 14592728181380) (lf 14592728181380)) (node (lf 49637035) (lf 28358778900) (lf 49637035) (lf 49637035)) (node (lf 58947) (lf 8175849842965516) (lf 58947) (lf 58947)) (node (lf 198933) (lf 9023998784497774) (lf 198933) (lf 198933)))) (node (node (node (lf 68101) (lf 211285) (lf 68101) (lf 68101)) (node (lf 5299825134215644166) (lf 25189416) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31325523593) (lf 15971287879740) (lf 31325523593) (lf 31325523593)) (node (lf 32807469) (lf 5992772710976548) (lf 32807469) (lf 32807469))) (node (node (lf 40704651) (lf 26212326424) (lf 40704651) (lf 40704651)) (node (lf 12942525941900) (lf 27428165686) (lf 12942525941900) (lf 12942525941900)) (node (lf 15192072777) (lf 8174062599686152) (lf 15192072777) (lf 15192072777)) (node (lf 13096641922902068) (lf 12116929044518) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 6581131785) (lf 17336668010512) (lf 6581131785) (lf 6581131785)) (node (lf 15717393941) (lf 17620541702152) (lf 15717393941) (lf 15717393941)) (node (lf 63003) (lf 8172963624921100) (lf 63003) (lf 63003)) (node (lf 17419646122172) (lf 9020279611227184) (lf 17419646122172) (lf 17419646122172))) (node (node (lf 20574972553) (lf 33855393820) (lf 20574972553) (lf 20574972553)) (node (lf 96829) (lf 15349719267364) (lf 96829) (lf 96829)) (node (lf 100003) (lf 8385169639098382) (lf 100003) (lf 100003)) (lf 202021))) (node (node (node (lf 43326085) (lf 207203) (lf 43326085) (lf 43326085)) (node (lf 14103628297) (lf 27405621288) (lf 14103628297) (lf 14103628297)) (node (lf 61710027) (lf 31999188048) (lf 61710027) (lf 61710027)) (node (lf 32409243343) (lf 11704343745572) (lf 32409243343) (lf 32409243343))) (node (node (lf 4830535840239196682) (lf 51199006) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 14914706987) (lf 28507678796) (lf 14914706987) (lf 14914706987)) (node (lf 32940337861) (lf 6626362533106696) (lf 32940337861) (lf 32940337861)) (node (lf 33353271) (lf 8597928361883686) (lf 33353271) (lf 33353271))) (node (node (lf 23660403852) (lf 27686640656) (lf 23660403852) (lf 23660403852)) (node (lf 47532693) (lf 28356681740) (lf 47532693) (lf 47532693)) (node (lf 8811378329097370) (lf 6626088192068620) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 8989227831901374) (lf 9023166097707058) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 16005645) (lf 47737884) (lf 16005645) (lf 16005645)) (node (lf 17062194735) (lf 14523475451942) (lf 17062194735) (lf 17062194735)) (node (lf 64342725) (lf 16374323257358) (lf 64342725) (lf 64342725)) (lf 215343))) (node (node (node (lf 52240007) (lf 205711) (lf 52240007) (lf 52240007)) (node (lf 6588487181) (lf 7473128763594796) (lf 6588487181) (lf 6588487181)) (node (lf 29581740172) (lf 6272457225279496) (lf 29581740172) (lf 29581740172)) (node (lf 15195755057) (lf 8597240898675748) (lf 15195755057) (lf 15195755057))) (node (node (lf 73231) (lf 52512328) (lf 73231) (lf 73231)) (node (lf 15179471377) (lf 66649184) (lf 15179471377) (lf 15179471377)) (node (lf 6165082517612825622) (lf 8597237140579336) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 125657) (lf 9023989120821286) (lf 125657) (lf 125657))) (node (node (lf 4973805503337735172) (lf 14039194292248) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 48064151) (lf 29967818766) (lf 48064151) (lf 48064151)) (node (lf 49759) (lf 6274931663331340) (lf 49759) (lf 49759)) (node (lf 205711) (lf 13494539814974) (lf 205711) (lf 205711))) (node (node (lf 25443865) (lf 27674057756) (lf 25443865) (lf 25443865)) (node (lf 5840189336398889988) (lf 15348110221354) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8671741968485542) (lf 6907564244618260) (lf 8671741968485542) (lf 8671741968485542)) (lf 210231)))) (node (node (node (node (lf 83589) (lf 214345) (lf 83589) (lf 83589)) (node (lf 5263726380768838660) (lf 27421874206) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54365831) (lf 14525089216562) (lf 54365831) (lf 54365831)) (node (lf 29152811) (lf 6909076073117716) (lf 29152811) (lf 29152811))) (node (node (lf 27017941637) (lf 211867) (lf 27017941637) (lf 27017941637)) (node (lf 23801976461) (lf 17349552955438) (lf 23801976461) (lf 23801976461)) (node (lf 13040393801) (lf 6624850704607240) (lf 13040393801) (lf 13040393801)) (node (lf 30729779) (lf 8600951750447140) (lf 30729779) (lf 30729779))) (node (node (lf 14177456166022) (lf 17344202864712) (lf 14177456166022) (lf 14177456166022)) (node (lf 47539859) (lf 14522662278152) (lf 47539859) (lf 47539859)) (node (lf 25473561) (lf 9023572777425928) (lf 25473561) (lf 25473561)) (node (lf 33880637) (lf 17615036653610) (lf 33880637) (lf 33880637))) (node (node (lf 40185491) (lf 21216902172) (lf 40185491) (lf 40185491)) (node (lf 50161323) (lf 16795911120916) (lf 50161323) (lf 50161323)) (node (lf 124645) (lf 9020687096252428) (lf 124645) (lf 124645)) (lf 213273))) (node (node (node (lf 18092549) (lf 218453) (lf 18092549) (lf 18092549)) (node (lf 30917873314) (lf 53516328) (lf 30917873314) (lf 30917873314)) (node (lf 31329718921) (lf 16797532219452) (lf 31329718921) (lf 31329718921)) (node (lf 12815647714089004) (lf 6696460157996068) (lf 12815647714089004) (lf 12815647714089004))) (node (node (lf 53288587) (lf 42749980) (lf 53288587) (lf 53288587)) (node (lf 6589011471) (lf 32260022326) (lf 6589011471) (lf 6589011471)) (node (lf 6056784125626454032) (lf 5992768952880136) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 64349909) (lf 9019316196368422) (lf 64349909) (lf 64349909))) (node (node (lf 10884489741) (lf 14175560028176) (lf 10884489741) (lf 10884489741)) (node (lf 15717386773) (lf 14521858017292) (lf 15717386773) (lf 15717386773)) (node (lf 128733) (lf 6203738284902412) (lf 128733) (lf 128733)) (node (lf 6886012574028586078) (lf 15966568226864) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 29165431433) (lf 14041878648860) (lf 29165431433) (lf 29165431433)) (node (lf 16793229853) (lf 28362973220) (lf 16793229853) (lf 16793229853)) (node (lf 30724709) (lf 6626363338413070) (lf 30724709) (lf 30724709)) (lf 197927))) (node (node (node (lf 51726981) (lf 202089) (lf 51726981) (lf 51726981)) (node (lf 87595) (lf 7190004517333036) (lf 87595) (lf 87595)) (node (lf 21273157) (lf 16386429344872) (lf 21273157) (lf 21273157)) (node (lf 8953355324476622) (lf 9018903611069476) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 27552717451) (lf 45172268) (lf 27552717451) (lf 27552717451)) (node (lf 14910508559) (lf 34144844876) (lf 14910508559) (lf 14910508559)) (node (lf 8600134121530564) (lf 8174474916549640) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 126647) (lf 13491318589478) (lf 126647) (lf 126647))) (node (node (lf 13380115) (lf 33860679696) (lf 13380115) (lf 13380115)) (node (lf 32932981413) (lf 16795909023756) (lf 32932981413) (lf 32932981413)) (node (lf 32817757) (lf 8385306809617420) (lf 32817757) (lf 32817757)) (node (lf 17347437153) (lf 9020281221839932) (lf 17347437153) (lf 17347437153))) (node (node (lf 16530959) (lf 54041628) (lf 16530959) (lf 16530959)) (node (lf 50163359) (lf 15349719791654) (lf 50163359) (lf 50163359)) (node (lf 29151847) (lf 6203739358644244) (lf 29151847) (lf 29151847)) (lf 198961))) (node (node (node (lf 70153) (lf 218023) (lf 70153) (lf 70153)) (node (lf 11818533) (lf 17341768297518) (lf 11818533) (lf 11818533)) (node (lf 6020121941324106766) (lf 8172413332232200) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33874513) (lf 12941294336036) (lf 33874513) (lf 33874513))) (node (node (lf 10615529999) (lf 54085198) (lf 10615529999) (lf 10615529999)) (node (lf 5480321169996402704) (lf 14183617829964) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 126681) (lf 8175711867140104) (lf 126681) (lf 126681)) (node (lf 119513) (lf 6908254392180778) (lf 119513) (lf 119513))) (node (node (lf 24333593235) (lf 23125317656) (lf 24333593235) (lf 24333593235)) (node (lf 48058007) (lf 16795909548046) (lf 48058007) (lf 48058007)) (node (lf 114383) (lf 8174887770284044) (lf 114383) (lf 114383)) (node (lf 200969) (lf 9023167708319806) (lf 200969) (lf 200969))) (node (node (lf 25442833) (lf 17345794844700) (lf 25442833) (lf 25442833)) (node (lf 27567426181) (lf 15349989276714) (lf 27567426181) (lf 27567426181)) (node (lf 12674084653025352) (lf 8596414117465108) (lf 12674084653025352) (lf 12674084653025352)) (lf 219447)))) (node (node (node (node (lf 83591) (lf 210255) (lf 83591) (lf 83591)) (node (lf 15692245060258) (lf 32253730846) (lf 15692245060258) (lf 15692245060258)) (node (lf 14114132549) (lf 15971285258290) (lf 14114132549) (lf 14114132549)) (node (lf 65918635) (lf 9020275853130772) (lf 65918635) (lf 65918635))) (node (node (lf 13764332424324) (lf 219519) (lf 13764332424324) (lf 13764332424324)) (node (lf 25413638821) (lf 27696077876) (lf 25413638821) (lf 25413638821)) (node (lf 13040393745) (lf 5851894024521736) (lf 13040393745) (lf 13040393745)) (node (lf 8813030826419378) (lf 6204154091426854) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6581132813) (lf 10464712994832) (lf 6581132813) (lf 6581132813)) (node (lf 63792787) (lf 15349711927304) (lf 63792787) (lf 63792787)) (node (lf 56994457) (lf 9776977157132) (lf 56994457) (lf 56994457)) (node (lf 34023008957) (lf 8597242509288496) (lf 34023008957) (lf 34023008957))) (node (node (lf 41758355) (lf 21231582236) (lf 41758355) (lf 41758355)) (node (lf 47011483) (lf 15346766466084) (lf 47011483) (lf 47011483)) (node (lf 124647) (lf 8389842295115788) (lf 124647) (lf 124647)) (lf 220445))) (node (node (node (lf 9710085) (lf 207763) (lf 9710085) (lf 9710085)) (node (lf 6587436581) (lf 62971944) (lf 6587436581) (lf 6587436581)) (node (lf 8177644761352328) (lf 16385215880254) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15195741743) (lf 8385310030842916) (lf 15195741743) (lf 15195741743))) (node (node (lf 72205) (lf 34332) (lf 72205) (lf 72205)) (node (lf 14911036967) (lf 27432884296) (lf 14911036967) (lf 14911036967)) (node (lf 124627) (lf 6696456399899656) (lf 124627) (lf 124627)) (node (lf 66448085) (lf 8175028698899494) (lf 66448085) (lf 66448085))) (node (node (lf 21258769) (lf 23123220496) (lf 21258769) (lf 21258769)) (node (lf 47539877) (lf 14523468636172) (lf 47539877) (lf 47539877)) (node (lf 128735) (lf 11288805656588) (lf 128735) (lf 128735)) (node (lf 6885977045520137278) (lf 9023165829271600) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8141339) (lf 27669322780) (lf 8141339) (lf 8141339)) (node (lf 11126790996121628) (lf 16385209064484) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 51781) (lf 6697969033705486) (lf 51781) (lf 51781)) (lf 214313))) (node (node (node (lf 10228231) (lf 200045) (lf 10228231) (lf 10228231)) (node (lf 10492233063875594) (lf 27425544236) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5984022775292528652) (lf 16799551514734) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17487022116046) (lf 6908253586874404) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 27560059533) (lf 99886) (lf 27560059533) (lf 27560059533)) (node (lf 90673) (lf 33876932686) (lf 90673) (lf 90673)) (node (lf 8600133718083732) (lf 6908249828777992) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66973367) (lf 16377544482854) (lf 66973367) (lf 66973367))) (node (node (lf 47001235) (lf 17336668045328) (lf 47001235) (lf 47001235)) (node (lf 8470160935) (lf 15346492262414) (lf 8470160935) (lf 8470160935)) (node (lf 24422941) (lf 6274519346467852) (lf 24422941) (lf 24422941)) (node (lf 67501809) (lf 15968178839612) (lf 67501809) (lf 67501809))) (node (node (lf 15277104901262) (lf 66123804) (lf 15277104901262) (lf 15277104901262)) (node (lf 34141465758) (lf 15971282112550) (lf 34141465758) (lf 34141465758)) (node (lf 64869095) (lf 6907426805663764) (lf 64869095) (lf 64869095)) (lf 208177))) (node (node (node (lf 9808654857) (lf 205173) (lf 9808654857) (lf 9808654857)) (node (lf 8200149541) (lf 55617582) (lf 8200149541) (lf 8200149541)) (node (lf 27836386959) (lf 5850382196022280) (lf 27836386959) (lf 27836386959)) (node (lf 6633810031208865840) (lf 9020140561659940) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 21378702987) (lf 49187) (lf 21378702987) (lf 21378702987)) (node (lf 46487696) (lf 8951426721556558) (lf 46487696) (lf 46487696)) (node (lf 108183) (lf 6909211901459464) (lf 108183) (lf 108183)) (node (lf 66976507) (lf 9019454172193834) (lf 66976507) (lf 66976507))) (node (node (lf 28628560517) (lf 27420301336) (lf 28628560517) (lf 28628560517)) (node (lf 93877) (lf 15346493835284) (lf 93877) (lf 93877)) (node (lf 33866329) (lf 9019450145661964) (lf 33866329) (lf 33866329)) (node (lf 198925) (lf 9023168513626180) (lf 198925) (lf 198925))) (node (node (lf 22051) (lf 17486992433180) (lf 22051) (lf 22051)) (node (lf 28642216581) (lf 16383600024618) (lf 28642216581) (lf 28642216581)) (node (lf 12674084652486696) (lf 9018901463585812) (lf 12674084652486696) (lf 12674084652486696)) (lf 205117))))) (node (node (node (node (node (lf 5639) (lf 198981) (lf 5639) (lf 5639)) (node (lf 91811) (lf 41442334) (lf 91811) (lf 91811)) (node (lf 8036632797480068) (lf 15349990849584) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 32407669449) (lf 8385995078131732) (lf 32407669449) (lf 32407669449))) (node (node (lf 4758337233298133510) (lf 201607) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 12868109) (lf 27405621294) (lf 12868109) (lf 12868109)) (node (lf 16385086166158) (lf 6905913366551560) (lf 16385086166158) (lf 16385086166158)) (node (lf 34423037160) (lf 8176265381054500) (lf 34423037160) (lf 34423037160))) (node (node (lf 27824823947) (lf 63014512) (lf 27824823947) (lf 27824823947)) (node (lf 32258742416) (lf 15343269451784) (lf 32258742416) (lf 32258742416)) (node (lf 102039) (lf 13487292057608) (lf 102039) (lf 102039)) (node (lf 66975467) (lf 8386822664648746) (lf 66975467) (lf 66975467))) (node (node (lf 14592728181394) (lf 33862776856) (lf 14592728181394) (lf 14592728181394)) (node (lf 50166443) (lf 14523739169812) (lf 50166443) (lf 50166443)) (node (lf 58981) (lf 8386818638116876) (lf 58981) (lf 58981)) (node (lf 208141) (lf 17624968783952) (lf 208141) (lf 208141)))) (node (node (node (lf 83603) (lf 221519) (lf 83603) (lf 83603)) (node (lf 7394316839) (lf 14041878648872) (lf 7394316839) (lf 7394316839)) (node (lf 5912387943877872648) (lf 15349993995324) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32825933) (lf 8600949602963476) (lf 32825933) (lf 32825933))) (node (node (lf 11278859) (lf 21915258896) (lf 11278859) (lf 11278859)) (node (lf 12942929384612) (lf 34138553396) (lf 12942929384612) (lf 12942929384612)) (node (lf 15192072781) (lf 6696318960945160) (lf 15192072781) (lf 15192072781)) (node (lf 16807938613) (lf 9018903879504934) (lf 16807938613) (lf 16807938613))) (node (node (lf 21242383) (lf 37763088) (lf 21242383) (lf 21242383)) (node (lf 15719492147) (lf 15972884860936) (lf 15719492147) (lf 15719492147)) (node (lf 63059) (lf 6202638773266444) (lf 63059) (lf 63059)) (node (lf 17626208790716) (lf 8386823469955120) (lf 17626208790716) (lf 17626208790716))) (node (node (lf 78361) (lf 28476198940) (lf 78361) (lf 78361)) (node (lf 17205419922586) (lf 14523743364132) (lf 17205419922586) (lf 17205419922586)) (node (lf 120483) (lf 5992632319232014) (lf 120483) (lf 120483)) (lf 220447))) (node (node (node (lf 43324037) (lf 218465) (lf 43324037) (lf 43324037)) (node (lf 14103629321) (lf 26868748328) (lf 14103629321) (lf 14103629321)) (node (lf 54368971) (lf 16795923703876) (lf 54368971) (lf 54368971)) (node (lf 34288819947) (lf 6626366291203108) (lf 34288819947) (lf 34288819947))) (node (node (lf 4829408839209325572) (lf 33855407644) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 6319525391) (lf 33875359816) (lf 6319525391) (lf 6319525391)) (node (lf 6128138514200037396) (lf 8596412506852360) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021427893) (lf 12941562771494) (lf 34021427893) (lf 34021427893))) (node (node (lf 12114126772360) (lf 24465402896) (lf 12114126772360) (lf 12114126772360)) (node (lf 49638053) (lf 14525347691532) (lf 49638053) (lf 49638053)) (node (lf 128715) (lf 5992769489751052) (lf 128715) (lf 128715)) (node (lf 9024756340341950) (lf 9020692196526130) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 79499) (lf 47212572) (lf 79499) (lf 79499)) (node (lf 33872505004) (lf 17614231354916) (lf 33872505004) (lf 33872505004)) (node (lf 64344805) (lf 13488097363982) (lf 64344805) (lf 64344805)) (lf 204075))) (node (node (node (lf 52236935) (lf 197999) (lf 52236935) (lf 52236935)) (node (lf 88621) (lf 33868019756) (lf 88621) (lf 88621)) (node (lf 27567687820) (lf 5779876012365832) (lf 27567687820) (lf 27567687820)) (node (lf 29679185) (lf 6626916047021092) (lf 29679185) (lf 29679185))) (node (node (lf 14041896524426) (lf 14044992935988) (lf 14041896524426) (lf 14041896524426)) (node (lf 15179472401) (lf 34146942036) (lf 15179472401) (lf 15179472401)) (node (lf 60999) (lf 6626912288924680) (lf 60999) (lf 60999)) (node (lf 131829) (lf 9023164487094310) (lf 131829) (lf 131829))) (node (node (lf 11416121877) (lf 10878088920088) (lf 11416121877) (lf 11416121877)) (node (lf 10915272581729302) (lf 15349713500174) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 66435797) (lf 8174475453420556) (lf 66435797) (lf 66435797)) (node (lf 199939) (lf 9023167439884348) (lf 199939) (lf 199939))) (node (node (lf 8141337) (lf 14595931543580) (lf 8141337) (lf 8141337)) (node (lf 100933) (lf 16797526452262) (lf 100933) (lf 100933)) (node (lf 62770855) (lf 6203876797598740) (lf 62770855) (lf 62770855)) (lf 211253)))) (node (node (node (node (lf 69253) (lf 206149) (lf 69253) (lf 69253)) (node (lf 5262036981152760836) (lf 24469072926) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 60658375) (lf 16795918460976) (lf 60658375) (lf 60658375)) (node (lf 120427) (lf 12251952079892) (lf 120427) (lf 120427))) (node (node (lf 27017941639) (lf 215421) (lf 27017941639) (lf 27017941639)) (node (lf 16013837) (lf 16521157978158) (lf 16013837) (lf 16013837)) (node (lf 13040393805) (lf 5780425768183816) (lf 13040393805) (lf 13040393805)) (node (lf 17624595026096) (lf 16789594480676) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 14175577117830) (lf 66668158) (lf 14175577117830) (lf 14175577117830)) (node (lf 10774258872239122) (lf 15346490689544) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 23374409) (lf 17610473250824) (lf 23374409) (lf 23374409)) (node (lf 129661) (lf 8176266186360874) (lf 129661) (lf 129661))) (node (node (lf 77335) (lf 8458013627158552) (lf 77335) (lf 77335)) (node (lf 49637019) (lf 15971277393940) (lf 49637019) (lf 49637019)) (node (lf 6381115388755739682) (lf 9020274779388940) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 202005))) (node (node (node (lf 3412485) (lf 212309) (lf 3412485) (lf 3412485)) (node (lf 5299825683971458054) (lf 47212584) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31329718981) (lf 16383604743228) (lf 31329718981) (lf 31329718981)) (node (lf 12815647715674156) (lf 6203878945082404) (lf 12815647715674156) (lf 12815647715674156))) (node (node (lf 44898955) (lf 13424765463576) (lf 44898955) (lf 44898955)) (node (lf 12942929381516) (lf 27696602166) (lf 12942929381516) (lf 12942929381516)) (node (lf 13040390673) (lf 8385168833792008) (lf 13040390673) (lf 13040390673)) (node (lf 6705727163172169780) (lf 8174891259944998) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 10876099081) (lf 10877015178256) (lf 10876099081) (lf 10876099081)) (node (lf 8201194005) (lf 17622152314888) (lf 8201194005) (lf 8201194005)) (node (lf 114397) (lf 9017388561344524) (lf 114397) (lf 114397)) (node (lf 17626207205564) (lf 13492660766768) (lf 17626207205564) (lf 17626207205564))) (node (node (lf 40185493) (lf 34124353564) (lf 40185493) (lf 40185493)) (node (lf 8201198109) (lf 14525353983012) (lf 8201198109) (lf 8201198109)) (node (lf 8530729332999330) (lf 9018488341415950) (lf 8530729332999330) (lf 8530729332999330)) (lf 204069))) (node (node (node (lf 51714693) (lf 209251) (lf 51714693) (lf 51714693)) (node (lf 14105727497) (lf 12392604916780) (lf 14105727497) (lf 14105727497)) (node (lf 54367883) (lf 32804497488) (lf 54367883) (lf 54367883)) (node (lf 34288819919) (lf 8174478674646052) (lf 34288819919) (lf 34288819919))) (node (node (lf 4830535840238408708) (lf 17587240) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14910510607) (lf 53526604) (lf 14910510607) (lf 14910510607)) (node (lf 29181184661) (lf 6696731277808648) (lf 29181184661) (lf 29181184661)) (node (lf 126707) (lf 9020140830095398) (lf 126707) (lf 126707))) (node (node (lf 23660403848) (lf 28491950096) (lf 23660403848) (lf 23660403848)) (node (lf 64318117) (lf 15971275296780) (lf 64318117) (lf 64318117)) (node (lf 113245) (lf 6696456936770572) (lf 113245) (lf 113245)) (node (lf 131713) (lf 9023578414570546) (lf 131713) (lf 131713))) (node (node (lf 8194894349) (lf 24452819996) (lf 8194894349) (lf 8194894349)) (node (lf 17062194719) (lf 15348109172774) (lf 17062194719) (lf 17062194719)) (node (lf 64342693) (lf 8389842563551246) (lf 64342693) (lf 64342693)) (lf 216367))) (node (node (node (lf 43855495) (lf 209263) (lf 43855495) (lf 43855495)) (node (lf 12868139) (lf 47212590) (lf 12868139) (lf 12868139)) (node (lf 10892381711) (lf 6624300948789256) (lf 10892381711) (lf 10892381711)) (node (lf 33874537) (lf 9019453366887460) (lf 33874537) (lf 33874537))) (node (node (lf 6312697355) (lf 52528712) (lf 6312697355) (lf 6312697355)) (node (lf 15179469329) (lf 33885845616) (lf 15179469329) (lf 15179469329)) (node (lf 111315) (lf 6697968228399112) (lf 111315) (lf 111315)) (node (lf 67490521) (lf 6274935689863210) (lf 67490521) (lf 67490521))) (node (node (lf 4974933052512019460) (lf 20426280984) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 64843443) (lf 15972886433806) (lf 64843443) (lf 64843443)) (node (lf 48719) (lf 6626775386841100) (lf 48719) (lf 48719)) (node (lf 207763) (lf 8176268870715454) (lf 207763) (lf 207763))) (node (node (lf 25443857) (lf 16520352668700) (lf 25443857) (lf 25443857)) (node (lf 5840189336935760900) (lf 14523744937002) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 119401) (lf 11427318352916) (lf 119401) (lf 119401)) (lf 213303)))) (node (node (node (node (lf 99973) (lf 211277) (lf 99973) (lf 99973)) (node (lf 5263726381305709572) (lf 27690310686) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 60657287) (lf 15349722937394) (lf 60657287) (lf 60657287)) (node (lf 65920747) (lf 8175713477752852) (lf 65920747) (lf 65920747))) (node (node (lf 27017945737) (lf 213375) (lf 27017945737) (lf 27017945737)) (node (lf 25412589221) (lf 17488603052078) (lf 25412589221) (lf 25412589221)) (node (lf 15187877449) (lf 6906325683415048) (lf 15187877449) (lf 15187877449)) (node (lf 64349875) (lf 9023164218658852) (lf 64349875) (lf 64349875))) (node (node (lf 74257) (lf 28505325652) (lf 74257) (lf 74257)) (node (lf 63793843) (lf 15348101308424) (lf 63793843) (lf 63793843)) (node (lf 23368217) (lf 9023985094289416) (lf 23368217) (lf 23368217)) (node (lf 32827965) (lf 9023165023965226) (lf 32827965) (lf 32827965))) (node (node (lf 41759383) (lf 21218475036) (lf 41759383) (lf 41759383)) (node (lf 50161307) (lf 17620544847892) (lf 50161307) (lf 50161307)) (node (lf 117443) (lf 15961736388620) (lf 117443) (lf 117443)) (lf 211229))) (node (node (node (lf 5511685) (lf 221525) (lf 5511685) (lf 5511685)) (node (lf 30913938566) (lf 54041640) (lf 30913938566) (lf 30913938566)) (node (lf 15971962424516) (lf 17620555333692) (lf 15971962424516) (lf 15971962424516)) (node (lf 122479) (lf 6907566392101924) (lf 122479) (lf 122479))) (node (node (lf 44906123) (lf 51138588) (lf 44906123) (lf 44906123)) (node (lf 14911036971) (lf 33870641206) (lf 14911036971) (lf 14911036971)) (node (lf 43603) (lf 6203875186985992) (lf 43603) (lf 43603)) (node (lf 64349877) (lf 6626916315456550) (lf 64349877) (lf 64349877))) (node (node (lf 12853769) (lf 19352539152) (lf 12853769) (lf 12853769)) (node (lf 10840916898629652) (lf 15346491738124) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 113307) (lf 6274107029604364) (lf 113307) (lf 113307)) (node (lf 6886012574028577854) (lf 16378886660144) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 56963733) (lf 16515789248540) (lf 56963733) (lf 56963733)) (node (lf 21723555584028) (lf 15971281588260) (lf 21723555584028) (lf 21723555584028)) (node (lf 27576901) (lf 9018900658279438) (lf 27576901) (lf 27576901)) (lf 200999))) (node (node (node (lf 6907426824589445) (lf 207209) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10488109895271434) (lf 8878854390179884) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 10891856397) (lf 16386432490600) (lf 10891856397) (lf 10891856397)) (node (lf 17487022118118) (lf 6274934884556836) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 27560057483) (lf 51206188) (lf 27560057483) (lf 27560057483)) (node (lf 14914706959) (lf 28508203086) (lf 14914706959) (lf 14914706959)) (node (lf 7755433910044820) (lf 8385581150655496) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973427) (lf 8176265649489958) (lf 66973427) (lf 66973427))) (node (node (lf 39660179) (lf 34129116176) (lf 39660179) (lf 39660179)) (node (lf 32930876053) (lf 17622153363468) (lf 32930876053) (lf 32930876053)) (node (lf 25475613) (lf 8596413043723276) (lf 25475613) (lf 25475613)) (node (lf 17346912865) (lf 13494271379516) (lf 17346912865) (lf 17346912865))) (node (node (lf 5155429569463331854) (lf 55617564) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 66944695) (lf 15349988228134) (lf 66944695) (lf 66944695)) (node (lf 27577895) (lf 6274108103346196) (lf 27577895) (lf 27577895)) (lf 201009))) (node (node (node (lf 5509489161) (lf 219505) (lf 5509489161) (lf 5509489161)) (node (lf 8199099917) (lf 52465710) (lf 8199099917) (lf 8199099917)) (node (lf 6020685853485732878) (lf 8594625800443912) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33874481) (lf 8175715625236516) (lf 33874481) (lf 33874481))) (node (node (lf 10615537167) (lf 54101582) (lf 10615537167) (lf 10615537167)) (node (lf 10703752285149200) (lf 16520084242508) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 111255) (lf 8386818101245960) (lf 111255) (lf 111255)) (node (lf 17625267687640) (lf 12117465915434) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 28628560531) (lf 39869464) (lf 28628560531) (lf 28628560531)) (node (lf 64843431) (lf 16797520160782) (lf 64843431) (lf 64843431)) (node (lf 130783) (lf 8597100238495756) (lf 130783) (lf 130783)) (node (lf 201993) (lf 9023992342046782) (lf 201993) (lf 201993))) (node (node (lf 25440785) (lf 33855422492) (lf 25440785) (lf 25440785)) (node (lf 30791799493) (lf 14526160865322) (lf 30791799493) (lf 30791799493)) (node (lf 12674084653025320) (lf 9018626585676820) (lf 12674084653025320) (lf 12674084653025320)) (lf 220471)))) (node (node (node (node (lf 99975) (lf 213327) (lf 99975) (lf 99975)) (node (lf 15691169481860) (lf 33864349726) (lf 15691169481860) (lf 15691169481860)) (node (lf 10890807817) (lf 16795918985266) (lf 10890807817) (lf 10890807817)) (node (lf 61707947) (lf 9020688169994260) (lf 61707947) (lf 61707947))) (node (node (lf 13764334260870) (lf 221567) (lf 13764334260870) (lf 13764334260870)) (node (lf 23801973389) (lf 28501387316) (lf 23801973389) (lf 23801973389)) (node (lf 15187877393) (lf 5992631513925640) (lf 15187877393) (lf 15187877393)) (node (lf 125557) (lf 6274522836128806) (lf 125557) (lf 125557))) (node (node (lf 10876100109) (lf 8876926486720528) (lf 10876100109) (lf 10876100109)) (node (lf 8527149196461202) (lf 14526151952392) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111305) (lf 8172551308057612) (lf 111305) (lf 111305)) (node (lf 34560404157) (lf 9019454977500208) (lf 34560404157) (lf 34560404157))) (node (node (lf 48049811) (lf 12079132) (lf 48049811) (lf 48049811)) (node (lf 65889963) (lf 14522669618212) (lf 65889963) (lf 65889963)) (node (lf 118467) (lf 8600948529221644) (lf 118467) (lf 118467)) (lf 210207))) (node (node (node (lf 18098693) (lf 211297) (lf 18098693) (lf 18098693)) (node (lf 5513169417) (lf 66123816) (lf 5513169417) (lf 5513169417)) (node (lf 15971962424456) (lf 17622166470718) (lf 15971962424456) (lf 15971962424456)) (node (lf 17074802223) (lf 8596416264948772) (lf 17074802223) (lf 17074802223))) (node (node (lf 6047408653) (lf 99868) (lf 6047408653) (lf 6047408653)) (node (lf 8468585999) (lf 27701320776) (lf 8468585999) (lf 8468585999)) (node (lf 108179) (lf 6907562634005512) (lf 108179) (lf 108179)) (node (lf 66448053) (lf 8597241167111206) (lf 66448053) (lf 66448053))) (node (node (lf 19499129481) (lf 37772304) (lf 19499129481) (lf 19499129481)) (node (lf 47539861) (lf 15348102357004) (lf 47539861) (lf 47539861)) (node (lf 114331) (lf 8174063136557068) (lf 114331) (lf 114331)) (node (lf 34560931567) (lf 9023990462998576) (lf 34560931567) (lf 34560931567))) (node (node (lf 41760403) (lf 25189404) (lf 41760403) (lf 41760403)) (node (lf 49638061) (lf 16795915315236) (lf 49638061) (lf 49638061)) (node (lf 51749) (lf 12938341545998) (lf 51749) (lf 51749)) (lf 216361))) (node (node (node (lf 10231303) (lf 203117) (lf 10231303) (lf 10231303)) (node (lf 45438603) (lf 27693980716) (lf 45438603) (lf 45438603)) (node (lf 27567950477) (lf 17624185241710) (lf 27567950477) (lf 27567950477)) (node (lf 17486886587598) (lf 12116660609060) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27560057477) (lf 26894700590) (lf 27560057477) (lf 27560057477)) (node (lf 6589012521) (lf 34145369166) (lf 6589012521) (lf 6589012521)) (node (lf 45639) (lf 12112902512648) (lf 45639) (lf 45639)) (node (lf 126709) (lf 16789862916134) (lf 126709) (lf 126709))) (node (node (lf 7400970914441363) (lf 20411594776) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8470154775) (lf 15346760698894) (lf 8470154775) (lf 8470154775)) (node (lf 32815693) (lf 6626363069977612) (lf 32815693) (lf 32815693)) (node (lf 67500785) (lf 16380497272892) (lf 67500785) (lf 67500785))) (node (node (lf 15281266963606) (lf 66649116) (lf 15281266963606) (lf 15281266963606)) (node (lf 35395) (lf 15972892725286) (lf 35395) (lf 35395)) (node (lf 61198023) (lf 11289879398420) (lf 61198023) (lf 61198023)) (lf 197939))) (node (node (node (lf 4757210232804084740) (lf 207221) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6588484109) (lf 49198) (lf 6588484109) (lf 6588484109)) (node (lf 32132404879) (lf 5991119685426184) (lf 32132404879) (lf 32132404879)) (node (lf 34557255401) (lf 6909215659555876) (lf 34557255401) (lf 34557255401))) (node (node (lf 27821153931) (lf 83552) (lf 27821153931) (lf 27821153931)) (node (lf 63005356) (lf 17344989544526) (lf 63005356) (lf 63005356)) (node (lf 114375) (lf 13074975194120) (lf 114375) (lf 114375)) (node (lf 66451187) (lf 6697972791801898) (lf 66451187) (lf 66451187))) (node (node (lf 28635902613) (lf 27688737816) (lf 28635902613) (lf 28635902613)) (node (lf 93849) (lf 14522128550932) (lf 93849) (lf 93849)) (node (lf 33866321) (lf 6697968765270028) (lf 33866321) (lf 33866321)) (node (lf 199949) (lf 9023993147353156) (lf 199949) (lf 199949))) (node (node (lf 26147) (lf 41439262) (lf 26147) (lf 26147)) (node (lf 8036632798268098) (lf 16795916888106) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 63296231) (lf 6274932737073172) (lf 63296231) (lf 63296231)) (lf 208189))))) (node (node (node (node (node (lf 9735) (lf 200005) (lf 9735) (lf 9735)) (node (lf 84517) (lf 17338547067934) (lf 84517) (lf 84517)) (node (lf 101959) (lf 14526162438192) (lf 101959) (lf 101959)) (node (lf 61197001) (lf 8597101312237588) (lf 61197001) (lf 61197001))) (node (node (lf 4758337233298133508) (lf 211325) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8199096845) (lf 14596199980078) (lf 8199096845) (lf 8199096845)) (node (lf 16385086164110) (lf 9776440286216) (lf 16385086164110) (lf 16385086164110)) (node (lf 17624595026096) (lf 9020690317477924) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 27824823943) (lf 66143868) (lf 27824823943) (lf 27824823943)) (node (lf 91699) (lf 14518904167432) (lf 91699) (lf 91699)) (node (lf 126615) (lf 15961199517704) (lf 126615) (lf 126615)) (node (lf 130811) (lf 9020141366966314) (lf 130811) (lf 130811))) (node (node (lf 7471476828873860) (lf 34131213336) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 50166427) (lf 14525081352212) (lf 50166427) (lf 50166427)) (node (lf 54887) (lf 8597924872222732) (lf 54887) (lf 54887)) (node (lf 206095) (lf 9023585662327912) (lf 206095) (lf 206095)))) (node (node (node (lf 99987) (lf 203089) (lf 99987) (lf 99987)) (node (lf 5298136284355380230) (lf 23592) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 31325523653) (lf 14526165583932) (lf 31325523653) (lf 31325523653)) (node (lf 32825901) (lf 9023162071175188) (lf 32825901) (lf 32825901))) (node (node (lf 11279883) (lf 42803216) (lf 11279883) (lf 11279883)) (node (lf 12117892221068) (lf 7473129837336628) (lf 12117892221068) (lf 12117892221068)) (node (lf 13040392721) (lf 6907425195051016) (lf 13040392721) (lf 13040392721)) (node (lf 16807930421) (lf 6274935152992294) (lf 16807930421) (lf 16807930421))) (node (node (lf 10884489743) (lf 14038120544272) (lf 10884489743) (lf 10884489743)) (node (lf 7126927893) (lf 16383591111688) (lf 7126927893) (lf 7126927893)) (node (lf 63051) (lf 6624851241478156) (lf 63051) (lf 63051)) (node (lf 9024618900863164) (lf 8597929704060976) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 6564361) (lf 25186332) (lf 6564361) (lf 6564361)) (node (lf 17205148865690) (lf 15348377084964) (lf 17205148865690) (lf 17205148865690)) (node (lf 124611) (lf 6625951021549582) (lf 124611) (lf 124611)) (lf 198949))) (node (node (node (lf 51712645) (lf 220075) (lf 51712645) (lf 51712645)) (node (lf 6587435529) (lf 17481623703592) (lf 6587435529) (lf 6587435529)) (node (lf 61709003) (lf 17620557430852) (lf 61709003) (lf 61709003)) (node (lf 32409245391) (lf 6696735035905060) (lf 32409245391) (lf 32409245391))) (node (node (lf 4830534739116168196) (lf 33874049052) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14910510631) (lf 34143796296) (lf 14910510631) (lf 14910510631)) (node (lf 6128983214411523092) (lf 9018624975064072) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34021419701) (lf 8175715893671974) (lf 34021419701) (lf 34021419701))) (node (node (lf 19498866824) (lf 26881331216) (lf 19498866824) (lf 19498866824)) (node (lf 49638037) (lf 15349981412364) (lf 49638037) (lf 49638037)) (node (lf 104091) (lf 6203875723856908) (lf 104091) (lf 104091)) (node (lf 9024756338244798) (lf 16791473528882) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 7612941) (lf 14042952394780) (lf 7612941) (lf 7612941)) (node (lf 97855) (lf 17622159654948) (lf 97855) (lf 97855)) (node (lf 61196997) (lf 8387368662370318) (lf 61196997) (lf 61196997)) (lf 207147))) (node (node (node (lf 39657095) (lf 201071) (lf 39657095) (lf 39657095)) (node (lf 6588487205) (lf 34136456236) (lf 6588487205) (lf 6588487205)) (node (lf 29581743244) (lf 5850244757067784) (lf 29581743244) (lf 29581743244)) (node (lf 29679153) (lf 12254099563556) (lf 29679153) (lf 29679153))) (node (node (lf 14041895736452) (lf 47793718) (lf 14041895736452) (lf 14041895736452)) (node (lf 6588486161) (lf 62972000) (lf 6588486161) (lf 6588486161)) (node (lf 36375) (lf 12250341467144) (lf 36375) (lf 36375)) (node (lf 64344793) (lf 8601364335746086) (lf 64344793) (lf 64344793))) (node (node (lf 11422413333) (lf 21246262296) (lf 11422413333) (lf 11422413333)) (node (lf 50163379) (lf 15349981936654) (lf 50163379) (lf 50163379)) (node (lf 66435789) (lf 8596687921632268) (lf 66435789) (lf 66435789)) (node (lf 201987) (lf 9023579756747836) (lf 201987) (lf 201987))) (node (node (lf 8141329) (lf 17344721098780) (lf 8141329) (lf 8141329)) (node (lf 11428729413) (lf 17620549566502) (lf 11428729413) (lf 11428729413)) (node (lf 64868007) (lf 6274245542300692) (lf 64868007) (lf 64868007)) (lf 219445)))) (node (node (node (node (lf 71301) (lf 209221) (lf 71301) (lf 71301)) (node (lf 5263726381306497570) (lf 7190140077239326) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 52792967) (lf 17620552187952) (lf 52792967) (lf 52792967)) (node (lf 56939) (lf 8597238751192084) (lf 56939) (lf 56939))) (node (node (lf 20573393541) (lf 219517) (lf 20573393541) (lf 20573393541)) (node (lf 23801976485) (lf 17483234322478) (lf 23801976485) (lf 23801976485)) (node (lf 15187877453) (lf 5850794512885768) (lf 15187877453) (lf 15187877453)) (node (lf 34423034032) (lf 17614231347236) (lf 34423034032) (lf 34423034032))) (node (node (lf 14177456430730) (lf 66684542) (lf 14177456430730) (lf 14177456430730)) (node (lf 48065203) (lf 14522125405192) (lf 48065203) (lf 48065203)) (node (lf 23374361) (lf 8389841758244872) (lf 23374361) (lf 23374361)) (node (lf 33880699) (lf 15965762920490) (lf 33880699) (lf 33880699))) (node (node (lf 14430743) (lf 7473126079240216) (lf 14430743) (lf 14430743)) (node (lf 65895091) (lf 16383594257428) (lf 65895091) (lf 65895091)) (node (lf 118501) (lf 13487828928524) (lf 118501) (lf 118501)) (lf 205077))) (node (node (node (lf 5509637) (lf 214357) (lf 5509637) (lf 5509637)) (node (lf 5299825684776764422) (lf 47737896) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 29178038921) (lf 16385215355964) (lf 29178038921) (lf 29178038921)) (node (lf 12814822275061804) (lf 6274247689784356) (lf 12814822275061804) (lf 12814822275061804))) (node (node (lf 53287563) (lf 42807320) (lf 53287563) (lf 53287563)) (node (lf 6589011495) (lf 28501911606) (lf 6589011495) (lf 6589011495)) (node (lf 15187874321) (lf 8596275067897864) (lf 15187874321) (lf 15187874321)) (node (lf 13097123361892404) (lf 8385997494050854) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 12853773) (lf 21244165136) (lf 12853773) (lf 12853773)) (node (lf 15719492133) (lf 15343538936844) (lf 15719492133) (lf 15719492133)) (node (lf 113363) (lf 5851894561392652) (lf 113363) (lf 113363)) (node (lf 130687) (lf 8176266991667248) (lf 130687) (lf 130687))) (node (node (lf 40185481) (lf 23097530396) (lf 40185481) (lf 40185481)) (node (lf 16793233965) (lf 15349987703844) (lf 16793233965) (lf 16793233965)) (node (lf 117349) (lf 6626088460504078) (lf 117349) (lf 117349)) (lf 207141))) (node (node (node (lf 43330181) (lf 199017) (lf 43330181) (lf 43330181)) (node (lf 10417878186084360) (lf 45112364) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 8247326714725514) (lf 34415116368) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288293583) (lf 8385584908751908) (lf 34288293583) (lf 34288293583))) (node (node (lf 4830535840239196676) (lf 99880) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 8468057615) (lf 32265789516) (lf 8468057615) (lf 8468057615)) (node (lf 29718055573) (lf 6907837511914504) (lf 29718055573) (lf 29718055573)) (node (lf 130807) (lf 8175853332626470) (lf 130807) (lf 130807))) (node (node (lf 23660402824) (lf 37797904) (lf 23660402824) (lf 23660402824)) (node (lf 64318101) (lf 15972885909516) (lf 64318101) (lf 64318101)) (node (lf 25475669) (lf 11426244611084) (lf 25475669) (lf 25475669)) (node (lf 17347443313) (lf 9023990731434034) (lf 17347443313) (lf 17347443313))) (node (node (lf 5119330265992800268) (lf 52465692) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062190623) (lf 14523743888422) (lf 17062190623) (lf 17062190623)) (node (lf 60132005) (lf 5851895635134484) (lf 60132005) (lf 60132005)) (lf 219439))) (node (node (node (lf 52252295) (lf 211313) (lf 52252295) (lf 52252295)) (node (lf 8199099941) (lf 17341499861038) (lf 8199099941) (lf 8199099941)) (node (lf 14919441935) (lf 6905775927597064) (lf 14919441935) (lf 14919441935)) (node (lf 29676113) (lf 6697971986495524) (lf 29676113) (lf 29676113))) (node (node (lf 6316368399) (lf 53560908) (lf 6316368399) (lf 6316368399)) (node (lf 10699422554935312) (lf 34154282096) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 114393) (lf 6909074462504968) (lf 114393) (lf 114393)) (node (lf 131817) (lf 6626779413372970) (lf 131817) (lf 131817))) (node (node (lf 4974933053048890372) (lf 16513104891928) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 50163367) (lf 16383592684558) (lf 50163367) (lf 50163367)) (node (lf 65119) (lf 6908250365648908) (lf 65119) (lf 65119)) (node (lf 209815) (lf 9020693807138878) (lf 209815) (lf 209815))) (node (node (lf 7614993) (lf 17482429013020) (lf 7614993) (lf 7614993)) (node (lf 28642218693) (lf 14525087119402) (lf 28642218693) (lf 28642218693)) (node (lf 15194181161) (lf 8174201649253396) (lf 15194181161) (lf 15194181161)) (lf 214327)))) (node (node (node (node (lf 71303) (lf 212301) (lf 71303) (lf 71303)) (node (lf 24338844293) (lf 28495620126) (lf 24338844293) (lf 24338844293)) (node (lf 8106588688450694) (lf 14526162962482) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772939) (lf 8597925945964564) (lf 62772939) (lf 62772939))) (node (node (lf 10464723799172) (lf 215423) (lf 10464723799172) (lf 10464723799172)) (node (lf 23264578189) (lf 24474840116) (lf 23264578189) (lf 23264578189)) (node (lf 10892382737) (lf 10188757149704) (lf 10892382737) (lf 10892382737)) (node (lf 64874163) (lf 9023576535522340) (lf 64874163) (lf 64874163))) (node (node (lf 2285640201) (lf 33874049120) (lf 2285640201) (lf 2285640201)) (node (lf 48064147) (lf 14523736024072) (lf 48064147) (lf 48064147)) (node (lf 56994505) (lf 5780013988191244) (lf 56994505) (lf 56994505)) (node (lf 6849983639570135100) (lf 9023989657692202) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 40185479) (lf 41434140) (lf 40185479) (lf 40185479)) (node (lf 50157211) (lf 17622155460628) (lf 50157211) (lf 50157211)) (node (lf 117411) (lf 16374054821900) (lf 117411) (lf 117411)) (lf 212253))) (node (node (node (lf 9705989) (lf 210263) (lf 9705989) (lf 9705989)) (node (lf 15829951136902) (lf 55617576) (lf 15829951136902) (lf 15829951136902)) (node (lf 14870436743304) (lf 17622165946428) (lf 14870436743304) (lf 14870436743304)) (node (lf 17075330639) (lf 11429465836580) (lf 17075330639) (lf 17075330639))) (node (node (lf 53302923) (lf 17948) (lf 53302923) (lf 53302923)) (node (lf 8468586023) (lf 34139077686) (lf 8468586023) (lf 8468586023)) (node (lf 109267) (lf 6274243931687944) (lf 109267) (lf 109267)) (node (lf 34021435061) (lf 6908391294264358) (lf 34021435061) (lf 34021435061))) (node (node (lf 21242377) (lf 17336668016656) (lf 21242377) (lf 21242377)) (node (lf 10844766129637396) (lf 14522126453772) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 114387) (lf 6625950753114124) (lf 114387) (lf 114387)) (node (lf 6886012574026480702) (lf 17615841959984) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 56963721) (lf 23580) (lf 56963721) (lf 56963721)) (node (lf 21732013664300) (lf 15972892200996) (lf 21732013664300) (lf 21732013664300)) (node (lf 27576869) (lf 6626775655276558) (lf 27576869) (lf 27576869)) (lf 202023))) (node (node (node (lf 69127) (lf 209257) (lf 69127) (lf 69127)) (node (lf 10492233332577826) (lf 24472742956) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 21273101) (lf 16798746208360) (lf 21273101) (lf 21273101)) (node (lf 16524813913294) (lf 6626778608066596) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 23257750149) (lf 26220194862) (lf 23257750149) (lf 23257750149)) (node (lf 5444222897855679502) (lf 54050894) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8600134121530516) (lf 6626774849970184) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64874167) (lf 8598478117701670) (lf 64874167) (lf 64874167))) (node (node (lf 40708755) (lf 7191375148781584) (lf 40708755) (lf 40708755)) (node (lf 8597930391455892) (lf 14519711049742) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 24422989) (lf 9018625511934988) (lf 24422989) (lf 24422989)) (node (lf 67501821) (lf 8176268602279996) (lf 67501821) (lf 67501821))) (node (node (lf 21381328527) (lf 49180) (lf 21381328527) (lf 21381328527)) (node (lf 66944671) (lf 14526159816742) (lf 66944671) (lf 66944671)) (node (lf 29150759) (lf 6625951826855956) (lf 29150759) (lf 29150759)) (lf 203057))) (node (node (node (lf 9804456457) (lf 199029) (lf 9804456457) (lf 9804456457)) (node (lf 16013867) (lf 53516334) (lf 16013867) (lf 16013867)) (node (lf 6020685853485730830) (lf 9016838268655624) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29663793) (lf 8386821859342372) (lf 29663793) (lf 29663793))) (node (node (lf 4865508142411944966) (lf 55658068) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 10703752284622864) (lf 17344721109068) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 108231) (lf 8597924335351816) (lf 108231) (lf 108231)) (node (lf 128635) (lf 8597104265027626) (lf 128635) (lf 128635))) (node (node (lf 28635900563) (lf 24467500056) (lf 28635900563) (lf 28635900563)) (node (lf 25683650215) (lf 17622153887758) (lf 25683650215) (lf 25683650215)) (node (lf 114335) (lf 9019312706707468) (lf 114335) (lf 114335)) (node (lf 206089) (lf 17618526314564) (lf 206089) (lf 206089))) (node (node (lf 18979) (lf 34124382236) (lf 18979) (lf 18979)) (node (lf 28641168005) (lf 28364546090) (lf 28641168005) (lf 28641168005)) (node (lf 6489131342348980264) (lf 6204151675507732) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 198973)))) (node (node (node (node (lf 75403) (lf 215375) (lf 75403) (lf 75403)) (node (lf 15692243223684) (lf 34132786206) (lf 15692243223684) (lf 15692243223684)) (node (lf 14112033289) (lf 16797529598002) (lf 14112033289) (lf 14112033289)) (node (lf 17211874710698) (lf 16787446997012) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 13764334260868) (lf 13420736819216) (lf 13764334260868) (lf 13764334260868)) (node (lf 25413638797) (lf 47235124) (lf 25413638797) (lf 25413638797)) (node (lf 13040392777) (lf 6203737748031496) (lf 13040392777) (lf 13040392777)) (node (lf 16807945813) (lf 6626366559638566) (lf 16807945813) (lf 16807945813))) (node (node (lf 6581132809) (lf 8947295231422480) (lf 6581132809) (lf 6581132809)) (node (lf 92725) (lf 28355633160) (lf 92725) (lf 92725)) (node (lf 56988313) (lf 5780426305054732) (lf 56988313) (lf 56988313)) (node (lf 34560391869) (lf 6909079831214128) (lf 34560391869) (lf 34560391869))) (node (node (lf 41758343) (lf 20508) (lf 41758343) (lf 41758343)) (node (lf 13081980261530) (lf 15347303339044) (lf 13081980261530) (lf 13081980261530)) (node (lf 118435) (lf 9023160997433356) (lf 118435) (lf 118435)) (lf 213279))) (node (node (node (lf 18106885) (lf 213345) (lf 18106885) (lf 18106885)) (node (lf 14103629349) (lf 66649128) (lf 14103629349) (lf 14103629349)) (node (lf 15971962423432) (lf 28371361860) (lf 15971962423432) (lf 15971962423432)) (node (lf 17074789935) (lf 9018628733160484) (lf 17074789935) (lf 17074789935))) (node (node (lf 10342375949) (lf 28496930844) (lf 10342375949) (lf 10342375949)) (node (lf 14914708015) (lf 28506630216) (lf 14914708015) (lf 14914708015)) (node (lf 109141) (lf 11425707740168) (lf 109141) (lf 109141)) (node (lf 64342741) (lf 9019453635322918) (lf 64342741) (lf 64342741))) (node (node (lf 23794622093) (lf 17474107497488) (lf 23794622093) (lf 23794622093)) (node (lf 64318131) (lf 14523737072652) (lf 64318131) (lf 64318131)) (node (lf 108235) (lf 8385169370662924) (lf 108235) (lf 108235)) (node (lf 34560925375) (lf 8597929972496434) (lf 34560925375) (lf 34560925375))) (node (node (lf 41760395) (lf 32241638428) (lf 41760395) (lf 41760395)) (node (lf 66419381) (lf 16797525927972) (lf 66419381) (lf 66419381)) (node (lf 30722629) (lf 8175712672446478) (lf 30722629) (lf 30722629)) (lf 197931))) (node (node (node (lf 37556871) (lf 204141) (lf 37556871) (lf 37556871)) (node (lf 61692587) (lf 28499290156) (lf 61692587) (lf 61692587)) (node (lf 29715958413) (lf 17624188387438) (lf 29715958413) (lf 29715958413)) (node (lf 123505) (lf 8174890991509540) (lf 123505) (lf 123505))) (node (node (lf 11839114384516) (lf 32263430190) (lf 11839114384516) (lf 11839114384516)) (node (lf 6589012497) (lf 55623764) (lf 6589012497) (lf 6589012497)) (node (lf 61017) (lf 8174887233413128) (lf 61017) (lf 61017)) (node (lf 131831) (lf 17614499782694) (lf 131831) (lf 131831))) (node (node (lf 76309) (lf 39860248) (lf 76309) (lf 76309)) (node (lf 10911423350197270) (lf 14522663851022) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 24418845) (lf 6696731814679564) (lf 24418845) (lf 24418845)) (node (lf 34560669936) (lf 17617452572732) (lf 34560669936) (lf 34560669936))) (node (node (lf 15281266963598) (lf 14045636759580) (lf 15281266963598) (lf 15281266963598)) (node (lf 101059) (lf 16383598976038) (lf 101059) (lf 101059)) (node (lf 61197991) (lf 8174064210298900) (lf 61197991) (lf 61197991)) (lf 199987))) (node (node (node (lf 4758336132710927364) (lf 203659) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 12868133) (lf 62971950) (lf 12868133) (lf 12868133)) (node (lf 32132402831) (lf 6202225919532040) (lf 32132402831) (lf 32132402831)) (node (lf 32409244337) (lf 8175853064191012) (lf 32409244337) (lf 32409244337))) (node (node (lf 21378702983) (lf 49219) (lf 21378702983) (lf 21378702983)) (node (lf 32258742416) (lf 8953351672225876) (lf 32258742416) (lf 32258742416)) (node (lf 126687) (lf 8175849306094600) (lf 126687) (lf 126687)) (node (lf 66451179) (lf 6909079025907754) (lf 66451179) (lf 66451179))) (node (node (lf 28635900549) (lf 28494047256) (lf 28635900549) (lf 28635900549)) (node (lf 92825) (lf 15346762271764) (lf 92825) (lf 92825)) (node (lf 6345578553394901072) (lf 6909074999375884) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 203021) (lf 16386402865232) (lf 203021) (lf 203021))) (node (node (lf 84643) (lf 21231587358) (lf 84643) (lf 84643)) (node (lf 7473132551373956) (lf 17620550615082) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 32407670473) (lf 6626776460582932) (lf 32407670473) (lf 32407670473)) (lf 197951))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32f8ce27cb9a0e2ec8b5a3668d363818ca9806cbb230554a71ee87da35690f740590d643d538f7fd90b53b6c68a3c19a163b18f1666ea00e6828b7e4e38b926838ce280598e223288b2529852a6688eda68060170ff80961508431680cc220fd814a22c9a014e3cf06685a00e6828b7e1ee83fe10d843e14a8542015809e6688eda638992e0fd814a30888b226084b21f68f7e44190093c1c3fe2e68f064e399e21a9852a10d600303484697fdd10a3ea538f3c19ffe14b8b9a0ff9ff66388ec6029842e0279a0a232992e22c839a4e35fff2e683fe7ff4f072e683fe3c19fff1a684353c1cb9a3c583fe3c185520259ff71a6843d3c1d9a23088f163c18eda0fd86a6150a00e6389a0a05288b22dd9a0368084b13b6d9a23c599ba7e285663b680d26434edb6688f1666e83fe7e2856a11a8bca6844ec73b68ec57edc0320c4544b23f8a113b7cede43153234418f653b6c3f6668863e3b683fe1329ff610c4edb3b6944a4c89a153b1c63e3c599ba0ff8ec61328432025850a63854533749a0d3b1c63e8039a0a1ee83fe3b69a162dc945251293226688ec610f8056025809e638992e05288b27ed9f953b1ceda685944a4c899a25148b7218fa00e6828f1666e83fe2c98b926838ce280498e215099e2192866238a99ce64b9f3e7c890b27ff8ec63dfa001804c14a22c9a0212d600f0ff80a62e7843d802cb721ee807222c87da3538c61512ceda685863e3c599ba0ff9faa10d84326828b1e2e4801a025809e68398e2232992e22c865651299ce1b48471514ceda685863e0ff8c1a30899a24c8843200784c54c8c63e3c599ba0ff852a14b99e2638864a19899ce64b809e10f8b262e48b9e7c89a0e68288ca1b486ce22c997e4c899f93b6c63e3c599ba0ff8b9a10d843e008802a0158096029809e6389a0a232992e22c8f063b68c1a3078c2268499a214a99e219199ce34a863a2d687261b48bb267e997e6839323121856e5144f0766e8ce233a9a0e3719a193b6cb7622c87ba18f8f160ff8c5e42e90c23b48eda4048f061f682d20b3819a05299a214a99e219199ce34a863a3748dca1be8d1e4c84f6f3b48f6d426cb1a3b79099801c7c203588fe2f1882d7e6df9a66860031329fb17ffd9a266e9f8a15886ee67e5ffb3d991063e95ff702598e23c5850a66e5fb330884ad3c5cf167ec4f834428f81235c3fe7fc843a2c78b222355ff3006801e11a8b3213146130a986117e4c58666885a21679f917fbdfba3fb5feb7ee8ef57f9c7be0298b9e2005fe31ef80a62e788057f7ca3226c5fbf3b68f217eed1063df4fbf4428fbd235c46a00b84c5232c8d629888c93c5c3fe14d853a14799e263899a27ee9fbe6828b9e3c5843d7f6c8922335fd700c881e0c38a3e21e4f177ef9a0a2e78536678853a638851e6689fba30884ca18f869664b8f1619d99cd7f4c19a7f3d0c27f2d0763c14f1701a839a1ef814a0fd82a612d8f7e3b18ef63c5819a0b788a225f88097efc53a638851e668814a30883f614d99e21328b7622c80727ef84b63df8ec63bd90b20668c620e68e2a64b86aa6855fc73bf9fc343f90117efc53a63888b22dd8536678851e6689fba0528c220fd84ca0ff843e2e69a1638a8c627ed90b17eec14a30883f61328056029809e682992e22c839a0668ef67edcec63df84b57ecc3fe7ea9a0a7ec8056025809e638992e7ed843618f86761a6868a6739a1667883fa0a98d26260839a0b79fae3c55fb7027992e02598e2015801e1ee83fe2c88b5e2e69a1622c89821f6900a3b18f7e13199a20fd8c2205284f212d5fb37ea9a0a0ff843210e863e1a586761a6868a2d7992e6739a1667882a626083fa3498e2a35690ee7ebcec63ee86197eac3fe0298b9e10e5fa742e9fa343f8f557e7cb7a01d84297e6c716678544b65f84865125f973bd900a06682d21f65f936439a120589f8f30c84c5680cc5e3df910642c4f3b0fd80ba1628455088d1263ce421f087802e08859b365499e2196992d666d99a6ef866273a599b197866670a590702d8baa11558ff05b8a9563ed8fe63e999a159990563ec57a15898f963fd9b263f859266459ab6809f8e645859266a5f8f16a859663e5a0366699061669a017e2d97e66e855e6685f87121847665559337e19932193995d7e1c65619499197d2cae67d25f83056852606f5f7f216884e284568f30c8cad5a2d68a5a38a1130dcc361315f7b2ba87b65d75f771d39f733858e122d65f6f7cd83c67dac37e014487f206881e11c487321f89e221c5f671ef89a22e588097d8cc2e30a8a957d7d07e2fdd1164164bf32fd8b022fc5f5b0df81717d5d05e4408f317d4c88622d4ee33b890457d3cae6205888a2415f4b205890d7d1ce0e3a35f433808e5532dc88a2304cb332d8b3232c474330e8a951cfc7422a4873d7cfcc223165f3b2e98c263215f370cd837a0f15f330e083b97cbda1233399b97cac1560578a957c9cb4a2c8809e1105f230ac86397c7c3ee1085f1b02481c1) (ReplayFast.packedGroup 6 0x2db8f2210a90763d7606b0d28701815c81a21e604f0ac801281399b2678992e65483ee7e78f5643f8ff28159a1638a83921dc60570ac801281399b265483ee64b9f9e3d590fe3fc99e23729a1a389876d813c01265482b264b8076189803210283ee58f96427e687161c199a267ea03a81586666859fb23e190fe3d584223748dd6683a04e819c47e65f605700499520fb842a3d391063df9fb180ec586118997d398c2b20248301320ccbe33f8d066849a1a2eb8c1e1688e62320600b0048512654445f16184ae12a8b0e002845d7e2cbb62d6540732f86051e8ccc280e476b207805118dc14a06645e31ee89821f5441f66e8012654841e11d997e1b4840a1249a0e2ef8465107d9ba17886d2102841e11886d210280126548032034863a643863e19c867e6789a161da8f4e3d5910643f8f7e3fc86366688566053a05518dc01265484f61c999fa15ea065107c6d2102963e5908b3618d8d2e34a862a11c9a1600680de03680d2284990e10799a21c587261cd9fae67e83c615e83a6501441f00499522e083ee15984ce05384aa3e190fe3d5841e199992e0da8301178d9ba65f85e27e2856e1c999f9178d97e66e840a00499520fb963e59085e24418f4e1da99e219c87a27e684220158002001807e01d806e682992e63887be0ac83020c4836a0d6899e8028b2634c8d2e7ca8a12014881e20088ba1c68a95802c40a00499520fb9f221ac871611399a23da8f8212a5f9b0048b7a65447a300484fe654476b102801265483ee1d584f61da9a1619f8d2a2de841e10899b2015807e7c882b268289a21be830d1dac3ee2e0865e10745e365f99ba178876a18f867a19c867e1e899e13ffc14608d81891e8c01265483ee66e84f664b80761068f5643f8ff26858f7e81945e33ff8f7e3d9801265483ee1aca00a1b3844e2e88b022c38bae67e80020029a127e6842212c8f52668910a30c8faa17887a232f8e5e32a5f9b0049f9a654476b65f99ba1028012654876a18e8d2a6859f9a00499522e08f7e0fba06a6688716678865e1078f5643f8ff2819606b3df8f6612b84aa2c3800a115606700499520fb9fb2816d9a21c599e238a876d1dacf7e66e82b28168012654876a7e6c4f61339f991dac012654992e01d83ee12b99a21c599e266c841a3d590fe3fc83921da605b00499520ac992e01d8f7e3d9997e66e83ee2c18b0e115800a81599a21c599e266c84f61098f523d5910a43f8faa3fc85e2310876d815c3ee13384a9802c01265483ee1ac86d265f8476114446f3d38012654806e0fb846e81554535149a1511bc46e65f90b24028f4e004995201b963e590863e3088b7a7c7847e683a05a6858652199a00a673992e68287be2e380a23708dde6868e2231888a22009f7e1b5a0630d68701816d97e00499523d3806e2de9f1e811c47e5145a0328b8a1111bcf4e004995201b963e59084026809a0e2efa046673a05a18f8dd2685866664b86d211b9f2203680de34b8de6284605f7df8c15816c01265483ee815cb7a10a60476809a0e3d38012654806e0fba05610a8b8281160576809a0e0049952194a0473749a15680c40242c8f4e3bd814a004995201b83ee2db9f1e10a849266e9a023308cbe6848bca181846608a86d206499ce22888b28119a09680cc2218f8402004995258f96423178c5a68088a2682a04667386d21c08a428139a161998e2264b9a1a7c8835a36f8b36284a053037846d813c6d21008d2a36e863a00c82b611ba04b2f48a11811c012654864e194992e6859f670289f657ebc63e100801265499e266c864219799ce68586d234a9f21429d0fe42951cb0e283860144efb4428ef943bce2a3184fbb3e18f6e3ce4ec33b08015177c2361774f1b63887be68288ca22c91c93c5c3861d14ecb3b280153c1cd2a6854edb3358be93b5d0fe42e4ec702583fe3b14ed31ee8b7e26087d93b1c68a11040130048f1666e850a14198e26788d5f1a2a015004cf066858eda6788d5e0158096029809e6389a0a64b8e2a0044e5b4418fb9004c39a3b18f1666e87762608ff23fd8ed23b58f1a3c082de004a029357cf066858eda6788e2a2dc8e5a64b8ec63c599ba0ff90ee2c48d266738676803843e6828b922609a0e3388c5a42e8ed243c8d5d43bcf066858eda6788e2a2dc8e5a64b8ec63c599ba0ff90ee6738676803843210f9a0a2e4898201e94a66838d5a22c8ce243c98e23b4852e42e9f3e66850ef396992e3b183fa18382a67eb90ed810ca8a2335f2f35682de43edfbe43e50ef3c19a163b699e238a8b72396992e3b190b243b8d5a25f898268287be2e7880a2289f2d80fcfc243f8f8580ecc1e2e9a037316a0332c690b24419091396ceda6788f066858ec63c583fe1a5843e2e49a0e38a8e5a3478eba5514e5b3c599ba338a031392ce4a2998e5980cc6963b1954180bc3961da602b0978189809c0d628460231ef8809807c0de2845f2f1ef8f066858eda6788e2a2dc8f1666e83fe58f8c623198c1a)) (q (ReplayFast.packedGroup 6 0x3fb877126bca3626b60cb44ca0c74399041830caee1eb9f310bec2fa26b60bf28889562bf60bb0819f4d82dc9762a560b32ef8c1582bdf2a014609f39a892682760ab3018b5a37f8e45829cb9210d60a32b289ad3d2d0063d2609f8028afd826c65e73660974408fdd824cda23668b5943cd0fe43c608f3268901822ce0a3818b59821c9763818d357f7c96e7f760831669e4981fcaea38387ae3a5607b081890581bc96e2b189ad816c96e26b49a71f789a5422c96e269413f423908904ec13a006813d66ccc0666c4d6b35a8d822d660473ad8d9e2ba8d6235c8df68116053187873d812c61e1d160473a1a03b3228c922d660270df81f60ed4feb4018fe9802d07a7fdd1264485fd73809faf2b38e517e6cade365879a39a5f932058879444d116444511b446905e26350234169116408505f440905d7e3c7a60d09f313c9d05a4458f25682cbb23a159b33678aea2fe8b5a3828c8a3a1597f3588d722d64f474238f453cbd1163cb564337c8e2d537c32a7cc442301f842152acac61f789a9526c15a7e354531a28431431cc3232a501b3838ff736d8e893dfcb662fa4bd31008bd2814441f1008f7e1ba8a122f4841d3dfc4021198f67368a0493d5cb4a2cc80c611a4f1b02481cd3c1c15a06f4d230249f2a06f4c833968f4d267c27e06f41d37fd8f51072c1ca00781d1202ca3a284473b0ac83011cacc26166814e12c471f2efa00118bd0d63fd446f0f992bd116c14e16284b1114c40a1bb8465107c0de11a42df05884c5003c46e678872a1b4997e1b399fa18b863218786b2107840a00499521c785121ce99a200499b264b99e22028f4e3d5910643f8f663fc800e68582de7e494990b7c5266388e2a0e68771003d92e00499520fb8dd2683847e2ea84521169f9202b800e14984ba6388f1a014839a02a87722e58e1a0b7480b004995264b807666c83ee202473b004995264b807666c99e20fb84de1ce91063d3880b10a9fae2e094511cecf663df845d1c7c46e678872a1b4997e1b399fa18b861e1ac801265483ee1448d223d391063d98f7e1c7845e63899a21ce880a2679a0a23288b252d499f3c899e2004995214489a22679a16395865e38a94a9202c012654840a1ca861e1b586ce18b86d265f846e3488f4e4418f661c798e201b83ee1ac99e21448f7e67e845e6688f5e41d901a2de86da58f964212e8f06167990e202897e3189a0a1ef80a2266a026014480b00499520fb872a1ac846e67885123488f4e4418f7e1b4997e1b399fa3d9845e66884ba102841e187862e1c798e23d590fe3bf90ba432839632088a222c9a0a1ef80a220287fe0148b8e7f54c83004995201b83ee066819e002822a431845a11f86063209a0d431c0126548b7a2c394063174f0700499520fb872a1ac846e67885123488f4e4418f7e1b4997e1b399fa3d9845e668873a187862e1c798e23d790764068f063c89a0a23288b253b4f2302883113c1c012654806e2de99e225f8c6268289a22679a16395865e38a94dd348c46e678801265485122de872a18b861e0fb871e638806e10a9fae1979451318c7ba22c87d91c7c0921be830111bc72a1b4997e1b399fa18b861e107801265483ee58f96427e687161c799a21618d223089fb23e18f9243f90023d590c611b98e214f8c623c180921e281ce0c48aca7ca4f0700499520fb992e01d9f9e19984228119a15318c53e2288c62386878911bc01265483ee67e997e161846e7ec4d532288191348c716668801213999511cac0126548f22004995210283ee1ca98e234899e21c5870666899fa308814a80e84b611bcf7e441846d348c012654872a638806e802a0766858b820fb8f0638a842a3d590fe3fca06d1cac012654a00a81d9a162e0841e0fb872a14f852667899a23c18e2a3088d2210a8f4e3d5910643f8f7e42e8ff212d8c621dc814205388a2643827e07080920e4992d348c41e1ca85266688c22802a076685853e6788e2a3c180126548b8210283ee001807612d992e3e1867a7c890fe3488d511cae00a81d9a161028012654963e590872a015807e01d9a0a64b87be19e9f222c98d3281699e23c18e2a52a8e562b38aca202605b19e871a1e283122b287372a59f2a816472b802a076685840a004995258f96421ca873618f8f06199863a678992e34c80920c483021e2836a2b28a967ca89a6816c8ba07347370049952802a0766858b820fb842a3d590fe3fca05a3d590fe42e8f4e4418f7e0049952802a0766858b82107840a0fb8c227ec84b680e814e67e990e1c1827e678860238a8cbe7cf472b0049952802a0766858b8210283ee1c687361ca99e266899fa3c18c2280e842a12b9fba3d36077102867e34a863980ec592161a03a64380d265f607341d901981bc3961dc4f071028012654863e1978f0618e4d5343c8d51813d3223d35faf00499522db83ee10a84227eba065802c012654a04e3c8e00a678871613999a10b7c01265480760fb8d92374897e68382de) (ReplayFast.packedGroup 6 0x12a44b70fd84b512bc3f612b47d31ee87d11f5c7ba1f547db1ee87d910ac3ee10a48e72b688e5263c96a263498725a8985264c96a2644ae32b58afd2b7cade39a43ab2b883a939bcade39b4e672b78e6539dcade39d48f32b688f123bcada23b48e32b688e123acada23a44270fb8425106c3ee1064fd34018fd1275d08e275401743f80153bad0fe3ba4ecb4428ec9403d10a4034f534428f51424d10a42d503343990313ded0e63de4f774408f7540bd11640b500340090d941dd00242b501f400901d414d0764144f0f41d8f0d3bbd0763bb4f1f4358f1d2c6d1062c64ec34418ec141cd1064324b1b4248b193b3d0962c649d741c89d5005cece00560032b5a0bd7d1c67e34a82b61b58639269ca2e2b189a57cdc32a0ee4e732b78e71469caea469512728f91253b4c07a3b4472b0fd87290b7c4060b75f33100a001526c406526487f100887d30dc40630d5f232ba9f45110c3fe110443f0ff843d1fec7be1fe48071ef880534dc97634d42bb25e82b910dc3fe10d443b0ff843910cc3fe10c4473100847111ac40211a44671008465118c40211849b725b89b526ac96e26a49b325b89b1227c7c622747ff1ef87fd673c1567c648031ef8801241cae6241482f1f0882d131c406131490b2b98909240cae6240490f2b9890d244cae62444e972ba8e953a1caea3a14e8f2ba8e8d654c012654400f00399cd18ec40a18e5a0b1029f210f0caee0f043b72bb83b50eecaee0ee4e8b2ba8e893a4caea3a454df1e9a0e5533cdf684754cb36aa0851c7c4021c748d714788d5530caee7cd54bb0c983710f1caee0f154b32068a1152bdf8e1c054a300c830d527c88a233540328e8eba4b9cc1237a527752f80510efcaee0ef51ab020812d469cdb268250132b9881628449c7530901228c91a646a83e20f983d24b992765008aee0ca94be27194b244982ea0bd805207f83820ed49c727194ca0f892e61bf94a21d886fa52b878a0f494020ca8aee0f992764048a3225b8ac2511949e107844a52e94de2be9d8952eca223a694b952fcaee809511b2609819416cd4e446501382794be27194ca41694c13b5ced6404505b2858ad628e896a2b083e20f983d24b992765008aee0ca91261be82be52b86fe5288d4e263905a445912a8459f32533878e37c8ea2846609f82794bd446c96a2b08762446511f419911d827d4c20f8a09d84bcb92305609f4b994c252c89c6532a12e2868ac20f983d249d94ba500511b38b82d244654df61a949e51186fa10794ae1129d9952ec32a2bb8ad684594de0e09f8e533878e0ed94ae37c8206365a09e52e612f5328ea253383d28459401408d022211612b07d81fe01460a70ffa0a5849cdfe37e8b59409d1024094f374018f35449c32a04a8371448d1262b7912239a4fc343f8fc1846cd9639a607b2bb881681e42fb28d82f93fdcaee1ec8ff583fc1b2014498b25a8989212c8122124f9b4398f9a16b5be328c9be10becd8e0be49af25b8aca26b60ef0e288922a5501b2ba9019271d4c20f489c5823c81682359872828371419d08e419595b687995a11f998540dd12640d60db380877e81260a302081bd773c79684049c727194013f9cdea82199b1271c9c63f95be325ba0a1531c9c226f86c9269c96e26954ab25b94a9271d4c284689c552dc7e223249c77e389c5438d0e643849c753089c6843a0ed514cda22fe8de92bdca1237a8c1220b49c71df838283b944652b949e112878e5338d960ca8af62718ad62bb83e60ed9276075820683f94b9271c78e27150432b38e45271d4ce3a994c60ca94ae4698aee0f983b649d820607f84622714af7290832a51194ae527844a53391a646a8aee17185c253192763ae83b608181fe52e846231f89c65f39dd22bd8da23708cba7728b22124843671f4af73ae8a122f18cba20b9f623048e4237a49c752794ce52e8c7e0758a42511844a5288d962aa8ad646987562be8af63f786ca1b089c627388ee40d904244990e63ca905644c8e76295a0da52d9dce19586526f89c76027945152dd4a28368eba46aa12627c8da232e9f622b38aca52d94be0b4898a22c839d849cdea3048bfa20b97b228460db34e8d7683694bd3f9cfe6500a12338087ae847caea3ab8d9e3a2611b83ba1171eb8aea5374fe73f994cd828cd7682861133ae8d15843caee537610b2bb9f31841c8ae6a542fb25b8aca0be4fe751194c250083822bb8e020f883e67e392e649d94ae0ca94de0ed878e075820652794ba1128fe624c891a53194b6411ceba7eb4fe731f8d962b78fde1b086ca18389ce1d388ee129904a16c8fa34018fa13f7cade3f98fde4239102411912e23a8a4e39d610311286c983fcc7e39ca0fb16ba0f744ca0f34398f9983bc3e24b960eb25b82f90bbc2fe0bb8051839caee0d083820f160e32228a95837ca6629a8745836c2d22635f8f2bb9f8d406c7aa40660d7047811201460d337c9f993f5d1263f560cf204906f449906e2754fef36a8db22d64773))) (q (q (ReplayFast.packedGroup 6 0x1af5fc728e8a4204d418f01c87d27f1818d8e9c0627c763a303780d2241639f7e98c5d8e6c06e7c75ffb15c85e67fe84552c0cb022c38c5d8e5c1023bcd01e3bc6393052855e12c638f31f8e6d8e2c81224988e58e1cc7624c88e98e0cd2a18e62d7020827a8b5633703083568cd637f28c8aca35d90898decc9620889011fccac622287f223063772188b8e02388058dcca222498ae18dbca228dacaa62b847a32d887a18d9c5f234463634bc89a64bd635f24c8c6e8d68e6626f89ca2b8a1aa238635b44c9136831813e23889ba2b8635728d811e0bd83718d4ca2225591218d3dada1459cad8d2c08e2e38862200634714b8096073508743890858d0caca2b3a021716cb96392596b65a8492121849a64d596b716849611f9969716dc5a64f633f00881c18cedaf26829a55674d9d2125847e65b59d375d847a674633702181358c6e31a6ae84e669b631b13ca3198ccc58612b632f007803e0c1632b11f848672b632700d803a3fb63232e684358c7dce66c084fa790631b1459c898c5c09610c631341a8fd219b630f72884da730630b1949c518c1dcc61429a85716c48a7165c8772184e613c9a69721dc861459ab58bfe2fe13684e672a630300f83118bfddda13f9c858bedf2a84e81bd8bdc0920c462f32af81860e761c32f2a1c18b7ca0a0cd833e8b789058bbcaa22b862eb2a8894a2b862e72a8893e2b862e3083a2df08280518b6c09a8b5c15207062d334e89a58b3c09e26d62cb02780a626a62c72ce8b4632b624389087458b0ca6629a87498afcf6611c54c3530a2ba0f190d62a3882624162bb282833e241a2b7226805152aca2e52a62b31318c32345613b024809a26a612b31f8812221a13a39d5f6b8a3a12a0efe28e0f083be0cf9f698abcfee3a462ab05482198a9d0763d85f530e39f518a8ca8a230629f0e083bd8a6c9ea28288758a5c82608089058a4c4fe723628f0de83360ee620b88287d1804c37a804628b2fb81023bb90a98a1c37a2a5628302081c189fc91a88cc88623a6137221a135846c33e84655f7295839d547d5f631d951d833cada8335e9307aa2320ea44eb7c29e921949d1d137dfa23bf44cf13a84ce1379dde1439ab1133c4ce13e84f66ae44df13784e26b644eb89f9cae69984ea720627f89f9a621409c8989fc4d61349a6d528c01a528627b2e6844189dc0a2808600b39ca00a2b862732ab898d89bcbba2ed8a1189aca9e2636267849a25b2e28e49826e25a899a09a7a06267192865273d625b74ca25a7b451234488ae1898ce2a631625f1f38989447d11e590583f1d18c361cf582b00784c55dfc14e15984a95d3d74e619975619498295d3d77e60f865e5d3577f19286425df625b1909e9d895c4be2d64feb3fa9139894cf823ea624f3b78c5d448d12241e43172b388c10c2c3160088309892ca3a3048869891c16201462430588c3588fcdf2416623b2c6900988dcc32131623385f88ed88bc15a131622b03191a9889c08e80862231f18a95887cc9a240621b2eca089836c38283662170258441884cece81c87d1883ce0e1d1620b4078f61881cca23278b59880c37e08283b5868cc6e37c9ff68688e6e075878e0f061ff20b8a1187ecb961fe61f705481bd87cce0e3a561ef281887987ac81624061e70cb8371878cd9a34d61df2798a0e0dc61db02687fd875ca8e23361d3026a1cf2e58805872c8127e5611f2a78a1624f87ce84761c70808051870c0d211c61bf380877e39561bb3ab8df686dcd9e3a1463318c8d3586ccd9683961af2e7a02186ae0c642161a7304887a21c8a067d99401868dff640d8df231b8e6627288ed867c7b20ee619b831913239c61970268801864cab20b38d4e263618f2a288d1862c7ae860618700c8301860ce0e3a2617f8318f4185ecdf239961770238082232617329488b585bc09206f616b2238b59859ca4e39961632258c8e240615f3078b622fb8c5e42490a1856c03e0c061571f288c923edf6223e889d854c8162414e4f514a126393614f22488c5852c812239614702387fd850c88e2a5434705481cd0cec3460ce613f1f788c984ee0ca238613707588e984cc8ee8328e6d847c98a2fd907e2b850232ab87ce408898943acee243a611b0cd8051839cdf22b760bf0e083b582ac172014609f2e58801821c88a240602731d88ed074df1e07485ed804c3360ae5ff32f284717ecdf6232b5f9f0298b9e1105f9722188e17e1c0a22005f7b22289057dbcc721e58e71773cb8e1fe59b30058efd641cf5e7f2819d4d8c81621a49c72719361529c0be0328905445c08602389a9442c0ca28451071fc90890cec33a01451032fea0a943fc7ba7e550e72dda011436cb7e529445f0fc845d435caee7db50cb3659dcd42dceb666c50af2bb9f79108cb86108445b0fc8459318cb7631850971209f85184c3fa184508f1229905401c3f67ec4e6b1019ff12bfc3ee7e7444f0fc844d185c3fa185461b0fe8619115c3f211544b30fd84b112ac3f6) (ReplayFast.packedGroup 6 0x11a54432b98aee07781e6510566b5aa96861449669612cd362d657d730f8b595d1d74613997d5608c0ba7fe508f0fc908d320cc82186581718787b5604c28688a580b28089de0dc58072cc84c55f9ca7a29d8aea2bba3d61d157cb8a98be95f0c02607357bb2c884395eacb925e6c09610e57771b7976f2ef84655cdcd26186572312496ff13e94455bacb925b84efb3be81915b8c08a10e56ab14596a95b3d6ce3d756db22b93655b3ceee03e56bb04096b73bb8f5d5aac51a5d556a326093e5534c8b2534565f4cb964b0f693ad465d1960f4917954ad52a58ad62a4eb83d64af562b0f283d24c056232ef8471586c3d2575552b2bb951750c932e0f892cd544d42e1f394213fcd5163fc540f0e38ffd4ffc0c611c42331de82314aed36e49fd4fa42bc3d25024ff32bb95d250e83d24ed42333fc82322ba8aee19d87b629e8a761d14ff308c962229d8a5a1a686f239595d219fd3b60f8930908cc6f64ae823216d927e5e996221328aea2bb90ae11d87b618f8a7a29d87461db867e19e8ff25f296fe7e88b8201d842942bd2ba08c927e5cd8aea2bb87b659290ad49fd27e11984622ef80c64ff976e12696194ffc492123a42d49fc6de81242334ae8a7a29d8aea2bb82321bd87b660296ea1d186765ee98168ffa45108cd6224ae8ae629d8aea2bb8a5a08c8cb233f8d0217c8e52910a04a2bb8ae60878a7a29d94e64ff927e1d196da5ae867611f96b54ffd87a61c8afa574527f916940d08ccae62bb951217c821e08c96e24ff9876916a04a913927d4ffc232544952a34198aa4ae8aea2bb87b64ff86de14797c211f977554acaee2b9951217c821e08c96e2588933a54a93fe14996a290693b554ae45661d55275788c7e56d42332bb951217c96222ba9526149a4422968a7a2bb8ae60878a7608c8746812867e395940e1bf85aa59796d6098a3c508ccae627e89fe28089de5b398725a288de08c9295549ca7a29d96a9544e3ea29d8a5a394962a5888ae62ba972254a952631b95115c8caea5788c72576562b2ba8aee910985e5888a7a29d8a5a1d1874a19f867a149972239596a20e693b5539cbca119540f2ba8aee54a940e1e694e5588d62a58856ab9118749588d6aa5ea96ca601a44658856c30348461588d2ba29e8a761d1874a12e8676274a3e65884d1b2f28d19592c56e914562b91196ea58a96c24ae89d2058a3e6588a3b65928dca90d564b1208486377964958ad6c291196aa4ae97e65ba89d2058979a8f9962a1228dde60457e75aa9821588d62211d84825865623588848e5cd56c35aa97aa91196c25b396ea914856e900a3be5ae56eb29e8a761d256ab5ea8ae62bb96aa17c821e5b28e2a38996ea37296ed5aad7aa5f98ae62ba8cb23868ebe18195165bb98be61b827e5aa83966128c7e31c93d9612cae62ba93de31d93f5545ce1a61295162baa439612ce1a3a795155f9ce1a2ba8ebe181a44a5bb986e09f96aa0e5936d5ead7e6911a45e5ea8e1a2ba984a17c8ebe9129879612cae62bb940a53c81e249e57e7911a45e61297aa2b98aea91997e6166987632c8d028f3646761284ca18f89fa27f8a02277851e149975e5a28b7a389806e61e842a8fa8d023d88cbe61c98763b788ae918cc1e317645f911a457915a45b2bba45a1e787968129419916caea2bb943e2b98aea07a95b9915e446914caea2bba04a541a44f502879a53857ab9118a7a29d874a91181d6913a4028efa4525ea857a5e664531678572602644f1bf94fa4db83e24ba644b2baa43d812ca7a29da049911caea2bba4431bd87b590fd4fa3a895055e9d75660184765e9643b3aa95d590dce2a5f2640f2efa40d90cc0c611a642f11984622ef80c6592642b0318461909e25217a6423031a2632ef8469619e2626198e2261b63b78ed986e388869a61963b71a6a263389a261608ce2660857bb152a3b68efa422909973612497b9909c48611d976d908d746604847e5e6533b29d8a5a39453272b98aee4c9933a07a9345907c25e17b641b0e5985d905e04e8f46403905a3ff8ff857e90063ff8ff9809905d6e261d857a6056413288957d062c4de062640f11a803a2d6640b0f493f9901c38e062640316a85a25b089d25e663ff16085765b389d25ea63fb2f284698fdc59205384b18fcc3e650c63ef2108bed8faca762ba8a5a3af8d7a39563e72b98aee02f82258f8cc2612c63df335a3db2e98bed8f5c6de1ed63d302e85a652163cf38998794ffcaea2bb93fe1ed63cb0318051545caea57795da3a895cd521cbae115541357583d24ee527f2b98aea2bb941254581e249f5483522948624694818f1d23249783ca49263c30f494718efcae62baa3bb30c8bca32e63b72b98aea30c8bb232e53ff29e8a76187874d4b2cbee41d8f714aec6fe4b293fe4ae934d4b2caee4b293254ffc3ca8ed52cb2bb93fe0f892c98edc3d24b652bb0f592b98ecce2a4d563af4fe83d24cf63ab2f29f31274cae62bb86c305880d208946bf1b089d2)) (q (ReplayFast.packedGroup 6 0x2d888b2993c83e1f4500713b9005033c0ce0358a120da8a3252865e308aa5e2560895e5734c3b30e84c5992d5023aa94fd991d5663aa9569990d56e3a9956598fcc0e300a08998ecc1234266375718ea257266335628ea2563510735f8a324416473247a47189aca1689a463336b86312abca1a2ab517f09e917d897ca3e89764430dea4412bdd4522bd62fb25ba2f9868ce9e868662f2b28e45440ceba44050ff01c90fd8d4cea68d4612b245a1298aec3368ae61a728ea1a5439c3f6439662b35d89a5989c682988cd2a3644f9b4aa8ea64a84f433e68f41987cc022068869986c50a69b66173809045984c97a25d8639983ceb640655435528ea6550660b98295e23aa95dd982cea63a895d9981cea24c266032088905924c88a92465bf51381ea51a658b96fa58a56165bf255a5bd97fca3281b65ef3048871351ca1697b4d3f34f8d463b365fb3028bfe2d665f7224817197cc412737622325ca22197bcd3a89a65e3978928e258958597acbc632b65e772984f26a165e325689564a865df2a99641405cf1e40565db31d9e69975c88a24264fb25b8ae6222a37a93e60e32b9a0e126ac7f626a65d32088bd5973ca0603865cb40390a1971c88a87a64fb1fca4f982dcb5a7dca0b5970cace233658b255a589683da0e744847a76c50eb17190e996fc93255e65bb0f4917182bc9f60cba0ad96dc82228465b31d6a2f196bc7561e0a2f2271619b31ba19a7e565ab028886d929caa29296483252a481969d4ca80e65a331b93a5967cdf63ac9fad966c2ca263659781689b628b9fe536acdaa3a26593222a295963c9562529575962c92656c6587027831162ac0a262a4773396877142fc62e42f65834008f71827c9aa827a05995fcace06d949d95ec09e10c43870b9838595dca3e0bd80a995cd08633d440b10284061cf656f716a02195ad5be0f493a9959c5f215665630f49581957cae622287f28de9f722a5a55b8a591c9933c17693365570f493a1954d4ba01461030c8879284050eb07a8c7643a654f0248305952c5f227165471e794e9950c3d24e7653f0c883a994ec93e55f6027204a02594dc7f623165331f788c5919c0be01443870e1a4655eec096056852e5ee84c594bc19294adfce31751172db84292c2c61a2c28429084c0d208440ab1fb911684ea2ca02a61cb245a1c9949c1b623265231f78a2e1da811621b651f1f78871946c1b60a76517803854d944d1ca2a5650f054829d43accf643a88ed942c2b21d465070ae8051933c5f29335e87205a445362de8670d864e7404d6f3628d6e2d665037f9854993fcc3a22764fb7dc8a9593ddeaa22c9b0193cc6d6284476b1f0876993bceee04058171d398161d264eb24781ea91c617f24781ea0eaa17e91c64e78319061938c09692564df11c88222f28911936c15293464d70c98051934c0be08464cf04a829d5cbd78e5cb864e61161af029a1ad932dc5a1fe64c71a5a4c3027843d92fc46211980da3d964bb0ff8406151467b0ac867a18e64b702f812d92ccb9a14e9799071c52607164af2e5809a80864ab36d8e91277c9de2a564a7221891a31fa4a38d68e71871c91a8bb41c705681c507ec1fa871649f12e8749926e00e21c64972e6843d924c826244648f37d8e51922cae62059a0140bd02e22d64872068bd5789debe13b9e25920c91a56c647f37c91218edc8168ed647b031813191dd1160dc647331da23191bc7c225c8a1191ac1a206b805152eca360ba94b9919c6260ae645f27689f60dc630f8c384fe1399ded916daea2609a49779c50a13c9de50aec3260ae645778f851272d645310d8b9a391644f6819ee61259d01912de3e79389826ff59872789985911c87a21b91832e3a02145fc0be0208131043d17e4608051042c10a000810d832ce72832a231897c32e04683712abcaae897640f100a40d8d7cea68d7502328690218e4c4d68e45f6f3659f6d910c3360ed604b2a7a04962acb9662a6347056a3458adc08a10c619f0d0a19d836c7a68366193287a191823caea82344230fb8421318c0723184e8f18a94c936cc90e24288268ad4dab36c8daa822a03a3a35a0325b9a01238c92620488e123eca9605988f9756c3822bb8e022b38a9571dc8868e2596b35e8e49656d96a656848a1259c750d5c3562845a1f7998cce7bf59832a48e5165ada1e770847a748509765a9d5a4259c72123998190ec64267464370f4914190bc02a011a3fe073641b10385128c664031cb8a958ffc7be1f183158f9c7be1f0812a28f886d887c7c61f0a21d756d96a66f9cbe11e9d59892c7be1f0a2498f3e3ce3a9a3e62d663eb28c89a98f9d21e8f98aea25c8d9e1f08a42284832a46563e745883e245e63cf4808b598f1d1e21f391f18edc1fa226890588aceb686d604b2858ae17fecc6a2f68d0d62ac9a2201587b058a23561dc02e06f587351f93fa1e6945d251d29e5668946560552b1bf9529617d5ce50d83d24ec56ab006801e08956872ef8b9210e801a) (ReplayFast.packedGroup 6 0x2b3a0e1a0cc93231ba71da0bc796929682b0ed8a8e81e682721e88721f98769a08ca8e230681f07594dda06cd9639c6683813a3a584acd961e5a12989ee2ca89e601f807a6818a1c97a8a147431d0875134acace32d468734a8685a05ca6630f68131a9a321a03c31e4325f1b0549f19785c066785621b286898d7c8cd9e7c8a21a3a2680b7549b6e1629ddda01caea539a4bea00ca8286d67ff1b794e59fec0a21ff64fb2b1a4f9393e37e35d8aca7168e4d3c9e32239243533c983519f5cc7e9f050179f595451cdc09a1cd50032e3a1953c4ccca2eb88de07c8c864008f110b6c9822dd82a60b68c5640567f728d9089423c48a42352cb09f85f5423cbaa20f80662dda61a4238c524b245e301e85e19fcc0c20d7812d5cdc2a65cd499f054899d9fbcdea3698d9a18e531f22c89824c75f2f260807a0a98d261959f2d9fadfca06467e71faa0919f0e7c22ab62cf029a2cd9f8e11a28467df204892e23b67db40e903e2fda096531898d84ccc7e84c671f9c7a0493f9cd9e3f967d73a895499f4cd9685967cf3e89049606d80238a98199a9c0be020a6a5939c88693961678dc8c7e41e90367fda16623867cb2b3a2119f1caca35d8e459f0d05640da1c9860cd9e86067bf0e08a95966cab696667bb367a1899edcd8697f67b300b81c19ebcc7e39d67ab2a483b59e9caca2a567a330b889d9cbcb1e2ec8d9237a653328e9011948caa2246a72d0bbe79e2a38a6a52aa53285382ae99c81a694882ed9e7ca8e29a87e606c88c59e6ca3a21e46ab2e686aa1cfa2c21a08d2a803a3e9993cb9a1aa5e172daa64d3cec38238387ae1d24b0f4c89fba3ce8b0e1165b937819d8e1629b7d6e3db8e71b848a6835b8f1038496683590f6439b916e2db9a6e3883e645590f643883e6e259a3785883e668679720f9d059e4ceba884678f9c88d099e2dece783858e76667874a78ea24aa6783170a6a19dfc5c631d85ad133c4ce15189c59dec156070677700d804208667730ca83b5059c166086418f20f818d9dbc32e442676b11c835e3d9676713c9c8197aca127d8a5e982bc32682b4bb72eda26e7dfa76328c8805202cc1636988099d7e75e3328cc27ad675f7ae8cde7b0675b09f83b59d5e75613f84e6777675772b84da722675333fa7219d3c37e0ed649f01491ca927649b304a49a425674b044812a0d7a1fd9d0c3629d0674714da2b59d0c0860a0a4b5107e4be1b9841d9cfcb7a145a3999cec576321673740d9ff67e589ca399673302183117a4c8127a4672f31f88868d6a38d99eceba99e672b8508b599c9c0de11a672342d8e0688a671f23a90799c6dcf61399e0d884ce021e08e513eec7ba8844c833ee84592c1cb062c48c8210a671739f8cb15f5c97225d8a7e2a097d53a7e60a57395d63a795d19c4cb8e201670f308a3f543dc8a620e87d1355c98217890f6355496733288de259670b27a86e67354b0b3e19fa23f08b099c1c5122bf64174008c858fcc5361a284357e9c14a79fcc2212d5cd72f484720368a11732dfa610a44279058425707e0be1ed564b06f81560ed525f4979c1e5929249707c3ce0f4929d497d32e8fc925d705c02e00781316f0dbc279f9c1619786427075c2f0e3839269b5bc36f09c2e73c86567325c2f19186627355bc36ea9bae1929bc1705de7e705865270b5e7f199865a1939e7d9c0c02e007812d8c6e31a14684ee69866ff333a4619becafa4a766f7332a461709e6f601d807e70966f76eb807a73866f30a180827e048670db886604e66ef2e0866601d84255adc0665ad81019bacf723e4845600284b19b9ca920f166e328f876a014811a21b64e72aba4e623964c3081a4c19b7c0be8aa66db0cb81fe0ed614f04a8a3e2b187de52aa57621b82ea1da81a685366d74c083e648c50fb4a083e654f42db0a9898234982da43e8d59405c2da40587d90b5c2a60b566d311e848e75966cf50592820f6953d9b2e6ca9b39bc61919cd99b3c65a1909c219b2dcf670c864e7a066c767c883e7ac46871a19a09897c01a00c8312897619b247a1999b0c16215456b75ad842157bcabe2b095ed3bccb6a20f810a3bc87d19afc55210c5a077959da2121848211d9ee66819d029aec08a9adcb9210f66b325e896e0c4647728d82f691d66af06c829d930c32a52f83b60a6837a83546ab1aaa4c19aacb622ea88423378bed986cb6a42387d24038f698d3e61a8d360eb28da0e902aca2e02a66a709e815204b8052934837a0ae5843984984123ad0367fd88e99a8c44a16b669f3268df688a669b00b84698fae3ea36466971a6a4959a4c4928e6668f02e8572115668b0e69365986c51214584fe6b6634f9869a66146a34d986c5069866687260866655366833d9a1fd99fcd961b2667b1e1996999dcaca37d8e4599cc2ae0c0666f25b8976364666b0caa0bd23ac8ee23a89ca859666728283b5998ce0e3a1665f309859612b665b4e2953e0f49415995c022006863a2cd847143fcb7622c90fd994c05a)))) (q (q (q (ReplayFast.packedGroup 6 0x5fa88a277366ef1bca25d9b5c10a18197d12fcd6265fca8825fc97ee2fc962601884969b38f6241d8b6e09096be337a6aa2fb97922e89f312fcd62601884969b38f6241d8f5e3bb8b6e5fb884204080b202d96be5e49f328ea8ba25fd8cd22fb410b58997ee018848e9b38f6241d810a2fc97f1042d6265fb8062123a6ce3d78eee81c85b65ff840e25b897a27b89da15390f65fa8b8e026810a201a4460d281b60c1a6d52fcc48e33c88422fc66cf5ff84ca7c78b822db97fa37497f1604d626125a885535c98222c94d51a3c96e25e868e9cc57ff27197fea238dde5fc97ee337a896a248a8627d851214597de59ca88a9bb847e125979258992ca0a198120ed86fe9b366ef2e097ca9bb68972e997f634085f99bbe6ee9cf970259ca7371a3a7355ffe892a2397fea25a89a38897ee339a89f2be9601a26cd3a27689f25ff8dea5148c063888cfe48397d5a25e89234e8a822978e45936c83e93668935fe89c614497dea23851659c86929cd8a8627da8929b5925e020a1f60ed66d7589970227d89da0dc834e9b592bda24ca8627d89da9d682860dc8b39a23d7d213f89c5a22c63e199a7365c0688737797f1a20c8425fb687f26097f9042c96e026a71220c97ee09c81099cdc0929ac47ff29f896e29788ce1ff670b0ed925d919c08225c897a054a4659c1c51213b9739277c9da277504f090904d3c4c23a3c465832b188cd413c8a64134c872eba3d29608c859b0e6c26ac84ee6b666c314684f27775a6314284da13f9a619a4cb1e2c88ca97c4ddd67c4848a68a5b279a49b2622b9eed23dcae627b88f62a5669322988b26cc44af309858e12b663b3698d9e1ed64031cca401986c05a09681013c4c0ba3c4504f43d883a7f0904e2594f1316981463c465df6c2851673b5f8b36b9f89966c2b20c143df4c0929e0f793ad916e45a6b7656721488c1883c38288364ff881a1b9503c06a50364db019a6193bcc0663bc5f2f054a6c149cc07e49c4e4f3ae8e4d2dfcb7e7cb50f72dd90f5929c4fa9a464a33aea639439c4f243947db2e187d991bc4da5df5737195973590dc27a936641b287a5998b1c65a9c145e32df85e157bcaaa57b624b022a695887c53a5ea620b05ba4fd30ec16e30e51072b19105871e21e013602b16f89c57e5df322cc82dd2bdc04e2bd50e730890e5755c1b69595c773a8a5dd1f6c07e1f6508733d9086812562b0caa3567da5517020a1f518cce1218c52b7308814a4029fba12d52732e1a20a108526f031a3f9482c09e1a5843147ccb7a7c744df47a84de9cf51eb01b88ae08e8191478d1e20fa83de4fa51e34ad83e249551db4558ad293f915946fc7ee1f98ad146ec64e1959d3126acac626a51af46b91ba72e848674451bb11f847679951af76c9d561249c6d355cb7e355515b2bb8a9627d83b9455c406007804605883bd416cb7a8e9502b28f81260dc4b5749c926a3a8926d2d3c38e80a4b3b58a95152b6ca164164aa32b2a221292e07e283a0c1013d202465804e8b1921d043ca0e9c2404f397804e043919647891ea2928aa231f91b52a8cb4e2d58b2a2d18b3a8f387bea1e920a8dfa24a45e91da872903640a4a4b2468aa222191f246b8d969288d9647c915a2468aa22b68c6e4558a260c78ae2448907a292906e20491bd455d15a46e8a222468aa22b8907a40d9c76075a66a45551bb455a3e646e51af4569f8e46b51f31e3915a2468aa28a7a10e45581d62898ae241e903623a9c7631b91bf46f91b9456c91a2a88c7e4518df27e5a4a6859878e1e5a29e07588ea9c7907a47ca1c628e8a2691ba10e4565f972468aa226f89ca2b8a1aa7e5635f075a669756c1d623a484b0398bda21251d33678eb699851472a888868d6a736399907a26f8ae1043c10e454513f2a8888637ca35d013c10e013913e90d914544fc04e011803a906913d46fe24a46f518f2f88849013d19647a87c625c9d5a8b1a87a7e391d245e921e46d8d96013a1660f8918e45862c7367a6e68b1a07da1ed2163a8921d9b9cd9e3ada189906c21a99a63c70f992998c6c44a16e9d357d4e2ea86aa1c97a4de0e1369e5148bcc767a452271ec8ff60d0a6e5450c9269c7513f44f83e24505223906a319461d152480810f0f99179013c04e4618ac22ad810d47cc7be488a37e489404f2a9804d40ad20224991f22a7902a415a3fe47c91e28f19f522ab522b2a48e45463e3e6476404f2aa8a9e013410f1ef922e8df9229013c7be00a804e011803a043a37e4636223380a221a1dca3236189b1888caee0e0a22191bcda62bb834291b68732a08a76284686f2968a5e89b686b048829d660ca6a660686756e8c76541561b586943da18c3e64aa62678998e51a17c536a04685b2b290892e2cb8a2024f133078f111a8c09e1a88431a15cb6620f85e1989cb9a989685314796e1a13e69637a684b0919901a11cd4e89a4e4f39387be8df4e4f28c8e4d426c3f22eb9099a10d9461209c61a0fc08a04d683b0e583926956837) (ReplayFast.packedGroup 6 0x5344777042973a35782d7042973a3df8696042973a3df97de2978a821a68e565fe86765f697020e482e25f497de0b5810a5ce850638a89c62dc8f7e18f896e2df87765fa8ffa86b8ede22881b6319925617693550b5c2e25f497de59c85023df810a5ce82d6151c42e27142d725b897a0b583065f796725c0839a2978f7e042973a29f896e1a697fa15189824ea42d70b897d25f796721408f7e18f810a5ce89f6276834a496970201a839a19d97da0b58f1e3c08ffe5af837201a82e25f4810a5ce83fe25c897a02f80520508b4d496cf7e04286965ce4f7f2a18a8225d897a1d2874e1b386392fcc8327f842e3042973a0b885362a18a8225d897a2fc867618e8cf31b387492fcc10a5ce82e214d97de14e967229f896e29797da2fc86961a697025fe839a38a8b7e1514bf3042973a0b885365f797da2fc853a59c8a7e297a00e5fa88d222c95312fcc10a5ce8646192970299397f90b8c10a5ce9ffe5fe82e2042920a5ce42e3042973a2a18a820b897f22e4a0a68fc85e10b8d702042973a7ea97ea26082e227d89da0dc89ee27682e22f6887658997ea20f896e0d393110b8c10a5ce8a862a082e28ad8b2f1a285e319d874d0b8c10a5ce82e25c0808a9a597fa2a08a7e25b8a5e14e853659c97de3958e2a0e693e626085475fa830f233a1ad0b8c08a25b897a1a583620c3410b0b897025ad81090b8c5465fc8b6e04297fe1038a8625c897a27d80760b896be0ed85e25f4854e1248246020a6ce3d38f624c89076109979210080c6014a46a705925a20c83a68f797e29ff97f5178ca8627d82e20ed810a29f897225e85e2181828659c81720e38b3a45ca0d5178c07615197f22db8cbe178979211f8baa5f2a6cd178c10a90a86de2a18a821b48751109cbaa9a342e30b897ea15197f20428a7e27b8a5e27697ee21a8836109808259c88c60e388aa4ef442710397fe0428b2e02f81310b8c40e5ff810a0b897fa2cb807615197f22db84ca25b808e2e5a0225fb88a2109842a18f865a99b87825f74427042808e3d78f627f2907610984024ab9791109c10a1098cf10b8c10a5ff840e0b885e22cbc28209e854d178c2e25ff84ca01d85465fc8b6e199842a3d7a0725af8bf22cb97ea17888365fb4b2f04297fe2a18a7e25c897a0238b2e5e48402031a46a82a4bf30b8822a5ff84ca01d85465fc8b6e199842a3d79fca042828659c814690142e35ff84ca01d85465fc8b6e199842a3d890763d393220b897ea4f28bf23df979133cc10a5ff84ca25c897a02fa466014967205081912cbc5465fc8baa11f810a0238f6241d8f4e4c897fe103896e5f4a68e5af8b2e20188324998cf25fb4b2f2cba4661534f7f15197f22ea847e4ab96be9a397d21818cbe3df52af042808e15197f202f813220c926633797ed2fcc10a10097ee4ab824a2fc52af25c897a042808e10080c601481425ff84ca15197f22db842a3d79fca25b819259c81aa8088b1e4ab53cb042808e15197f225b88a2851a02220c8b1e2cb97ee33788ae59ca4665af824a49997924abc10a031847204b86f24a052672db847e2ea8bed0b8d7fe132807615197f22db866610a8f5e81c8f5a3c7810a2608ed21788832228896e0b89299151c10a5ff84ca25ba3765fa807e2e18546499970237497fa260929a199842a3d7a0727ef8ed217888a220c82e304e9c160d282e205fa28259c5267151810a25ba3765fa8b8601f97fe132897a0d880860c3813a18f883210a97ee3d7a07222987d1151c10a25ba3765fa8b8601f97fe132840e08a92ae59c96b65c092665f78546196828210a96be5fb8f5e05188aa9fa52675fb810a4ab96b65c0967225ba3765fa838e29f8a5e22a88c649993ca1a4a87d5adc96e25e836202183054abc10a5ff828606d92ae5fb53e32608ed2178893e4f852af042896e8dd97ea2e1807e5ff84ca103854a229868e5c0926618f869210a97fa3d7a0723b45267042896e8dd97ea374a6865fe4bf35af8427919826259c410b29f89ee29789da5898bf25fba7765af8242109810a2e388c25fa886e229883a4ab410b2fc9626499847a5e48bbe100842604297d29b58cfe5f5526710997ee589a7765af824202c89ee29f8906018a6ce499926a3d7892693b44275fb96269dd96be09080b2018842620c96b65aea6cd5adcbf227689ee109886e2e397fe04297d217c8a7e9dd89065898a8225d89f211e98125e497769038e8a32c8c3d109d7fe04297d217c97ee589a7765af824202c89ee29f89062fc80621328a8227c8dde10997ea20e96b611e97925dd8e8a32c904e5fd44272fc8dd25fe8b829dd96be589806225b8b8e9c4a0b230580a25e48bb25c0847a5fd866610967775fb8bf204297d258980621c7979211e80b69b38f5e3bba77608a827e03e81020d3883220e97025fa80a21ff67775898bf204297d21c7979211e80629b38f623b78f5e81c97ee5ff84ca2a08a7e25d897225b89ee1818cfe5fd890230f8b7a43da6f69dda5fa)) (q (ReplayFast.packedGroup 6 0x8d85821a38fb233385e91a3c236051806a7f2868e5d8877214281911dcc8aa5d9468f3c3858208d814625ba37658580b207c88de5d944d70fe84d61bda429135c4d6124848e59144d7585849a5da43fb1dca4321e884d6042869a0fe9632594852a1429faa1a396390fec7a21a685de126868a01a8176618985619d871e31998265b1984e0fe82a605180b21ee89823b0900a31847a3135810a1dc85de10b87a21a6839a1d584062a08a5e395a69a25c964e5948e2a7cc9382160960d25cc97225e808a8f247a3126869a0e6850201a81761e898ae19d871e319983a5b9988a0fe82a605180b23ff87ba66c47a32978a821d58e560e681761e8871e319839a25b86762c4982e38a96a12c4c256039839a01a85b605d896e0fe82a62c489820a292992c4c5025b48e2a05180b23ff918a66c47a316d98a63338e2a34493f11dcc5de10b8ba22ef877212698a619d869a1a2983662b98560fe8d26140839a61598ae2a08a5e3958cce3078e2a2dc8c5a462a0311dccbbe177842e2a08a5e1dc964e5918b7e1d585020e686761a6962e59483fa3498e5638a918a1e84773135810a2c7808a10e897225e840603184ba01445df10b84d6042840618f8a8225c897a297971e177840e1dc8bbe5c6849a3c096121a6868a5c2808a03197265c383fa3498052140816239596ae38a858247087a11dcc63e135810a177840625d897290c9612126971a1a28b925c38b5a140861712f89c5177c96e2d996f213e8492123971a584871e8dd96ae5c4814608d8b8610a8f5e7f28616064442f10b87725bc85de11d848e5be926e58445df135810a10b8b661dc96f213e8b4e5ab863e1068f5a3d4862e3ea85de5be8b121dea02e5c347731dc8b4f10b84d604285b62d398792c2c4762c247731dc842e14085b605d8bf1109c4861094bf31d58b8315689c5177c57217747731dc842e16d8b4f05d877a156477310b84d604287722c4973213e89c52c4cbca9a6a2351dcc42e2d984d6042817629f896e297877211d848212197525da96161a4a3765de850a2c4477330c84061dc8b4e5bf97512d3c17629f897625c896e29786925bf977a5da8bb22d6850a2e38b1323494d65d8477318f8baa1dc86721a48b125c896b12c4cb122eaa68e3da8f523efa4a62d397491dcd7525b184fa106a04e9a3442f135810a30c84062e086761a6868a3c7a7fe1dc9826618970e61597a20fe82a601a84862ea842e5b1814615c80ba9a38f6a4668ec910bc06a1018c322e0985625c896e25e816261e842e014973602b80be3f18b7e81c8eee095a8560408bf26134773297868a1a684d6042840630c8b822a08f7e1dc971a5c984863958e2a0e593551dcc68a1a686760e6840630c8b8205d863e2a08a7e2978e561dc98ae12188ce62688ae4d047730e6877260d84868ec477314087713dfc5023c7a7fe1a6867618f97c65be979e1dcc39a5cd8e2a1dc4f1f1a286762a18a821d14b8325d89722ec8b922d6461722c9711135c4d619c86152d9c06e01a96f12c4cb6e2d997791ddcb6231746172c484d718584d612985b65c28776609839a60c817629f8a5e15488ce5b6477701a84d6052877618f868a1a4974a60e8b8210a4f0319d96f13b1c6de5b04b1312985b605d867613346171858a861d58a82129860e1d347771dd8f5d2c2c4865da4617135814a2c286162c4868a1a6970e5e89862157973680f84a92c4d7325d496f2157869212a977a3e18b073f09735185c4d6052863e103806e2c182a61854b0b2c484d6052863e185806a0a98b062c297523e186923f08b4f5cd97792c2d77e5aca3aa0b597712c1cb062c284b5185c4d6052863e5c396f21a4806e5c98b8210a8f4e7ee86160b5971d2c4cb121a2970d2c4c4d6052806a2d382a601a84d6052863e1868b1212d87763e34b7f1a29631185dfba39684b612a977e2c4855e185861a1ac82a65aba1c25be4b4f3f187777f28b4d1a9d7a25f186a65cc468f05d8a5e1f28a7e234896e5359611150dfea06442d715aa3e1042c10a5ce82d62df85421a2a6b9150c10a5ce8b7e0b582e25f48a7e25d896e25e8a5e5fc85425fa877659ca24a5fe868e1a2970226088d222c9492553848619597925f686d218e4543042973a0b58b9e3c085423b14ef329f8a5e2334b7f0b582e25f4810a5ce96261a28b7e0d28f1e5fc849a1dd96720958ef280397e93bcc8b23bc4f1f042973a0b5868a58982e25f48a7e25b8a5e2e48dd29ad97fa805a00e931801a59c97ea234970222c8982524954e12086565e497da1b496212dfc10a5ce82d61a296260b897d229f896e2978b7e2e48dd29ad97fa805a0a6803a4c6015967213297ea234970209588b2260931e3b4954e40782c63c2819d2dfd6260b897d25fc849a1dd96722df84ca2d88ce23c097ea20fa65222ca07243090aa2c08bed3c0c10a5ce8c6729f896e297830d2dfd7f21dd810a5ce82d61a2962627b89da7e797ea21d883e5fa96720b897d229f8a5e234850a) (ReplayFast.packedGroup 4 0x2e044d71a281762978a7e31988d20fe84d65c3984e22c838e4d044d705d8c6613584fb22b88b261f44d705d8a5e29f8c6623483fa0e593410fec50a0fe848211d842e16d817629f896e29784fa5bc8b0a5dc96168dd88d25d88b7622c84d642e9fc23b4977a1a4855a9a2975113ec4fa14283fa10b86761a681762978a7e31988d22a0875639583f2177971e5c4970a5c98bae30787ba2dd84d6349a031177c39a17798b6622857622c9371177c3f238a8b7246293ce22c988660b8bae3338c1e349a03513ec3fa0fc842e05d868a5c3985a19d869a3078bae3199826618984e3498b7226087ba3b3a07231843fb0fe84fa17785021a297a1177c4fa05d8a7e25b8a5e0c383fa13e840e5be806a10b97be5eb8b7622c84d642e90c27f09fca3b486a60e6825e06744fb0fe896e5cc84fa124848e5ed961e8dd97ae17788aa5ec45df18f97325be806a2e1842a3d7a0723b48dd25f144d73338c1e22c8c5d0fec42e18f896e177806a0fe84d61c7850a1a3848e1dca3762bf87a23d796de6219fca051823622c81911e8c96e8dd863e2de8afe3338c1e3d78f627f28ede31788b250396d11dcc63e593960e08d85822bf8cce3d48faa17a468f142871e5dc96b2))) (q (ReplayFast.packedGroup 2 0x3d48faa907842e3338cee625468f095819d1a2cd1651d45df135842e177976a14283fa5dc8cd62e98b623078eda428909231788ae5d945df13596f20e385b6135850a10b85de2d983fa5dc8c1e333868a5e189c61e186925de8e224d5468b371977a5d98b7209988ae94a819d177c176) (ReplayFast.packedGroup 1 0x6a766b86931229e45177c49671844d75f3978611e965510bcb7a7328c5d0fec63e0fe84d62d9850a177841a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,18274608136),(4,22181617672),(5,7154040715702963204),(19,105667),(42,15146926024837),(51,4439367419224727175),(66,55399466),(67,15835331120791),(78,26883465353),(79,220001),(89,14183496228486),(98,5279768801946375172),(99,496772189428932916024329),(113,7189798242556548),(114,27425579149),(116,1034820835041950834692),(126,3735817411837107844),(132,11497396838026),(135,27690344591),(136,211743),(140,58550957),(174,12252776573075),(181,10492577332614666),(182,1080379354907251059204),(183,31452124815),(184,28366427178),(187,3844293517493483153),(190,34013014681),(194,28501422229),(195,7755157552319116),(197,34010928324),(206,6838365632402564),(209,14041896262276),(212,12003921557465096),(213,2272956331817456446089),(225,47526547),(234,10066995192540174),(237,21381065870),(238,25543128214),(239,6838846670838916),(240,25543126158),(241,13078081645710),(247,39919712),(254,14524141822477),(258,49903779),(262,10277415978813956),(263,29853066407),(264,20075359784997),(265,20217631886863),(266,10280715588487684),(267,2021347406174505476),(268,24204364420),(269,30648916133),(270,30646815364),(271,30648912516),(272,15692245060228),(275,10347922430381574),(276,30920238759),(277,10351220965264902),(278,10492233063878159),(279,5378639297806095911),(280,47795846),(281,60386471),(282,60378758),(283,20426534929),(284,30917873286),(298,20484589639178),(299,20493313791527),(300,10492233332577802),(301,20492642702858),(305,31452124810),(307,12942928595084),(309,4619121350418694185),(311,1460717145389013514),(314,4620283259329224757),(318,28371360269),(336,5388982192421737476),(337,24336730668),(375,1736990110541903318025),(376,8809036621892250),(388,21035421296149),(389,61691436),(390,21043474359826),(395,204605),(396,64087735),(397,4830535842255608324),(398,16654588274322),(414,32528492181),(415,33862776929),(417,32931145365),(418,17624176058408),(419,2473234527225451385348),(420,2143215216049200057865),(424,25412323989),(425,2143215221273492738599),(426,8883323588924581),(431,21311373730854),(432,14179207298191),(455,61165199),(458,20493313791503),(461,2309849960702234670221),(462,12393570708100),(463,25550742698),(464,2310084218940546442394),(474,7085755747341444),(477,12814822276372524),(500,11406618723912196),(501,11406619797654020),(502,22276404709925),(508,30791802573),(510,15696548434117),(511,14526704851076),(512,15695473642116),(513,15696547383940),(514,1135521152922279992716950),(523,15833181032070),(530,5916930096207273545),(537,31329689737),(540,31191304328),(543,27030023335),(551,16108059989642),(562,53840012),(565,23801450149),(568,11759152459977801),(569,11757088458443790),(570,7444458926201937422),(571,11759150178274318),(572,11759150042745870),(573,8811239142405263),(574,2310156276534588028047),(576,31998186694),(577,27836124302),(578,31998186638),(579,31998184590),(580,16383071587470),(593,14045654597713),(601,6056748940984852495),(609,11970670340647492),(610,11969020535539732),(611,11970670340647444),(612,11970670339852308),(615,12186470390404),(617,32805067465),(618,14872049166469),(619,17418832654996),(620,16796599290004),(621,16797136160916),(625,88108),(628,29975465615),(629,7732335187937758230),(631,17209454072986),(658,66968735),(680,34013021855),(683,23376050819604),(694,2310249452542388765),(695,13449243308649534),(696,12393708111573072),(701,620133976649548905773083782),(704,25028948957228),(705,53315134997),(707,13689750181400079),(710,7011619336587609122),(715,17204207241882),(718,81048),(725,8954167179890704),(736,12942927009836),(738,1159197603054450474839702),(749,2153215047963650632836),(756,52260007),(765,213845),(781,33733826186),(782,53303467),(793,28371667596),(800,1913118077396995599),(801,1035021001272032513551),(812,34154340046),(813,29582269124),(828,8809036892689562),(838,9023791847792807),(840,2309849960698873192589),(842,34011454148),(845,17212950832818),(847,3728498226572526126114),(849,23397530905108),(852,4835074622627255300),(853,2111700601104509444),(855,49629837),(858,8636282440346274),(859,4566279105339288226),(866,2364612251259747990581),(874,2365785725739809209506),(876,4294723363639204996),(914,34426185916),(915,17418430019746),(918,199475),(920,12393570708109),(921,13449243308649582),(922,23130361477),(923,13449243308645438),(924,13449243307596862),(925,13449173917031486),(929,17626477227246),(930,17626477227198),(931,34289608373),(932,17626476174526),(933,17557085609150),(935,34157486209),(945,50155151),(948,22280833894933),(949,187205),(951,208749),(952,219983),(954,203529),(955,207625),(956,55417484),(958,7082335652313043972),(961,11842739051140),(963,207631),(964,7638743784973),(965,17205419926675),(966,14041897835146),(968,14595017222802),(969,9024610562562213),(971,213789),(973,221981),(974,34274890911),(976,5174006920213449742),(977,219935),(978,221983),(980,201509),(981,61689481),(985,8142874722520726),(987,203559),(989,215849),(990,217897),(992,201515),(998,8953342546199056),(1000,221999),(1006,539329297475363698656260),(1008,203571),(1012,222005),(1013,211767),(1015,2870760691398346570766),(1017,2365785514631966057634),(1018,196407),(1019,8989020060222626),(1020,33885896321),(1021,17626477194911),(1024,16039071025805),(1025,40012897323),(1027,201541),(1028,8670227180917398),(1029,8954172011758132),(1030,67239607),(1032,1876493624525753364),(1033,215881),(1034,13833189533829),(1035,7515246648598497292),(1036,217933),(1037,211791),(1040,17626208790733),(1041,17419645328060),(1043,3911040844435972),(1044,207697),(1046,20072003291657),(1047,215893),(1049,219989),(1051,7444104811786046486),(1052,199535),(1053,208745),(1057,1182631125189779562544),(1058,16797136956100),(1059,3699106899054089),(1060,201581),(1061,8174891275718697),(1062,7335878853892539431),(1065,203625),(1067,21231852573),(1069,8988677403673762),(1071,187197),(1073,17487022116011),(1074,10915890115400214),(1077,1792762621681473227908),(1078,1145809833996674426884),(1080,217969),(1081,15050495501),(1082,605507027165112176497183),(1083,6561364926692096556),(1084,203637),(1085,22276000190980),(1086,24196966429),(1087,6992017991396497930),(1088,2337917169771341776034),(1089,60140237),(1090,4439367835568378503),(1092,213885),(1093,10281059185871364),(1094,4402949244878872597),(1095,6147422235541944380),(1096,605636479971047367548990),(1097,13833995626641),(1103,4477020381945421),(1104,1182883326286263783950),(1105,1182883749393692925517),(1109,25546276491),(1110,8811238468959898),(1119,26881104521),(1120,16040145816196),(1121,99984),(1123,3027304756852862243336),(1125,51199073),(1129,17626477220583),(1130,10464724849286),(1131,8174891275690025),(1134,4620282292405036565),(1135,17347023047301),(1138,13353362459780),(1140,66970350),(1142,1192346023006873267814042),(1144,33860679705),(1146,4830711763307338250),(1148,20072003291652),(1154,45173397),(1160,12942121703469),(1161,17626459618958),(1162,17626207205531),(1163,534366708037426626704406),(1175,81040),(1179,62738057),(1180,2678969353654309),(1181,1792258112351080090756),(1183,41442333),(1197,43632317965),(1198,80942),(1202,23801699981),(1209,9024137058431177),(1224,199463),(1225,29941053455),(1230,34426175164),(1240,15971963998916),(1251,187185),(1272,5844132255023511573),(1279,30917873289),(1280,17419109262025),(1281,46473329),(1284,66649119),(1296,8881802865025551),(1298,2273262788112291802255),(1300,17624998465240),(1312,7262026288369704),(1313,10351839440555526),(1318,32123213453),(1319,29582269068),(1320,14592728181383),(1321,27836093063),(1322,28642218644),(1323,47267480),(1324,4439684908055106198),(1325,30789702284),(1326,28628559496),(1327,21380014731),(1328,3735819338133609604),(1329,21314999447078),(1330,34289608370),(1331,66976446),(1335,48053902),(1337,62745767),(1348,7472852004801054),(1349,11839114910345),(1351,4583130481444576852),(1353,8954175500115503),(1354,114357),(1360,8953347378037300),(1403,33876392477),(1405,5120423184712345612),(1414,34132786205),(1418,3843905729190507153),(1424,6849983777411741756),(1426,3104081186079185540),(1431,41433105),(1434,15349719308333),(1441,31317905061),(1442,2272847610726866517004),(1443,16524812852395),(1450,27690344069),(1456,47795855),(1459,5279627789579062276),(1464,30646815369),(1466,31317904009),(1483,4619544387520626741),(1485,41101321749),(1489,7858232463745069),(1491,8600336512665653),(1499,61172903),(1501,61177511),(1510,30646815373),(1513,4023837646518253609),(1514,31317904013),(1518,44911245),(1520,14041901505162),(1522,10316731723073576),(1529,29979927719),(1537,31049471626),(1538,29970737288),(1541,4584466258030312602),(1542,8599511878400560),(1544,1034856863838970322959),(1546,31452124805),(1551,6697973894427786),(1552,9021723539210290),(1554,1182864974000693092902050),(1559,62995568),(1561,17624993724541),(1564,17479216168488),(1565,11839114382980),(1566,32123213455),(1578,32935873173),(1598,3428939867694849544),(1599,4511425704489727115),(1601,5280895802976246276),(1603,4186246367569547790),(1612,4401293662086260232),(1620,18274600968),(1622,4295601049061874729),(1626,34426157237),(1631,8918513877615778),(1632,34426157211),(1633,26749511816),(1638,4185966406041653301),(1640,3536812811076276778),(1642,4294123577359228424),(1651,14039616135309),(1652,4185614698131509797),(1664,8670639898856598),(1665,2364612322455541808169),(1666,16654588274325),(1667,4185192348241666089),(1671,8389847127740496),(1688,11704359477805),(1737,17618529484877),(1762,2199348791139014054414),(1763,4185192348235354633),(1764,2143215012239865051183),(1776,8597929985124405),(1784,66431636),(1797,26881365641),(1799,17480430464142),(1801,6909078241572869),(1803,6625950746819093),(1814,17626203261628),(1821,13378805574976060),(1825,6274522591290413),(1845,4439649723683007655),(1877,8493546444507281),(1878,7444986762792312911),(1907,16040145817797),(1913,6908254392179213),(1925,22279223282185),(1929,9020141366976557),(1951,40008439306),(1953,3898583417295802500),(1956,4618312797858592813),(1988,2365586928871181183017),(1990,14038809517709),(1991,10280714513697284),(1992,4620674075600714914),(1993,16173281397397),(1994,8811378329066123),(1995,12942929370763),(1996,60378767),(1997,25543128217),(1998,6597218146119605291),(1999,12815647714072619),(2000,34021161148),(2001,64317079),(2002,31998186126),(2003,27836912270),(2004,1182631124707533691465),(2005,174877),(2006,7118946850904203),(2007,181077),(2008,8425243860378778),(2009,32936921749),(2010,6838846670840452),(2011,13449243306257967),(2012,17279518606498),(2013,2125489690048142591130),(2014,27836910734),(2015,4439755275991616150),(2016,12186336434820),(2017,15695473642133),(2018,4457805617201508002),(2019,93855),(2020,15971963998856),(2021,23130361487),(2022,13449243308617247),(2023,26488166565),(2024,203557),(2025,40008439309),(2026,51730597),(2027,17626208770748),(2028,2217922837779799710874),(2029,14592727387780),(2030,199467),(2032,203589),(2033,29161229444),(2034,207629),(2035,187149),(2036,6577932495658161156),(2037,34426165948),(2038,29581711499),(2039,32805062804),(2040,28506688165),(2041,27432946341),(2042,153357),(2043,162603),(2044,32125832838),(2045,211839),(2046,17624578711145),(2047,64313509),(2048,12393710260369481),(2049,32130567823),(2050,605636407631978352910398),(2051,51734693),(2052,23932512403),(2054,16524813650120),(2055,2272956331818542517910),(2056,15696548432516),(2057,6020790444393520654),(2058,23098318353),(2062,4602202831495201954),(2064,33746426508),(2065,8989433856885922),(2066,24206461151824),(2068,13081981577898),(2069,15973979624072),(2070,16797136956052),(2071,1163919969537734050679446),(2072,24474889877),(2073,2995182453471332872),(2074,47802393),(2075,16796599294612),(2076,207685),(2077,32931145362),(2078,14252096437905),(2079,34290130079),(2080,2198555448270330287631),(2081,31998188230),(2082,8989294401258658),(2083,17555867407561),(2084,17005177570466),(2085,215863),(2086,4620283948412502069),(2087,3970782161138690180),(2088,11839114384521),(2089,31320004773),(2091,1182643179314186465122948),(2092,16524007018663),(2093,1107159247668909791855770),(2094,14252499091089),(2095,41757838),(2096,66928278),(2097,217935),(2098,605636407630808374082574),(2099,7444104398663094806),(2100,13449243309403679),(2101,3500503712831706249),(2102,34005150367),(2103,29712021682),(2104,8811239547181722),(2105,13449243309435966),(2106,16797136153241),(2107,8811378329098891),(2108,217903),(2109,196399),(2110,6903389177123720206),(2111,1894291770786889143430),(2112,10915271640109599),(2113,3392557157167953958),(2114,49888918),(2115,49888921),(2116,34020383920),(2117,66928281),(2118,6836922120737924),(2119,4510276845343252),(2120,66976415),(2121,8918925657080994),(2122,2292126543291641391),(2123,16524007542949),(2124,605636478632801317969422),(2125,11761421947805261),(2126,15147331820165),(2127,28642218636),(2128,4511883240118262426),(2130,11757088458445326),(2131,7508385767961233),(2132,27836125838),(2133,53811269),(2134,12389946037892),(2135,1035020967740962789416),(2136,32408182470),(2137,1182883607762180018735),(2138,4367592540483716258),(2139,11839786261130),(2140,5984022775290934796),(2141,53809797),(2142,13449243309436014),(2143,1043666891110413513750),(2144,67239614),(2145,12389946035844),(2146,34426711199),(2147,17278170400908),(2148,23381421615641),(2149,15695473642125),(2150,1182883608859946290238),(2151,34273574554),(2152,3812122226984023793743),(2153,8918234965551752),(2154,181071),(2155,28507736741),(2156,13449243309407287),(2157,34426713326),(2158,66976494),(2159,34021161141),(2160,32125832847),(2161,66970307),(2162,22967089928777),(2163,16864778488452),(2164,16864778488461),(2165,29581719180),(2166,14595962014349),(2167,33191962760),(2168,33618519730),(2169,14863981154439),(2170,31998186697),(2171,17004905992840),(2172,34290130110),(2173,11839114910340),(2174,16864779538629),(2175,1163827537165161588665478),(2176,27824827531),(2177,4602202692574348450),(2178,27702433451),(2179,17549017310367),(2180,34426173613),(2181,15692245060237),(2182,11970670339854868),(2183,31319214733),(2184,34014856863),(2185,15696548432521),(2186,34291180270),(2187,31452124813),(2188,11759150178277902),(2189,32123213450),(2190,5858697831980762146),(2191,2310320026237037085),(2192,3429362633951491215),(2193,3500820990655270020),(2194,64309897),(2195,14327750274881580),(2196,156459),(2197,4367592538999445154),(2198,17626204326588),(2199,14595554095751),(2200,61165190),(2201,2365749098051476748450),(2202,23380216818196),(2203,8213862748890262),(2204,11970669802986004),(2205,15696548432533),(2206,4421283068725254309),(2207,11759152459979278),(2208,14038137640073),(2209,8811378326978195),(2210,271296174662301883736263684),(2211,49888915),(2212,3428728338385230378),(2213,27836097159),(2214,15969947823752),(2215,49888910),(2216,33746426564),(2217,185125),(2218,14175577119366),(2219,2365785303046307806370),(2220,9023784316130954),(2221,24204364425),(2222,3735817413583510660),(2223,4006810749037784198),(2224,29712021674),(2225,39207586325),(2226,15147331832453),(2227,16797136145029),(2228,28642218613),(2229,27417975433),(2230,14045251968653),(2231,3736101087988231812),(2232,3735817413582200452),(2233,12393708110518857),(2234,12393710260367437),(2235,12393708110520397),(2236,5118802502559740948),(2237,14592727393421),(2238,2309849961116699009165),(2239,6274935719748653),(2240,14592727389828),(2241,4617889756733266468),(2242,2365583970761425308180),(2243,8597104277645357),(2244,12005850408568852),(2245,24204364429),(2246,1626381770624710497321),(2247,3392910658075916333),(2248,32930617509),(2249,17556679805063),(2250,3392910653373043239),(2251,28494080651),(2252,10492235614279207),(2253,26883205769),(2254,1144955796130354849916940),(2255,14038541081226),(2256,17416687291012),(2257,27425327757),(2258,31326309001),(2259,12942927009837),(2260,1173570164832963957310),(2261,14657823253125),(2262,3534861210083680886346),(2263,41759247),(2264,8599644459274264),(2265,16593398618769),(2266,12393711870980176),(2267,12393711870976073),(2268,12393708111568457),(2269,31328406153),(2270,32407133898),(2271,66431684),(2272,16860746704530),(2273,6020791612624887310),(2274,11758256689549838),(2275,6886012574018337839),(2276,10492233734966797),(2277,5857215541300956164),(2278,10280714513697293),(2279,10316731856754732),(2280,27836108423),(2281,10280714513697289),(2282,62738063),(2283,41468456),(2285,27835835019),(2286,17486879217319),(2287,32136582823),(2288,10501661),(2289,14587881891869),(2291,4367733418487251569),(2292,20218434833935),(2293,34141458078),(2294,6489131755068493864),(2297,27028959889),(2298,2328711811237892155540),(2299,3322435247282680254473),(2300,30651277989),(2301,10492235614279183),(2302,62738054),(2303,66427587),(2304,7826077127376555),(2306,21231849501),(2307,16661581514919),(2308,14595398087252),(2309,7335808485148892206),(2310,23380213643801),(2312,61165193),(2313,10527830424705040),(2314,47795849),(2315,34008291469),(2316,60378761),(2317,21243959945),(2318,2143034725444812558885),(2319,34125183534),(2320,41756302),(2321,3898583210733932676),(2322,2254040225876890908720),(2323,2365369278208000687145),(2324,4620604874010220709),(2325,3537448886468632621),(2326,2254039801739206746124),(2327,28360124552),(2328,12814822946150444),(2330,3500891359399975558),(2331,40009750031),(2332,11759356201950734),(2333,15146913442949),(2334,13766347526788),(2335,605636534014242895994942),(2336,16520348738125),(2337,8671741968487078),(2338,16933634019990),(2339,17626478000316),(2340,16383072345223),(2341,32930613892),(2342,4348554492746731561),(2343,1182384384254850135297156),(2344,34020383945),(2345,10281065629633037),(2346,17626474052791),(2347,16864779537037),(2348,32929827469),(2349,10464725373572),(2350,12942929381004),(2351,15284770008231),(2352,3735818376060940945),(2353,59853461),(2354,4620602260527876796),(2355,8493269548081677),(2356,10877042234505),(2357,3500503713500957828),(2358,3699591022661129),(2359,7297070828166278),(2360,32930613901),(2361,785430559880025483278),(2362,11759356201950751),(2364,4439367835580985011),(2365,6909075002530364),(2366,4348978564537336986),(2367,4602589926825755810),(2368,3681987733368167082),(2369,917783781660757139721348),(2370,8809172580248211),(2371,12114127033992),(2372,1182643179879890703420548),(2373,6943714475070604),(2374,14111160476296),(2375,15971560821384),(2376,1182883748497923013679),(2377,27566103185),(2379,529884527634195904992260),(2380,16933231366806),(2381,7755226675746949),(2382,7472843819360845),(2383,10066998415078414),(2384,26869010463),(2385,13760959905311),(2386,32392946220),(2387,14588969297037),(2388,1968078747561822850180),(2389,27405883423),(2390,3736101087987180164),(2391,583743134049047399809753732),(2392,26862435869),(2393,7754676517047945),(2394,55617567),(2395,4620602260527085700),(2396,6363594053566636080),(2397,15146926027397),(2398,24204364437),(2399,17413864512145),(2400,28642219148),(2401,14592731589266),(2402,16520375747153),(2403,14045646471761),(2404,27836883591),(2405,8600133716494996),(2406,14592593963652),(2407,17557486934716),(2408,14173287538204),(2409,2356363878522562372770),(2410,7613663600251013),(2411,5125003821154841620),(2412,5118802021523403796),(2413,4439684908055109270),(2414,42779167),(2415,27659353615),(2416,34010928268),(2417,31998188233),(2418,185157),(2419,8701967509033095),(2420,8671741968490150),(2421,31998188174),(2422,4293627070803370031),(2423,4294052796022945837),(2424,32264725009),(2425,4617678650500733476),(2426,595927079599154979709465750),(2427,32399263880),(2428,1755833168427887122985),(2429,7224499296082059),(2430,4367979984651125922),(2431,32805067412),(2432,31058662542),(2433,8876924474278424),(2434,17488632939105),(2435,66970295),(2436,28367743155),(2437,34020367036),(2438,4758656093816885766),(2439,31061021380),(2440,8883328695494835),(2441,17350247147173),(2442,34013027017),(2443,17626208790741),(2444,8954174696112712),(2445,8954176306725460),(2446,64847518),(2447,8989294796833954),(2448,8953347646472758),(2449,8882978902295094),(2450,17349554258478),(2451,64309909),(2453,12531150966405),(2454,47266868),(2455,20493318772779),(2456,34426711278),(2457,26751087758),(2458,41759374),(2459,17350251357876),(2460,12390349482628),(2461,17626478012629),(2462,34020354733),(2463,10915891057019926),(2464,10386267629963785),(2468,34154340069),(2469,64309892),(2470,60378763),(2471,34291966671),(2472,2787442124183280833038),(2473,3501067281528330889),(2474,12673600379178505),(2475,14111153131653),(2476,28367202948),(2477,31320001156),(2478,31320001161),(2479,3393052224246847620),(2480,6626779434344493),(2481,2364720687567690043964),(2482,4618312934497517621),(2484,4617889892538796553),(2486,10947106513543),(2487,14175577119369),(2488,1857435438436982527108),(2489,66970271),(2490,3746602165178009931815),(2491,14595554882183),(2492,23801436809),(2493,12814752745297964),(2494,19361210896),(2495,12814752743973420),(2496,20438914697),(2497,14522669627949),(2498,20708925582),(2499,20486871340559),(2500,16040144767620),(2501,17693180533951),(2502,4618312384736426029),(2503,1182883326286264049166),(2504,8988608281543842),(2505,60395175),(2506,310071218169265385156247110810),(2507,1211254549441022972242100),(2508,14592727393417),(2509,28369562253),(2510,3377775690885187002919),(2511,39202081293),(2512,23795670665),(2513,13012186778249),(2514,1163827537165161576342153),(2515,21380013195),(2516,8988607600222882),(2517,6626779440642093),(2518,6238580965450381),(2519,16386423317052),(2520,15697218472580),(2521,3176526757372381197),(2522,2051487103507346297478),(2523,4439367835569164935),(2524,21381067406),(2526,14039614823044),(2527,2787496765994035334158),(2528,2787442124183145030158),(2529,17474108324368),(2530,2365477294646656792623),(2531,9024755130270882),(2532,34020374701),(2533,3536599571182667785),(2534,31191305352),(2535,14114511200901),(2536,16451657373322),(2537,4566454200288515226),(2538,33730407566),(2539,6885977045511994415),(2540,14038137638532),(2541,28642208404),(2542,67239583),(2543,8811378329097375),(2544,3876132708717076),(2545,34426189013),(2546,34426165933),(2547,171823),(2548,1182882868545022357039),(2549,2290824721524350484),(2550,3091922545385173437460),(2551,11759150042456590),(2552,595841864647958121852769412),(2553,4457804239188886690),(2555,4620286977173972626),(2556,20304695940),(2557,16797136160921),(2558,14595962014357),(2559,62750375),(2560,34426707155),(2561,17626468281511),(2562,1737170469836129591343),(2563,10915890115400217),(2564,32932976805),(2565,16386834666666),(2566,13449243305475127),(2567,48053775),(2568,29581740187),(2569,2143720649259030746248),(2570,7296999017226894),(2571,1182883607760434654767),(2572,2310319202811289102),(2573,8918854247750298),(2574,8172963624942109),(2575,13766081188486),(2576,1736990112672209195556),(2577,11971289486223892),(2578,3391712454533980680),(2579,9024135441238660),(2580,15691842144905),(2582,17418833472196),(2583,32932979365),(2584,17474107523613),(2585,17482429031023),(2586,13836275226757),(2587,16042700419222),(2588,17281662946454),(2589,28639849108),(2590,17488621142625),(2599,8882971787452497)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34294,get4 s34294 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34294 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x463416703589ee2a588f60594d332bb863a9848d329ef42cf025a6b50b1c2c60b392bd5f0da4e13c9bf15efd9f273d84967b257b76c484f278357b365f8e495ebc092021828d5e4c29a02082955dfd30e98193015dee63656f577351f8ea251c57678a5888a5b9573b081890a2438a8e999573358ea2f55c8ca6a1d3571f0dba7495c6c15a3c657171999e355c0d6f25d286565de56ff20f96dd5bec0625b756e7006802e07356df02d8baa8a256db27889e62f556d378285826d956bf380874d592c7c659256bb2988a6a05c56b75db96ae77c9d661619e555abd6ae768856275256af157856e78456ab1f087c6240804d5a8e7565a8850613b9c815a8c5129d556973748e493c5c6263c556731f087c659c804d58bc15a58b5673240987a30e8905595c69a3c956535aa8289593cd162ec8d1d592c7c2241804d010c0425f056472a2a37a849563f9b0850614284da6ae563b00f802207354935249ba558bc082073562715c9d3d588c96e9e9561f02282890d9dca61369cc50d5c3669ac8355584c03200683114fcca3657953834e093f1583c0825459649525da6252555eb222a379579caca7e7a27aa16554f2b289b5542dbee1429a45535ddee1429acd534c4f21369a49525d496145a765525da661399ab14fcd3f272c54931369365503c03e00881bd4fcc4e677853e7007a3014f2cbfa65f5383136a2914dccb9a88553676fb84fe6e851a3026a711459c5b613fa305452d16646883e6452535700fa33d4c7ce024c6cace3954e8b3678e894c4c62a34d52e72b18a3242252df4fea3c24cf52d720089b14b0ca3e7e448c72a38a6a06c8206231808e0a352af8119199499e2ca10c438b1318c3a0e28a95137c51613742af0ab877e0c4525b4969c8e13c9a71496c5161399abd495df2a3c6519b28e8d9e3ad92e53a5df562ab48ab1eba20d1a0c68292547fb330a461138cb7601c87d1106ccc2857430f05882190b8c08e1ff41073a58d023a240572848a7e25b8a5e09f82e222a8056041830e5994107106919a09f828258180a2598834e13887fa1c7810611e966d1fed6065a5887a5a68cde2109319041c06225b871e2e3966e1fe80b620c81063b98f5241692de31492d5466c27e0a08a7e29788ce4b0441b09f828258180620d2837202887fe20c887a1c7966e02d847a0418ee63d485fa25b897a132841a18f8311015ca1213880553bcc6fe0c444e309f8ef1064cb6e1259f1d015c8aa284827e0a092c20288372015828206484e20d3838e4af44e322b9715064c8ae58f4057284827e22a82824b080a20dc896e86b82e201593a2495925a1388109015c27e0a092c20288372015822a064919a3bf819e496ca862ce838e0e583ba1c2970d495c38e5bc519b064827e0a092c20288372015896e86b822a7e88eea4ab92661fe8b1e2e39f32495925a466526725ba1ae20c887a1c7925602d925a49952af58596128b1838e58c85224d9419309f82824b0805608a810a05281923bd9fba4ab52c325ba4461ff52af7e98109499d6f20d380fd466d76621e976a2109199496c0b611e81027c788322d787f9309cc2616384b1495d61e5be834e0e392c1470cafa57a48ab0a08a1222a963e61f82e2470827e29f8a5e231886e495957620f9892567828258f871e5ec987e01c827e29f8a5e231886e49992ae6258cc637792594abc0b608a8bb284b976611e85169cf8f5e7f28eee06780fb0f880f9499c71e5ec828258f92662eca12e5d9847a525526729f890262595e631d9509495ca120b884fa47051db950942122aca120b891c209f8a7e29788c60a0886e46688aa13e828258e8842620827e29f8a5e231959e3398dde62348ab0a0827e29f8a5e23188aa20e8836591959e0a08ce63779655470c27e29f8a5e231828221b9696581969220e919b55d958225295850b8ca12297827e0a08a7e466886e23182e25a596065a488a649542e3a1c8a12466828221b827e29f8a5e23185f24708e9a27182e22be84fa56642e329782822a18a7e25b851a13c851661482e25d986a2a04987a0dc8e46240870a4768b39470c4fa4968d06470987e58f989220f9575470d1c258e98822109575496c4fa6239656627925720e9575470d57620e8836591519b28485f27ea827e95291c204284f246651c325b827e29f8a5e23385f20a082de2c887fa3048879466d66613989c5462caea2b98cb1407cd6234d4fff6cc8cde6cf4fc709fa2a93efe64a53e4fb310187266124f7f2b1a0e13daca322844f5b2018f1f2b1949d3c0ccfe1814edb28e886d3b3ccfe09f86053b2ce522b381c13b0c4da08f856691ba2521794e0b8b599f1381c54a9d589c5335d9ee38899f1318ce06382a03a8ab4bf306d88cd2e8c3d250645df17799712dfcc4a57342c70b482c64bf4b67007a1592d3c32a9b69275133e6be13342cf0b393a92c4c3d250e4b0b00881312bfc6fa2ce45df1779d8d25ce0d60dc47a3027a6b51e1c58a1669d911dcdd521699e49) (ReplayFast.packedGroup 6 0x2b1a5fe0ba88ce0a3889283560cb05d85f20a546c719586c5827c5f206d8295127c49e0d294ae50c5a17685926203d928d685c0ee03a9461616d9526858652003584b6128c7231b94f1612d5b231f94fd588d12e82590c947fc96e8614f7744ba096a039471127c49e4c089c650c8c7a0ca95d653e87963dd902e5738c727db913283ca0be07591f751c909f171a6a140bd53e56f82d21e08eba9858e4a70c959a35ca2767ac88a67af4f7753e83823808aee480896e8cf8aca6f8a37e35d962257382ea0bd87ca3e588827db953a566912a4a78abe05f895240b4d4b61682ea8274d4331f8922079a0c9127c49e2714c7b1be9561311cd4e2c6cac2590449f12786fa4c0449f57494fa54f91fa50c930255892025758ac21e58aee0caa1b244a8382444964234e8d4e56f8a4225ba0be1278ebe5738c4a5668ac6269a5fe441a1468508a120338dea2ee882d127d53e0caa0be8428ac21e5a1b244a91125908d4e56f8d423528d3a37c913283ca0c644ba0963dd838248091fa32f984a5668c46127929e7a1a6da07d95ae901a12a04a9581127c32a82f81d61e591f647f9472170844a9e086be31e86522c6849e128909e03c8be5612c38261297f64a7584b48091fa93e89a656b984a56064ef9ae99f1939dfaa23264a70a18371922de3a1939cc5919c04e0819649188c2e6188a011918d9ae08b9b6d907c27e6e142db01e82d9901e35695462fb0728ac68be63e317ca5197bbcab62af95956ccdeee8769b31673d9ce0ed61578558845451c91a45163c33ada3c17f6cbae9ce4d5701e8d5536cd6aa36c5ab30699fd91fecb621fe504f019904d137c14613751eb14591e9043c9f6043571b122a6a94c4ce0e6ac453314c9719064c06206444e322c84e1384ce124c4501f366901d545c27a54550f701990f58f7cb6e929627b28da2798f2cc923228c9a0138b598f1e1ba3228c929a7804e65f4bb72c78bb58f0d6aa9e34fe73ad8fe582bca0282b51eb05191e97d4ca227d45b8f0399b8d106cba61065c2b70a838e6c163b31da887926ac2fe26a584b31f9849852e012244489732384be22554ab22494aa1f782ea9b84973221a149244c32a52f89711f0c7c21f189118cfcd762b28eba8c0ce0239162c7081a0be5e4a2b980eceb6367a292359a03a47452d797f92d58abcd763aba6758a4ca3235f8c0637a614b245a1498a2cc1280f627b0bd89a9894c8163b6620f31f99597d5c3822bb9f5566ccc7e66c6203326a2297d5cda67d561bf03588fe0c361873d9a16b25b91062b19f729ca615f922a7e64d86143368a0927dca141856cbc628461478388e167dca09296d47ef1fb89b183fe06e1a59d5554ec32a52f8aee0e08e027a1a6da2a5953a22760ab2b28d7686f60830ba82b9488d222271604f380a7c53fdce0e3fd8701811cc129475f5b06d81f622484ba7d64d472fd8d4641054033049402281a03f04aa79980dc5f2755a5263448c127f860332048916939514331f914180bcc124d860177ad9ce611f9d897efcc123475fb73049f7b28e93617d5d4de0598a117a1c20699a45af11290ca16b831a075a0bd795c8ca23387e285a5e372848f669c95def2e38c154b0c12a37792c1778c44a7745ddf1e08e49759cc9a7d2502320489164085d4b36d8e0e1ea8105732c4c600784396aedaba81f5cb36dba08277747731dc9b6d720ca6230f5bf38629abb1eb8a0e0f05ab31eb83821d45a630209c1607059b3079a78162dc54a0b3855162bc0320c9a1fd5f6c54a93885511ecc7b25f658a73ad8d9e8628b39626cce67905857822a1b5614d8523379855625ca860ed589329a83b5623cdea2f684a1621c20697558830819f7933dcbe233d48f724a88f523ecad223e587f21096dd238cc76238585b880820e014584b079a7dd60ec1fe03858371eba29d60ce79e47248972258c3d604ca3e04a9e8557fc0867ed813157ce50e0a6551f2068cb9546c01a9ec550f547951a57c8c72543551f54795fd546cc7e31b9519591cd96a0b47472a28a8e1d14dab34a9c5a5914c633188da95ffca6686357fb3ae8d1d5fcc0be92457e30f4942d54ecb4a01454c78499fad23cc8f24ea531f3a99f6d23cd5965f883d223c9f8e50b4f971e0931d23cc6fe3e588f22aa955e53d942e54e97f284594c543fdfba43f54c757095c65f795ca1e5a1b244a912e44d91123dda09604f964251b844a17194c61af8ae21948cde12848f355794f650ba3c69b995ca0ca88f2271a10a5fdd7f617ca52606d870a9454f9755794f650ba12257297fa271a3c623ccd961e5a66a51b81d6081844a16e95aa31f85ae3e78f9683c8ee282591324328e762738a4e23c57fb1e0a7ca372931d5fde5268039d55089c0d608957f31d895c5244c91201348eb31f88e95fbceba9708d1e410888e4f257eb069a0fd5f8d2fe0f893a95f7d5c63aa95c15f6ceb686057d704a92c15f4d7d273a851a69e57d314485166c1518f882a40128ae18604d48f728a80f6)) (q (ReplayFast.packedGroup 6 0x7b39ebe33b82723178c22783949a06d9241062c0620628191215dfaa7ac41c77af81c66c488ae4e841f31328439071d3ae07c885609f82867af9b8667c81c614ea21e7b288427ea9eb221c88a64ef41c767c9cf607184ca1399e0e056a2360739ece026904e7ac485707c93ae072852614e9e0e73d8b8a8b580820709a620579ebe38288567b2847e5448cd1215debe4eba34a2159eb224188a64f189364934e0b490894e4d04b8b072853a13281c67af41f379481f28b59b862e2822a7af8cee3829cf68d19e0e7a48f81382de52382849211d9eca9089d99382de527af8cee3828d1e4d44e0b8d29eb222993412e2c1f28b59b860209e52070815a78385667af8e0a49141f379499f22e2a3467839e9202581f27af8cee08a8ec21209d9a3d48fab6e18f8391b85669094f538ea8f513b0de5267c8b8a8d19e0e7a4809607c9ebe33b822a3b09b863d4a3aa76680b61579a0217988323eb8fa63ba9fba040800612a4f537949ebe33b9ece345856a4df41f34eb81c205081526e1823e02ca46e159924e3e38f0e07c891a7af4b8b67c9e5273d848e13f905a3d48faa2e24cd32db9ebe6e1802e61a986e7b3890a33488de1669f3a43490ce4298f821ca9c1611f841204ca7027668a3e0d7a2be09286f24a15c172e98bee20c9c15321c8de321407b1f4807a70c52732299271680dfe68be9eb2019a39643d4b8b7949ebe33b827217b485b330a3d9071dcf667c986e2e29eb202681c65ef847a400885a2139d9a9118bbe0438dc268041c70268b7a67c80624168f5e3d88eee3b79076071a1962c78b8e7b288425c6810276680ae11a619702699f2865a02220c8a2e04080ae02c80b66e19d9a1c79f923f141c708a894e25881c681ce4ee3174b8b73d8b7a67c806261a986e20e88a643d927281c97be11e90c23d79d9a9bd842a2ef9ece0438cfe5db846a1b480de2e2a099951c25a7af5fd30528c2270c8c5e01a9fd1950c2627af6393052a39212c9d9a1598bbe7cc9b8594ac252067651f2eca12d93bcc227835fcf0679fce9bd418f2d888b206362f37af8d1e229a2f18bec84220e9eca8bcd0027ac53db23793d9883c47e7b25cd73709cd587dd422951958d851d56253e844a51c60fb51c95ce17194f9832d59a56f87ce560606b4a795ce1769471807d5d61e69561607c47a511531703a931557dc08292d55e796893b9522c48249053f74db85ca17192414e1e5a24e14e0b099824e09c8e094f7c48611d84827b2a4ee73d531703b9489078d23603c9315077c1de07893754e1d3f64e18c764f7551349b9d992dfcb7e574549368592314d9d4263129439382db863829b112dfcb7e566526752484e64d951f75449425443e75a2ce505f372a5fd3ccdbae1459a4d311c48271f4443110834a3118d437e38b39311e06a110449f1e5a1b1110d5d6127930254f84425668d4231194320dd910e56f82d28bc8f2a3cc82227fd905e2ab95821be95620c8879a36583aa39c81d631a9f4a56b81ea53e510f5668c56574a33e4434c4751c86fa5588d968439e86311a669350d25e12784ca11081ca566930235095d5443cc525734d430ca929e06184ca8439f8e82f878e53e956216f8d9635095ae083947217d8462399c44a6a346030ba9be1110c49e5759302110860250c8e021be95621e68e6683295cd399d53e1328eba410a32251c84121ed9d011b1c88a956a0e1180c4424c095d6127832a1b186021be956251c8d96843a0be7a18c471e394fa07595ae16e844a31f8adf83e8e71180d53e56f82d2399929e05e8ab62bb8ace1328e028439f8e1e394fa55885be3658ade31186026079aee3489c112b7d05641a9ff63cd95f62b74e673ae95ce0caa10e7e3a0be1e394fa55881d631c9f6e44ca0f247d4c474108d3a2638a1a5608c1226fc5f634746c74c0832a110920247ea27a1b194be6f882ea01483829b646c74c0a27a12784ca28d8442579832a87da62a813929e05e8eba9789b0213286021b1444354f930257595d226f943211095be311910e7fda0d231e444326f849e132878a4c095d689e84ca441844250c953e53e879e1be87b697c947126fd5d65748df254f926656fa23e31189be286910e5609ff63998c6a97195ae31f94f9499d3020ca8aee12784ca1e2953e48091fa575896e28d8ac68bea14e4419472499841273d8dde3728dbe0e0a14682fa06e284a01e53e95ae801836288362fb4c0a27a28d832a12784ca1e2953e4a7817a441844287da51e69b61f72bba2fa87da7a9947c41251c651b0aca2f5945c6fa4a2650f0b495c589de2763138c5256862775768c5656761871be941940bc17a06192911b1e10e1c29495127c49e0f2849e27193021be86c689d902e573a18657562771b195d68cf86fa573a187558a0cb51c94fa2c6cd967db8fea84046c7575953e5748c7a2b0920247e83760e883221e68d96834925e44a912e44d8f2e444a0963d18b1a0ea8d3a35381d656f86c60e7817683295ce312959a) (ReplayFast.packedGroup 6 0x7b28b622e99faa7aca6c60198fba92c84327b486763499e8118dd9f200081c622888d676687767b28b621229faa18d477700081c6887a4e5115d9f273d84567669ece11e81021459b121328c1e1dd9b861699ebe3328c851ddd2ca0004623026899d115c10273d84e6783851667c84ca7b381c61159eca33086226e19ebe9758d0a4f6463767c885a7ac46236c4815a1318b327cc445704084ca1399e0e1459b1205684c62cc8c3a7b381c661a986e1c79b8611aa4927af904e2379eb222fa4024dd85aa7a941037b3800207188a20409eca1fe90b242e9fba7f0845618899f218d9d9a1a39e0e1ca8c266e1814a6c4853a545468fa14851e2e68b9e7b49eb23b4920a70c4637022986a61b88d60319e0e1ca9b860a09f3292d813290a833228f8f65188c4567b381c622887fa4309fca42e9fc24299e167ac8622766971a7af462300081c622888d67ea9e0e14e9b12052805a06644577b381c622887fa4309fca42e9fa242c9fba0009cf606499f21159e0e1ca9b8617984aa6c445e701b863512ac0be3f1a5c645f445707188a21fe90ba7e89cf606499f24309fca42c93220008456766847e9cfa3d26c49b861499515115dcf606499f200081c62288f5690a84266c4806e445819a0519b861b4a7429b24427149a22d040dece00081c622881028878b926c4842667ca6baa149e0e052a4227668c263e39fca066819601a807208a9c327aca64e8dd88622b1a0ea04e4427000a21e6c49ece07188a201684262e48c1e235851e766843a8299faa0fc8bae0279eb270c87ba2dd869a19d9ed2106de823b48d2688e41037b3800207188a273d810267c82166c4806e1068427783814a0668ef67ee872a12a9b861c7a789106c1c60009ece04099f20859b129089d9a0c39b863c49ebd0c3c28202f830e971a17604c421773d8b7a228a6f278382162de917e20c88627af9eb29bd807e3b587d1040dcf62de9ece0409b12109841a766442701881c6228847a8e98f5e7f2a529106dcf60188b7a07188a21c79b8608b9fce7af41032de9ece0718102783841a766a78a02d847a2eba682115441b2de88a21c782176e1872a3e48ede9bd9ebd040c00214981026079d99040c002149871e6e1976e1b79ea616a935d01ecbb290c40030409e5207188a22199eca3389ebe34780026c4850a099807a7b3926e76684864d4407b2d887fa7f390c20019fca06540037af88667b28b627948ce2000810207188a201e926e76684862ea82161329e9261e9b861098f7241d8bee20d8855085cf523c29b86783852e61e407b2198d1e7af9e527b28ce20409ece307807a1329e920859d9a121857632195166e142177b39ebe0719f961a3407b7b38c1e5aa88663479ebe7949eca3388102000808a0ff81c622887761fe815209e80be42c8ede01490723ed807a766848615d9fda106892e179407b02f9ece02288a261a986e04ca4b620ca5c628f832601e82168af9eb2188a00d01ecb621fe90ba7f0836201e486700081020718b929ae88662328ec28dd486704080025ba84ca2e49e5207188a206d852e7838c227af8cee892a4c62199ed281b9c322dca3763179eb242e9fc24f8400379481c62289cf613f9ebe0009eca2e29b12099806e641a3dd2e2dcf679480027b284923479ebe33b84fe04081c62288b8a7668f526e1827a3824f0b308855e893a6e9382c2764944b8b73d9e520008d1e7af8cee04081c685d84fe0318e0a2e28bca30c84724068ca9382c1020319e527b284927af8cee13f81c62289ece1dd841a09e8cd320c8131000de527af8cee73d84fe2de810207188a20009b1215688ca099806e8dd819e7f38ac63c29ece2338ede2248c5e308a23678340037949ebe33b8102071a17673d84fe2de88a23349d9a11d80027b38f526e18e0a7838c221578c5e42c90ba7ee9fa212a800647c4e0b38298793d4ccee093857260885e64e38b01382c1c606d8c3205684067948476040986a61b80be86fa4369fc886645a935245fa4b6284805297e836234ba011000c47613f8b7a9bd857642c90ba4c89fa2521800247c4cd390881012e2c54a4da47777b39ebe071868f6e1a5d64f641031a399f279481c62288b8a6c4805a14282560678efe3c290a63b79ebe2328cee0298b0233481027b28b62126a3ed040db12142805a07188a2095819e3c28ede3bd8efe3ba9fba1dd9e0e0298b9e61a986e3829d9a02d848204088327f8a6b63b0e4c69ed4e0b0ff8b9e1ef8c322ec8b5a029976e9a6a00e0ce9f8a78d8dce3844cd37af9ece9bd8b729a59ed11ddc50a308a3927b28ce21dd4b8b1a39e522e284ca7a4949a7b39faa7ac8b7667c81c622897aa7b2849a216e6c6785a5ca2164b8b7949ebe33b8b8a4da8d1e5ea868d2e2de5267c9ebe09c8cee1a381c606d852e4949e0e3458faa67c9e528ea948a766468f67c9e5273d848e01881c622884fe47c8f5e7f28b8a1a39b112e2c1c62289e5273d8b7a13f99f2018848e47c8f623b7a6fe))) (q (q (ReplayFast.packedGroup 6 0x1459b014ddda9608e9b5d4dae4f622b88a66bf535f76299720909b5d1e1c7867649d3e1669b5d45edeba780859a1639b7a1c79d891e1d17a1e1858e6e0517b78285a66d950c378084e67394fb37ae85a66de4c6371884e674f45ff17f8c62000989a4ec45ff45e8d1e17f92ca326804e3019f223ec935e4308c854d7cc92326804e3018c8a3ee918e0b34fb34b28c92326804e301a08a3678c8a3818dd23ec517b17f800245e8b8a34792733928d7a2ec925349492714d4d5a23aa9599445d476445844a559534311e99ad4c5ccda79152e39189ad9318c00233a93b23188d1d49cd2723924047011a3fe0704c635a58c614b2c3fe1018e054a1cd7a925527338197da3c952531018c325ec4c63318800233a93b1493d3f64ec4d370ffa09235a867634d524700b801e04d523f22c9a95318c5fe0008b8a3188e8e347518f19da5a542dcb9a8a48dea276918d3a3d0c20ffa1c632490b63228c863ee8e8e0b3518f3ea88ca2b4918d318d23a0008b8a87185fe38181d2526a60e75594e61cb92364cf472f326a20a860872e38384063248c8a2ba8c0642d8c6282d8d662b4523b4db933e170924948dd23611d848673a5237718849276351f376288a6761516b2cda72d445e64a54850d380a85ce51350cf9a59199430cc9a01383fe3018c928228dd231850a748f923a3a8923541cceca1f39779402d5ae3fbd5ba3a895b53eec3fe35aa4e13edcaee9f84fab14b94993e0e11a0f14f739e192a53d9cbc232e4f57a1e9201318cc9a0138c923228fee3ec8c613d3c02e1314f0b862821d157cf0a6d9855e6d74f0b15996253c0d86651096c917fcd1617f80027928cc64ec4ef74ca81de4914ed78038ace3928e52938a18d3b4c096067c0a6234419706580060674ecf5289fc504ec6fe04e4ecb98c9581396d5a25698ea25664e0b7659d862609bd108fd8da22c99dd08dc23e63682366404c87154963e271423f08f825668c4c2704c813a290a76d2fbc6f61fe4b8b4eb93b63a893b92e1c48665c4b83126848276340ef2e0931603b8ea25234b834b68ea24b84b0f618984e260970d219ce2267b485b90f9501215c26aa1247fb2ef8de673547775b4856a1599b8117fc00233a85fd18dcfb617a45ff34593b1179c5e6651849a73a45e7124848e6794423a10848e11d9971106cafa57343f320d92710a8cb7a8e79059074e34e2e0419b0669c61071e1263b2419b13f9d51063c23e074410302082869fc407f20c8c15000c10200081c6228807e7b28b6201d9b12066818e67c9ebe2328cde2e79faaa14a4c61329fd2783418f063819a0718002040807e7b280766c488a2016848a766a3aa235a7fe6e19e0e7a984f21dd9fea9c3418f06681c6000810201f9eca01d8b62228818e67c926e0229d9a2ea9ebe2328cde2e79faaa1484ca7838c223208c5e6e190ba0a080be429813220c8bed063c1c6000810201f9eca01d9b122d8805a0639d9a7af8cde096987d063c1c6000810201f9eca01d9b12066a3aa53988d66e19e0e053822e0639eb21bda00d066c07e7b2810273d819a5ef847e544419b0718002040807e7b280766c4806e14588a29cf8f5e7f2a54206740772d888a21159e0e0fd8c2201d9cf6025853a92c84327ea9ed27ac87ba05199f249b9d9a2ea8419051dfaa7ac9e16402920a19d8e5a70c97367a040771159e0e30888a2139814667c926e766847e49b9d9a2ea845678384e63088b623209b867af8cde31790ba7e891f201da74270c41472d888a20648f623b78c5e3379ebd01fc10200081c633f8bb20fc9d9a0a89b1201fa12e1fe80020408b921f69e0e13c814a07188a201687763bd9fba79f407f10881c600081020fc9d9a0a89b1233f88a273d851611e99f201f9e0e1558c221798ef67ee845a6e1828217f407f0fc9d9a1089cf611e99f2071800204082a26c4806e1458bb233f88a25a386366e19f4e02e8146305819a2e38efe01f9eb118dc2821814423071800204083f276682a26c48bb233f842273d8b9284b87da78386361fed9f221888c918dc1c622880b601686363bf87751f6c51e30c9cc91ddc14a13c819918dc8323baa61a7af4423071800204083f276682a26c48bb233f88a2145806e9cf8f5e7f285e60679e0e5a38f1e7af88ca096a37667c42a38879cf6108847a18d99f101fc07e0a846370a18f01108e21e73d845678384e62ec8cfe3b39b862c38f4e416842267c9eb22189ded115cc3210943f30408bb20008cfe61a986e539846a03780da202a69236d8de678d43ef67c828618242a37f09fa20fb87ba2e187da005842a25f82a20b0863e9cc9c31040dece00081c62288c1e04084ca11583f278383f613c84e66c49cf6887a4b28ad96e27b29ed27ea8b5e2e987767ac43f31328c1e22886365baa2b65b888d67ea9eca2d78b9a7669eb22e99ed20fc87771ee841b48286761069c3118ddcf6145a6f26c4445704084ca7b38c1e00081c622899f2115863678383f613c9b12025a21e) (ReplayFast.packedGroup 6 0xf9a1466a5402b00d9222392a24a00d92223928b9a16783fe1638cfe35ea00e10f8872006801e00aa006086a16232597b12cadc2a12298da1e1c38e649458f2ca93be163826e9be459f17d80364888c822db8f623ec87865b1859e3a08aea02290ce30950fb87183fe2e7918e8034fb32ba808a0ff91b69d48d9e433a84e2768c253d8c03617d8c822db922221687865b1859e33f8f72022a24a9fc8f027078da63098a3aa134b6f13292220ff8b6e46d885a9d494fa49e91d2326823a53c89367ad848a4d74c8317d84ca00d92223928b2a8928b6f32f878633f9b922db9a9674f935e65c9d8a2d8805a0528c2222ba52d2dbc48a5aa4b2b4db8b0353e83e649e499f2e48d090fbd222085d656392403700d8526267403700d82162c09d9a783827e6e1858a0a199f22ca9cf614ea4b20fb89c6392a2752cac47a5134b03085828600d899e14e89e20518e4a374982251d49e3641841a5e8499f00d85f920bc6fe2ce43ef2289d9a8879faa7b29eb293683ed085c0361814147732947501dd47651c8ea651f403700d845614981467669ece01d827e6e19ebe30e85a6237890a53c414700d85261158406051827e0a1964a3428c3a887890a0fca72221696ca3ec821661943f35a58d09085cafa5758c7e56b414700d807714985f500dc036887853a025a4b27ea84320859eca7b49eb201d82867af99f2229814501dc53a8879eca0728076342421700d853a025843a2caa4b2392899e10c9faa88783fe08582860fc8d9e1bf8dea48286762ce89e227aa01203892750fcc8725b2885a3b293c66e4977220f8011085c03614e85f500dc21633f80367669e0e73d9eca7af8c222ea84e611f80760fc94463209eb217ca2da6e140370858cfe32f803609f828617c85de27190c22db8afa51540370858cfe32f85f613280362ba8c9a3248d9e43e81ba3d8a6de20b944e5b195126e481023098a3a28480ca21491aa0d88b0120be016040925e2be83b60f78a6a2a18a8e290a76e284a56620b4f6317d821600d8cfe32690fa06e91492c0cb627099f1e2c08f61452e1c64528f3a087514b1778d9e4b68a42497914a37a86fe0caa03a0dc83b60de831143ecc9a33f951a43e808269891aa070a77a46686fa00fa076383874d43ed51a8aa85de4b68a42497832a673837100dc21633f80362e296ca80585de3dc8afa09283de1be86fe0d8a14643e9b5e6f482d245fa2d658987de5de403717d8cfe392998235c9e0606a81ba7eb8ace752a3fe2a08a8a37f8a3a547a56660194c632e803661f91a9547ca3a9e69f925475e0777e85de040a2d69c25dff5319fae2b39c5a8a8421777fa78a7669e0e73d9ece139944e53e89c611e847e17c99f27b2927a0859ebe25394ed77fddfe09f85f21e189c64308afa53e5dff4748d0a304969621696ca3b2878645f8f7203c93bd77ed33e77bd4720f99261752dfae3928d762b38a8a87488c1737c0da2025cd79919561732d4723aa9479722d36a3748bb230c84061ef8b8e8f39f221c994c9705d01a5395b7f367a6616beccda3319ec1680c6ea78d59df0a1808291e590733997a130bcbb232c8caa9a48c2e854a0195e8d7a2678458f7629e021639eb961fc35e36e9011619dd9273b847a67a58233398cda7ad581f3398cc67ae58072cf8bc2a1c80c2935812d5f2c88a8e853bf66593be67a57a3739847a762573773b84e6782423b67898da08e99013eccfb276241e30789ec26df85aa7a850a742999e95bfc0d23f1552378184f26c154835dc9eae21099dd167c59e548523f48f93c5318ccbe5209eaa7ab9afe76199de4f18c61520ccbe21c923e5b28c9a5209eb60049d8a6c08b6a01696fd520d772520523f21c923e55d97725cd9eb55dcc83620e99e55cdc0121229d891d1cbca30c94e611aa7fe1b49d4a1d1a3a232e571b3968f0a4dd92915bee10622b96d14ddd3765b4823a6df847e6d356d369b847e6c14c63016987d2dbcc624ac9b92544858a2db999609088425be50777ad9ce612599e12c0cede41d8bea2ea91f22c056c704296c616297a15b2d77251e41932ea81915aad9021629995167c59e6d785866d9459f167859274f563f65184e6665562745f9f7a9b755236dd9d821629df9544dc8a718858a6d3548f77e84e6737523f4f1948e48f54a36bf84f277f548f4f1823e12288b26c14b572908701078c1e212599ea64085aa67641e373b9b4e16a9cdd03bc1e22d580ee51e44bf118846612fa6622c7a3254f6cbaa2db8bea8a9a399177d3da177548b68c85166d3548773785166be5443118846600b98054fddcea1399e054f6d3da11f848a65152b36d384e66d941932db84965f28191429d9961ca9901078c1e242980f698c92b1078c0f203aa63207853e366599ea16699014efc58e65c52db4f8926a4ef92d94f8d2d20fa92614f6dcea679847a7634f6b25b8f694f1deae677848a76153bf0fa94713a4e8022baa4aa3a489e692f538f6a58516718522315592214dfdce6)) (q (ReplayFast.packedGroup 6 0x26ca50d04ed9ee2dc8b9232fa6b610e867613299ca9698d2667a8576307909a18d405b00a85fe016813a10a99728928e4a12c9d9510ac02a04e9d522e08c123748e4a10a9d9505ec38e6a5413b016802a05e8d1e9ae8c1204e44b338895d2085c3e64a9417b17f821605e99ae1229e463048dd27938e4a10ace224a980f2562421702583f2085848612099e60b386fe9a588664789309085d9ae1229e460b38c121bf9a164bc80f2524417b121848263699e62e4a4c61e140fb29aa821016c02a03e9d520169d8903ec02a5e981d28ca803602080fa11d98027918dc23048c2503edcae739805b2be82764a74037108934272b402b00d802a7669b1210a817a12c84de73d822a51d947208584ca1479e0e513814a1629b860a099f27af805a03e88ae3be8ee5085c9c60858c4e51e44df01ba73e3d78eee51c80fa67c82826e184de7af40fb08a800202d80f912cc42a00a9dee000417b10a802a00080366c4817a17c89c6145818673da4e6519417b32f842a00a80366c49d9a1ce9cf616784b27b28baa2d88bea428909240392622d8800205e817e1a3a0711ceccbe14593da7b28c1251c92627af895a518459f6c499f2951926110ac03600a9b1276680021678b6e67c842a022873a0a09b867af838e3c49c327b386960d8a4c699c87022cea19e9a4473b6c48b6e31999f110ac02a76680366c4859e2db99f20009cf6145806e2de847e7b28dd218182826e19ebe0e391ea70c8efe5eb83627e8842a18f873a826459f00d802a6c49d9a00087da2eb99f216787da319c08a9fc808a000838e4979c329d086960d8a6720ed4baf0008c666c4459f17c859d2dbc00211e848a2db9cf5167d20a16744b332f9d9a33f8b925ba9ebe7b3a8521328bae3079e0e9e2814a12c927a53e8f9224da415319c48a2dbdeca2e4a4c616747db766800273d847a11f99f27b28cfe7af9ece3c49b869d0859f0e39c310fcd286392430f8038d8e86b42e310d84322c8982900ac03600a82e20c38e9e16787da0fc8b9e0ff87be0298d9e318a84e7c88c668038aea607a01a7df88621bf828e0ec8b390fcc02a0c382e21f68b9e3a783fe1ef80a63678c62a139f2216783f200d89e22dba1b5318ca3228e9fe12dbd3b22e78e9e3678aea319a01a7df8862573828e0ec8b2b0f49435278ca6681047db0fc8036232459f00a8605163c3e657343f300a830e05182e200d858e4d4936a80386f63ef9cd611283f1163c03600a82e20c3959e4daa00e1bd91160fce106762430f0b8802a00d8e4a35e8ed6803830d0fbd4fe5418ea653e430f3748307608936a56742e30c1802a0b88e9e367814600d88ca998830e608841a805430f2e3a01a21889e10c1c02a0b8814600d8306608a0165be959d0c1ce9e36783060c38b2a567430f3a7922272293510c1e6623a742e300d9222101802a39282e201d8df686e8c32467947665f91a660842e303a8e4a35d8dd21679822470a01500ac02a0fc82e20c1851e59c9faa2ba84063679b7e9d4a1821f68c9a42d43070b8802a00d83060c385f22719b7e61e8c9a9b9948a96f93f90c3ddfa0c1c2e22ba83f200a840600d830617c967230e901a0c388ce2978d9e9d4a3c21778c92326971e629430f271938e101858e112a7528f0a016326987a5be95729b9948a07a941d0c1c3060b8802a00d8e828718406367a7528f085de326a1763c2a7f29c243070b883f200a80368718406367a7528f0a01632696fa5c642e30fc802a00d82e21479faa0fb42e30fc8b8a5b2802a00d82e217c83ee30e885a271938e0c388ce2b18c6233fa2362db97d2007803e1bf847e0c19c2e6eb4c6317c89c64e38d0a9778c06304a37616888065e894860288dd21c98afa1ab9bc254f430f4e38b8a3968c620618cfe5b442e300d83f25b28f723208f5600a84063a082e233f85de805a1764dda4b605880be9d0a4d27cd872694142e30fc803600a96ca3dc8c823a0885a2328f561018d0a3018c123b28dd23cc830e8dda1760b88f022b1a1423094f3303c88665e8895a5744e8329aa1d5320cb8a396817e6a596d233f8c610fcc02a39283f214796550fcc3f2392802a00d933e35e8d76516946e0b49dfa17c8c3a271a5c23cc94667d99369167d36a1679c5a8894b6f4e385f233fa2365f493e611f9c2e3cc43f300d8b6e0fc4c632ca8d092dbccfe80580ea5be8afa5664b2b4daa34a167d7a2841859e11e88ae69b459f22b98d903adfae2a2a5c100ac03600a922217c9faa23289c6528822a0ff80ea0fba1c6367a7525488b6a8f08c624da96e28ada2921bf95964bd93a248282ca5f0458f5408c5653b43ef232936a39640eb00a85f200d83ed00addfa1678036488802a022a4b602f813228f8c12a138a0621a86fe803402b00d92220ff802a03a8cfe3228c928718b6e8038d6a43e40eb00a803648883fe8f0402b00a80364888b8a3dc80ea33f858e2caa4c62e78b6f232923d163da9665c825a76240eb21693be03a977e1be8252) (ReplayFast.packedGroup 6 0x1a38e9d011c02a01192220c38bca11a801a0fc40ef15d823200a8046488830e2f2846a037801a539a3aa49b85f233f83f203b457708c802a01192220c38bca11a80da03794e68ea926e58d999658c9902182873a6798cda15d94fd1cecb92202460b49ba3aa64085f208e927a15dc592182423300a8046488830e49b89c67ea96865488232528883e4da88ca21c95750c3c02a011922215d87860c39b7e3a7430f4888e4a03a830e0c1457715d802a011922217c968634245771818d0a011922200a8bbe1e1873a90c85751e1c4022ef8b921c787c26158e9e899a12672097b11cec02a1c787c201192222e48bbe100a262016801a1cba6b6392a2668499c8235b457700a871e01193e208e927912ccace8994047011802a12c926e15d98221ce457700a84b22f29f3212c802a49b8bca01184021e185f2119846a00680de5b9976615d87be5e684322c88cba48986f22ce47bf27193f658f90c2210868e9e68ec91e1c4b232f802a49b8bca0118402119846a17d803a037951a132853a2289dfe1e180ef03b922649740ef1bea79a03b478749b999665199023088b7a31790b27eea3f6182e7fe67644b3011860a6be95ce1e1828612c47876be873b51d95ce17e853a1a9cafa41d460b0118d09106cdd639242430069875011c02a2efa43200a871e0118cbe1ce981d011c60a27186a600a871e1e182426d9804617c841a6de404700a871e6e08bbe100a2625dd801a5468e926dd804616588591e1c02a1c78cfe1ced4e630b868f1be92262ce424309085f21a395ce2be9179090c60600a871e1f08bbe100a262006951a011872e090917a9d488591cbe7223dc46a71a98cfe5738afa67846a788799462de9996308860a271802a1c790a64f88f923b78c5e228868e546a2611a3c5f253f460b887802a13286a6182868e58f460b0a199de30486091a9ccfe17e468f887802a1c792b243082425cd88de132871e1a38afa56b9766898468f072a5d64a5463708d92e117bca0e973459f0f483e250da7724c1458f0f8923115de42e77f455f14ea21512cc4b24a8455b78084f26c044df08f92a112cc3e64ec446f37d9fad08fc58e4ec423363684f2665422f11b83dd01ac0625b39059016c05a6c0822e6de405b096824268c402b00a805a7669e5201a82327b28ce2121947508cc02a0169d9a01a9e5208c947633b9ebd08cc47612093de73d99f218f8b92892a4c619d9ed270c9e82349823220c88623559eb101acd1e7948c1201a8232511823e67c9ebe12ca4ba1569b12154808a9ae88ae3d49b8602f816204d81320e1919e83544b37af9e5245f9b863d488a28bc423f304823201a8cbe7af827217b8fae7e89fc241690f673d9eb27f99fe28038d861a5a5fd08cd86e61a847612093de73d99f21bf808a3798dc203dc136032c0c2442406b132850a13f9b125ea9cf5016c02a01680ca01a80f506fccea62640cb00a80ca347417b157a80904ec08a92540f751d8cea4c5406b016802a032806a2ec81464678e4a35e925101ac06a51d40cb016802a03d80ca46792725b28e8e0748e065269d561cb40f700a8d1501accea01a40cb77b85fd011e25a01194c5016c02a01680ca03d9d5233a817a48da24a04e417b03d805a05e40f7032805a00a81be08c848633a92368928e4a03d9ec508cde4633682328ca41bf032805a00a85fe06fa6ba08f86fe33a842b4c183e2573423f03281be016802a62682338928e4a03d9e4d06fc05a00a81be11d8cea3748e4a73c8e22a279ce506fcdd23929e4e388823e7908ce6580419b13281bd032c05a00a80ca75499722e0817b00a9d5233a8dd204ece4a76580f738895d9032c05a00a803603286a6121848267940cb17f8b9293180f61209926032848233a80969a58e4a21995d903dcb9293185fe6ff813a02582ce9a583f21bd9e4e7358e221129501032c38e636406b3319e49016c02a347817a00a80ca0168cbe4b2819a2e4a6ba18fa24a03da4c619d9d963219a966f49d6a388806a349964e345823230ca34a23289e21ef8d362d6419b074819a09e89c68279d8a8d28afa47c959905ec02a0329d5201699721088b822e4a4c66f4802a17f8cbe03d817908cdd967618e0a22c90d903dcb9293180965ea82ce14b81b69a584ca18f867674f9d9675a8c223888b723498c5a42e90f2356897e8088e09032c02a34780f610aa24a392808a00a92ca2e496ea9aea4c608c86763048de637086fe04d803a03080ca3f98f6a284a3762c3977910ec2ba835442b00a805a03d843a11d81d248d827a3459ce65928afa374927210a9cf110ecd1e10ea24a7938e22392823e574443b074827a08f8d165928dd249c9e4e10ace22574423f2be9e4104ec38e6b640f7016802a00d92ca17f80f612184826798dd2392886604e80a602588ca08f95a104ed5d2121848267992124858dd208aa6b604e86fe0f8977d03dc5fe66b848a7918b923048de6374a4c67938e4a6ff8e2256280f64c286fe8039546)))) (q (q (q (ReplayFast.packedGroup 6 0x62b4b2b12296dd0d5c0860d5474338587412b8c4f24ad4abb1e599b1059c9fa059492383d909d231ce9a000437b222a296838837e0de88c6014480b31495991dfcea650f477b2b39ab24108a922788dfa06c9102846a75a5fe46a729a922919fe2ea1a945af53f950653da83253c43eb1df83ea57486fe19f83eb1de83ea16b95d51dec6fe1de85ae0f7477b2ce85ae4c086f65588df236594fa1e5877a3dd8e751decc6a31f973a56b45af1bf8b3a1bf880a1bf858e1bf85ae4af86f64e58ea24db879686c912e825892116bcea235083e24bb877a27192ea1e5a1b244b9132825a0f231592f629492fa31f92d216e85ad294c2066208a0a82f4a2b17c81aea1a4923a03933d243e37224f92fa4bd820682748af459a3061459aed219dad21459ca5215d4be919a0d5202c3ea4ee83e24c347ff7fd931e4db46a74bd86a64bc43eb1bf83e91fbce2266247db96e91911f0ca1690447bf506844a5024787101a246435477794e88f11d1c72e2ce473b24994291cbce9a9ee43eb0fa8b391a3c95624c868e4bc43eb1de8d9e81f87ae0fa46a70f98ae248c89321a3e0ba4be468b31293a119ccc4e4c1463724c8c76421463328b9e35163c0de1639249182c95a253957517fca2e1fb457b15e859277c45e70b4a7d5167d06241a90323cd88b6294839d15fcd964a2456b2ae856915dc47e663456b1f38a1a353911e261456757993b1155d7ea23244df7fd9f6e49e44bf702834e67044b3612a86510ad43a1e695690fac3ea8a744231f98ed90fcd95264b864e00343eb61e86724c4430f0c399110efd8ca13998d10dbd3a649289224e8430f63d847e63c430725292910b5d072396418f520818d0a8c0c6290a76900ec03a24f891a55e424f248894e56b423704a8b3900ad2a200a929d08bc27a9b741c78079431037c0de08b418f7ad99e220f9ea903fcea248340ef0218a2903ac8620238c161ffa3362ed40df0fa83dd018c32a49740476939afe2609b0d00ed58224595ad00dc0361089d5100aceaa4a9400300a803a00080462359e520188bca8ea9c16539a4326e18faa08d81c649e857a537a3d67a940632359e527b38cce01894fe15f85827a98ec66e140632358d15000c046000803a00a9cf62de9e5213f80de2f2a3aa03b9b8690c8cbe67c848e018818d037de527b38cce1a29e52123849267ca4227b2400300a803a000874603b407b1459b11000c0467b3802a000944e01e8cc231c9eca51f901a5db407b51d8d0a7b3871e8989b860379ebe24388de51a40030119ece00a986e61a8002330807a7b24003011802a000986e61a80ea5efa43290a8bce1b99e360db8d0a10a40eb61b986a01ecbbe5db810e03f403b01e8046783802a03a9ece2f2846a00e801a8ea84029ff9b867a983be16481bf0e9940903fcde668040eb3329ebd016c05a5db407b0119e0e00a807a7949e9203aa3aa6e1856691b9fba3e985ea0939ebd03ac07a01180027a489c61549e52783802a7b3856a03a95ce06f822a06d85ea5678fae3e98eea7ee82d691b80060029b8609e9ebe67c83e224f80fd06fc04600a807a7a489c613780eb61b986a3438bee62d407b00a807a2f284669ff81bd01ec07a0119e0e00a9ece0a89b8616694fe0119ece166800203a9b1213c89c617c8b010a8d6c23b181bf1b4873d03ae21e342407b0119e0e308802a73d84e62718556152807a2f281be406846501ec0467839cf613989c615285562de8c2200a9ece01e8c5e22880ea53f8606166a41d06fdcf661b986a2f2926e11a846667c81be5ef8cfe9a4805906fc9c651d82a217c88a254640eb7839cf613989c6152855617c951a8988d0901edece13990b27ee872a6e1827e1c78d0a181404701181be0c1807a01185fe573802a6df80ea6fc8b290c1c04617f807a5738e9e00a99820f8859e4c180d21be84610a4cb322d1985508ec77672c41e31799cae66b849679141c78ea829101ec046347823a011802a8ea81c632181d201e8c322e49c160a48636078a40d071c02a08e9c1608e802a30181c68ef8c32539a26290380da18c897636b8dce78d41c700a823a8ea8bca011a4320a6802a898803a00b823a2f2a4320118e060258c068ea840207196ca3dc8c122158eca03c99ad08ec04634541e33dc8d6239240eb406a1c1016cbbe89880de737404700a804601680ea03bcbca70590c503ac05a00a804623580ee0c39afa18195ce51d80ea0a086a503adafa51d802a01194fe14988d6078823a90c8b1e4068e9e3928d7603aa2260c141e36be947600a804653f88d690a846212f81e20369c1d0c3c05a00a84022ef871e908a2625db87c200680de4068e9e392a25a12c8d76373a44682c405b00a80461d1805a03b423b1b781e1016c04614985f2342802a1008bbe1c7a42289887c2006803236c823a016872e896a26612ca3424da929108ed9e267a990208e88de4a542332c78b223d3846903bc04600a9f9651094de2bf404700a830e8ea94e603b8046) (ReplayFast.packedGroup 6 0x1bea66a84388fa075878e17f88e68478ada53b95929f495552b6c8e61f08aaa2b691422b3804e54d955a51a8d961128c563ae86729149c7e10489c5323cb4e8bd80a22324c57962984a8024adb2b3804e53c94da51385ae2498eba19ca452271841274748e701394ea55e9552239946231f8cea3658e72561913219c8d8d294c04e0bf8aaa13392964a3927a1be857e85944cf290832a99aa10e85289120dc87061c980220a0827a13349cf8b8a0bd239d4ea55e957659195511daca1633a8c6e24c81d6802878e8a744df2aaa002137907917fdf8e36b42f37a192a9085c216a18876a325901608595e21d888c61e2a87a32382fe2aa86fa99aa10e7a182f25fd96ca55b81d61e38fee216a636396844a0b48d4e246888689aa7da41588e63f589ce27286c9085c76a3a882161da8ea23259016a1e8c8e0bf86fa99a9e860bc96ca294956a0758fee2168afa98d82d22858c7e365844a0bf8aaa3f786be99f89ce23b903a412a0c69f68f2e2fd8fa244c864a26289d617f87ca2718a56949839e93382d51dac3e63258c8e0bf8a420ca8aaa2b5876a57892aa55295061bea66a8439e860bc876251f88fa55b81d61e395ba572844a0b48ada3538a4e89aa7da8e2906a5638fd204a866e9268412952476b2b58c9632382fe290832a1da8daa0e09e864a9927a4a6a4fa4a486fa4a28d961e5a0e644d813e31589c62258dce4a38c128574dcf24fa36d36ac2fe2859e864a0a23e4a9476b2b58c963238daa0bf8aaa8439f8e1e38dae0bc92a649e92964a28df29488d964a4a1661da928d36bcdae53d42f30e0a6da0ca94be82fa10e0bca356901917e01483620a0a0121c187261334daf55788f259195a936ac2fe0caa10e82f9f8e1e381d636b92a654095b655a8c7e5918d9651e8e725688daa44c4d8f83c8d8d36bc2fe0caa0be075a10e1e39f8e2858df288f9282536953654b8c7e8e39646516913254c8dab83c97f6363c9d62714d872908c127e481260468052082889a8544c8f0f9a60a3258aaa2b58c8e4a992aa4a092a249e8df21d88ada4a69f8e4a2879686c8d9644aa35231291124a392928b48e2d323c3823258ebe98282fe290832a1bea66a8439e869b688fa075878e32c8c8e36195de541947e12c9de1361ccb23afa60a6129dd23618af27c14d87365984a0bf832a52fa60a2aaa00a962812a90185ae112946e516a23e51e4c8f98282fe2aa956655a956e55684b244f8cea323955685388f12aee7c27fe902117cc5f27ef47c72aea0f617f476b2b187de1f188c10bcd1260ba812a8f9832a8d58a3652f962a1da86de23e42e704a912628f832a52f82f20b986f223e876935bc94a24c91e685395910c1c9620c14c971bf82fd1dac0521da9839323d45e53895521718bab80089562f8a571292c206a0a49ab0e59b41243ccc279a48fb2bb96c2625a4bd236cda252c488325b8f7d1a3cc9632397b10bfc2fe52b467f1d688c519cc5f206d89e25fb45ff36587969eb42ff0f882fd03fc0fe48645533a995a50bfc2fe19c872e363a67a5df42ff0f885520bf858d154c6f619ca67a82aa12235b42ff4c286f64bb916245786722aa92ea15482fe4c185f29b9930e17f92f6591a2c64be45ff28c8d862ea42ff28c8d861bd92ee458915e19f930e1eb8a4a8a79f6a31a82060bf89aa4be85fe4bd9f524bc467f3618d9637c87968d48c4a8d845534ba930a1bd92ee458915e19c83ea2aa92fe285867e17ca6e64c38d9637c8796839912244d813e8b1890e4be92f22468a3a28a92f67d6a03606da09e949a3e252d855230c81fe214a092014897a3ed467f4bf8a164ba86f6458915e0e083ea2bb8aaa4c18d6e19f87ae3838f3a292a0c241ea29e7da8c6a27d9036075820623e92fa5a3868e8e188ee22088122a592f246f8c2d19fe00219f467319ca6e60f888d92b5e46645448db23686722b5977d2fbc7a62fb4ad70fa8da9236c6720fa8daa0f888d9294d5021e59569236c6f60e086722718aaa45791624ba930e4bb930a36587961d9a1b244a913244d911283c8c5659092f634e88da4bfa4fa8d8a1664be48db04f86f64bb879636589c62b5896a285a04a1638a524be8c7e23692d2275c5ba9a848db07588da82f831a2754dab3ae9969363d3063a9930d35bcaaa4c192ea4bb930e4bf931e3658c721e58a1635b46730f886728368aaa4c192ea4bba0aa84892fe4c38a163a9931e1e58d9631c8d6f44da00a04f895619f4bef0e083ea2fb94de187a24119cc3e227186724c24d5b539976e3434d570e59a99350c8c61d989c512cccbe12c4b7b11f93d91f1c7c62de4b6f2db9fad0b6c6560b64d37592a2b9349d64a5304ceb3a9a831037c22a0374c8313290d1319c3ea1104897385889530bca3a9874c2709e95f50bec2fa4fc4bef0faa051043ca0204346af0fa86ad1e2c3ea1e24beb37e901d2f3c3ea9d14bbf0d09f552ede22254e4baf27ca1412eac3ea83f4b830fa98152dee27a52a4b6f8ff8da92d1c97a)) (q (ReplayFast.packedGroup 6 0x99b8de9180c5fe658847666345ff671a6d273145e7025843d16ccb2618e457f287898d137cd2e19e44d711984622cd803218e44cf9fc910a04b44a7a0387963faa1b1108c322588a0d10fbc76211042ff8eea3a28fe42f3102a49d0a8c50a79042171f789a630b8d66795420f00c8b09072ca163a8a23d03fc3ea3c5404f17685ca513404b0f9804a0bf80fe0e0804e8df9be22a8a12202882ea4868b4e4aa40ff0bf8a42012832a013a122487921a4aa82f2572a66a7e386fe56e88fa55b950655284ce51f82d211281ca5638306577893203f41cb51f954a07595ba24980fe3ae81ca80c95a5072e7ca271a57a1049c6d03fd5de32c84b276d404f0bf832a830804a4868215012c04a01380fe3a6a04d03fc3e60bf8e5e013804a03f82a20c1929a1bf92820b4915245386fa08388a228f8e9a0ca927a0728d3a35c83ee4a5a02e361802280843ef285a27241590362468c7e84da0bd072d27a4a288a25149dde11989c6072926217d818616e8e650a8c2fe397804a3a9804e03f820e2aa8f9a570a10e99a9f8e7a186fe449878e075a6420fb95b2920984a55082be01d96c289f8d9611282a23f786be9f6878219288c5083c04e0128e9a39782fe0838c120c192929f289bd0c1c3822bb812a449a28a86989ee294420f013804a3a98e9a39782fe3e6959e99a9f8e7a1a7ca5b082a103fc42203f87c20bf804a0138e9a0ca8aee2aa8a421bf830645391524a3929a4a0893e1f382d22629056418906a82f9f8e40d90323cd81d625c929608384a627187829e49dde1a38a5e2258d724f2997e8afa09297444a7061a17296c43070bf8e5e1bf84220c19e8647591ee46c91c617991e5108c8f239784224a491de0c1442303f804e0bf8e5e0128e020e08e9a0ca90421088b3e0098b4a453a1ce7a188ca32ea75a3454423013804a3a682fe3978e024108d3a7f587569f289c61bf87c22aa83064a082d2498898e104a31103fc04a3a98e5e3e692060c1404f0128e5e03f8215012c3e6108804a8cf8422012804e39782fe085914e46c9f8e7a1812a47391e6591a04647744230f9804a0bf804e28f84a61358aca95d84222288aca3808ad625b832a6f882ea2ed914e2ef928a59189ce4a544d7012804e39782fe0858ebe2cf8b4a453920632a9e8635b84b27c144a701282fe0138e5e46c82162b2a5762a8860246c83822d39279108caca95d896e6f8a62a0ba8bb64a4404b0f98049082c4ca072404b0138e5e0bf820a009804a4538ef2449404f0f98e5e0bf832a01384227a18ad64538216082a0be0bf9e860e0914e93e8aca28d832a91d8d49108c2fe2aa842247991d6249a37299a91b241e81d623a4423108804e397a33e082442339782fe08591e6475920e2498812843a66a37c878e075a13246c404f0bf804e7a1928e4a884de945404f39782fe2aaa58a01391e647592068dca66a12c9d5a41e404f10884a62b28e020bf8a3625ba37e6f8804e02882ea2ed928e4a88bbe135404f10882fe89e84a601383826f886fa0ba8b4e4a392a2135c4de4a244a79628e5e0bf832a2aa821647991d6481920e8dca1a241e442339782fe08291e647b92068d78ce90c1c2fe1bf82160828ea67a1804e13382be843878e99a81d61be83820c1a7fa10888f255795aa55f877653d946e84a89723658c7e3f7844a295903a41286be3cb8fa2183a5ae16c84a65af44230bfa10e1e386fa99a96c20759e863a68aaa10884d615f8c7e19ca7c2249881251985fe23b46731358e9a55d94622bea23217fc44a412a7da3e88d3a27585af77789c515fd57a564946a00e87ce1129da5135d4f253aa03253b44235569552538a7d655543077a1804e13386fa99a96c20e0a6da2908e9a2bb8ace9f282a21de8d7262a8c8e2328bae3f1964e2d142a3271984a32c94fe559807617e844a16e9d5d082cc9608582fe2bb8aaa290838238084d67a18ad649e929a4a08a160b4857e0829f8e4a28d961e583064a88eba3048d867e4897a0d882a2498844a6fa43070c18c72802420b2058ace7d3a0e2083820a25e8052049842115fc2d20bf9e8638083824a3a11e4a48ace8389f8e4a284de4a88eba34a904262a9729135c21632584d64a5929a49e8c7e15f929224696469c7a81e4a2457f4a5927a31f929a4a082d238082fe2aa86fa4a28d961e5876a39c92a244a8eba35144d715f804e0858e020e082fe2908c960ca8aee1bea66a84384ce04a88fa075878e17f82be2488cea135a1a655994fe591959d135ccea28582fe0ca8a421be88fa04a804e0858aee2aa85ae31f84d63658e7244a91322fda0f226287ca94988722718c122759475135cace55984d651745af0858ace0bf832a29086fa23e812a0138aee51385ae135ceba19c8a5291484d5248d4f2556946a11289223ae97ce8698a533048ace9289f62547492353c95b261288e72489f6d15fcc962aa8a524f99612239928e4a5927a086a166537857d239c2163258a520af8e020bf8a420ca8aaa) (ReplayFast.packedGroup 5 0x2eb5117385a169442ce1660c510338597e943ece165ec50f338593c9436ce1682450d738592ad434ce1693f50cf385a4c107ece1607e42ef38582ed431ce168464fe73858fe542dce169d450a7385a0ad428ce169a9509b385a63d424ce1682d5087385a4690cece160ce507738591c941cce168b7505b3859f6940ece168814d6b3858d69408ce16440501f385a0d5405ce1665f500f3859f713fbce167dd4b5b3858b59014ce160144feb3858ac625ba55d219e5e613988653f7c51213b9c993f1cfc64df4fd37ad851a6ca4fc7144851a69d4fb30a188c93ebd7fe9144fab3ea9cea13f9e453eac5121419cbd155ce161554f9b73c8506730443b385836210e4f970c0830a028a8593a3c3d218f8e8d1d7c75e4ed4f7f88d9221163e58a56095ae24a95cd0f7c58e0f74f775ad944d3dcd80e44697050ebe29e45683ae8424f6314e9fa93d7e28e1c1a01101ec07a73d851a6a1407b14480793d5cf565358f1626095093d5c4da13ca4593d4cf526e84f4f3d39ca13d4c4f268f4f4f13c9a813ccd74214296653cbdd361429a893c5dde66b04f1338588da65f4f0b021a5a93c1e04a7d7a8451f6d1fa1f68f0301291711f6c7da47e4eff2de9d7d26de3ea26d4efb12299393bdd1ba8c29bc53bce6ca3729bc1152c54a5a889c53bbcf962714eeb299a2a13b9ce16101a2453b6d53e012a6593b5c4320258c853a4c8c67a94e8f1d68441399c8b25654e2f499a2fe195a30d385d202461a4664654e0b288a2e5381e67a2714dfb20d99fd375c5127314daf383a20136adcaa73086566e94d8f2a9a47d35be176a09480b20295cd352e71a14484ee7294d47566891e56b4d2f101a25534ada2211e9dc933dc1a6224a5c1325d78e62c8496596490f2439e663329e71243ccde2434c8f33b9a1d319db8e683a0666544c571229a5d311c04a110479f4db93ba1e7932d30bc4ee6d24bbf144851a68b4bb737c91452d3c16230e8c362a54b4b25b8ac606ca5112d1e34e3c196a12cfc79e4de421706d8ac60854b0b947a86a9ad4adb2b1a7f52b5ca268da4ac31718cf52a8c7de30b4a570dda53d294c1ea6e541df3bd81de0799331275ca36803a2ca925a7f5273c1d623949bf3379e45248cac20b48d4e88648ef256a36d236ca3a23648e71e58c7223948eb91ca7ce9df47c31d58c651dec8c67b247774d393ee4fa939a4de84a64b1476b241890a20890c5180c69696545ff18085fe9b48c4519cc4665dba4be2c78da2))) (ReplayFast.packedGroup 2 0x450ce16852513f385a2e1361ce1636142e738582e50bcce160bc468f385868d1e1ce161e1437b38583793eece163ee46c738586c53edce163ed4f833858f81448ce1647f511f385a405244ce16244511b385a0392ebce16)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,67205180),(10,17349558206992),(13,3392910798750775337),(14,27701322317),(16,27425588877),(17,2254040223951671818252),(18,41730589),(19,29647377),(20,11152187264132),(21,2272956330990003364495),(22,8460291599344807),(24,40185488),(26,794043455146824198),(29,34154283560),(30,9020140564840493),(31,16524007557193),(50,8670640303837831),(55,77841),(58,2217814681016895608969),(59,13768094460553),(61,2272956331817724613252),(62,53840027),(63,33604332179),(64,23796193929),(65,8989227832671409),(67,60378775),(78,32930613897),(81,33885848104),(89,8811238056861839),(94,3392911073898690607),(98,969248001152232199177),(99,8176268610671164),(100,3947871134829065),(101,9434640312967181),(102,9914565593133),(103,7754676507580549),(111,21222939663),(113,17479216185407),(114,4477018231302685),(116,25279154316),(119,7258857662325263),(120,4185967232827815977),(124,30644963373),(126,7294317211491972),(130,27418237485),(131,26882154633),(133,3844293517496370321),(137,14182963027594),(139,27686410889),(140,30781036199),(141,27019256457),(142,4294053624691587119),(143,62971921),(144,23123270279),(147,27670125073),(164,9024754726848674),(168,6626767333775885),(171,8916240075401860),(177,28494031381),(179,31320001165),(181,4584538279136789061),(182,4121320035201045),(184,24204367525),(185,7084518800175761),(187,7508385767962257),(188,4510297600587009156),(190,17414661163673),(191,17486878168743),(193,4584575455960314513),(195,2142818482716334627848),(206,12597447169156),(213,4439366594592057993),(217,4617890172271352356),(219,14183630414364),(222,2309813579856407510673),(226,4511848055746156715),(235,17209450134687),(239,3068227622626662408),(247,77968),(250,96949),(251,4581999221279844893),(252,10188757166600),(262,34426172092),(264,2310320021797884447),(265,31453435533),(266,8878989950908479),(270,3212273406338995337),(272,8949217221441565),(277,32124524173),(283,17626477992636),(295,13449243309403695),(297,2310320021797884441),(298,8387991843969673),(300,34145362543),(303,4293629483509375001),(307,2272956331811280065156),(309,24474904231),(311,33199580821),(312,43505453581),(332,14044185307789),(338,25279157412),(340,8950866627576396),(341,7226287077270150),(342,6626363075229741),(343,15692246370957),(345,17487013404188),(346,1182883853226136074293),(349,2364178425472197347848),(350,4617890167422475791),(351,11970670339830292),(355,32266358865),(359,1611176964751698051737612),(363,34426185772),(364,15761235076754),(375,4185966545633048617),(377,30648912525),(379,16996028190855),(380,17624585296529),(383,4617889897395585065),(384,8600133716503205),(386,14045642269201),(392,13561538616973),(396,4439367629423333014),(397,1182630913600898490415),(412,4620567764956440743),(415,12936589629981),(416,32930351748),(418,27413242396),(419,4620604258092152994),(425,34426185883),(427,16791892478100),(433,2309813579856407503492),(459,66928257),(462,7258851368014366),(464,4241209726852490394),(465,66924673),(471,17325509335580),(474,8953351021090446),(476,2198555455567214698543),(477,4584536210554273820),(478,17623373893692),(479,8947705531646494),(481,3428763190996569220),(482,66157228),(487,34132753948),(488,31320001173),(492,34288791199),(495,12528161934878),(496,17480147845149),(497,2292126540332028433),(502,163),(507,4401363205276060680),(510,16041489558695),(511,14539888238292508),(514,32265781293),(523,92830),(533,2923937407949152905),(534,34157429294),(537,9018903614259245),(544,17208511928986),(549,32408182445),(554,34274895007),(555,9019315931119661),(561,49349180),(566,15904050614934),(568,6020791612624900655),(569,2310319197164163598),(570,1043666891110416141326),(571,12393711870972433),(572,28479629388),(573,11548249968366105),(574,14867878461078),(579,16386420171312),(580,3896820893297484945),(584,11971287872465437),(604,22962928652814),(615,17624595024549),(618,4620069536920009245),(621,2328657274910459127956),(623,4185967225968293936),(627,2580571329037884969),(629,15146920528537),(632,65903244),(650,16588417081989),(658,14251951205521),(660,4292430595993919007),(661,10066998415079950),(680,31060237001),(686,2365530909776874344980),(688,3396510735975716249129),(693,12393711870976025),(694,16796194539673),(695,605636407629567254875150),(696,85218829),(703,93854),(704,37772317),(706,2217922940440780546700),(707,4402950633113561660),(708,17338547094045),(710,2310319197164163615),(714,1034912703361480397316),(719,8740274978332),(721,3392911211069769773),(722,605513243444827789623368326),(723,4006951485185012879),(725,56978612),(726,16661580728482),(729,24199113355),(731,4620604253796661410),(734,3947871134829069),(735,33885886560),(736,8954034717801626),(737,1736989125379486929416),(738,34157429276),(744,12528176622621),(746,1182631124708068974633),(747,4457593753983861914),(749,2310320029192986189),(751,5780013994760718),(755,25413634697),(762,66447026),(763,24609380511),(764,15145852557969),(777,20438653577),(779,3068227749999298574),(785,8949221390579741),(789,1534039052506597693449),(792,56986277),(793,8174203805147177),(798,40157238),(800,12868113),(801,25279157388),(803,8389847127740465),(805,4619864139242733609),(820,9914027673673),(821,4620283942765099016),(826,4476193597595150),(829,34010899083),(841,7296243507993732),(842,2365368431857845162533),(843,8530454177733291),(844,3970287446398942866),(845,7294318957894788),(848,12942380956189),(849,14183622295633),(850,9020141376438317),(853,3428585951632575517),(854,17624580317351),(858,16867739134626),(859,2143720649259030746245),(865,4348767040207401618),(867,1182883855496567103550),(874,2253715543666613051428),(875,66970319),(876,8388127270444164),(883,12393711870974537),(885,4617889755105091629),(894,2143249838917807275016),(897,34020354604),(898,24206461147721),(900,33081648821),(901,195),(907,2253715544081102301741),(918,17488623501900),(921,14595931539981),(928,53819020),(930,34426713278),(931,8945633728937501),(932,17617736727612),(933,19596479599124),(944,15696682904229),(946,17488622453320),(947,3916595953386459780),(948,15145852553861),(949,6627055126008997),(950,47212573),(953,11770663865476),(954,65903300),(955,34021153324),(956,6626916070129717),(957,4620282295109052979),(958,1570932399916663983652),(959,619812134266189933345524237),(960,42810977),(961,2310247732943546900),(962,14870436719237),(964,2337934901386112484502),(965,3537026258465479210),(967,28642744972),(971,3176526907159368742),(972,7436019187079716),(979,4401505868383803940),(980,3068228172919359508),(981,2254039803252123413037),(982,4114580139572271236),(983,25408907411),(984,26487376525),(985,17487961642190),(986,16934843550870),(988,4402950631502948912),(989,2365387293848840503336),(991,8422007319369866),(992,3428446532183594116),(997,4566242677294705298),(998,4402140014936349220),(1002,8175717251600429),(1003,1211263303133915019037324),(1004,14113845879433),(1005,2272848033490703029380),(1006,16867739126413),(1007,33885848110),(1009,12941310074925),(1012,8175712404021293),(1015,8174478674655789),(1017,8988814838162594),(1018,4348978564528939652),(1019,4151346637214139546),(1021,17626458832536),(1023,9023160997437964),(1026,17488624026190),(1027,33749059746),(1029,17418972417186),(1031,5710401992201353),(1032,4566244472209651874),(1035,14038112418317),(1038,8988677133934242),(1043,7638751649289),(1046,13078485607044),(1047,34549897876),(1052,7297068141719172),(1053,21783972996),(1057,6098048560470662),(1060,2162420405603339420826),(1062,17557216400034),(1063,2787497856710645404174),(1064,6273970688825993),(1065,4511351342360238724),(1069,17555874210466),(1072,6626366296455213),(1073,11153935504516),(1075,7295281435325073),(1076,8989433450831522),(1077,17557486932642),(1078,33213237410),(1084,8918514818208418),(1085,43507812873),(1086,9024616749693090),(1087,5388736524052601354),(1088,7223948467313286),(1090,7226630677013126),(1091,6238237099631245),(1093,4367592129241105562),(1094,17556413196962),(1095,1967501969944952246406),(1096,1144864176065095154611350),(1103,7294318956584580),(1104,3897384050215954577),(1113,9018488072987181),(1114,2365731541669761886388),(1122,63037151),(1126,34289607369),(1128,16040144767629),(1142,26885014088),(1149,7473132541086238),(1160,25277581452),(1166,37773852),(1169,26883462793),(1171,32250028572),(1173,2309849960703174191757),(1174,6696735056362541),(1177,6204153849207316),(1196,3392699552106568206),(1200,17688741360273),(1205,4403550145197713540),(1207,80936),(1209,32805067460),(1222,17419646114492),(1223,13449172703538735),(1237,27419025549),(1241,17344730030622),(1244,16860476164749),(1248,6697148184820781),(1249,8953350863511068),(1273,28501420683),(1277,4185966820502566957),(1280,8918446090039953),(1283,23124058253),(1296,24472802983),(1313,3429361667555227693),(1314,3392486933777111566),(1315,3429362083093313581),(1317,12117487982637),(1332,6202638772491796),(1333,4401717386933197354),(1347,8953351693196884),(1349,23123008137),(1363,17418832677012),(1402,32407133901),(1404,23660402312),(1407,7472854976503945),(1411,6062658566560393),(1412,28501420679),(1415,6203807700162693),(1419,14041903602313),(1422,27425580685),(1423,3392699551301261832),(1425,2310318100881632815),(1427,34423033520),(1428,3717169419616587909),(1451,4618382753749033519),(1453,2365387293848840503343),(1454,15209858668683),(1455,17411307295898),(1458,34157429288),(1462,16386434642598),(1465,27425577607),(1471,14180012596877),(1472,4402949392941738532),(1477,2253715536025596480021),(1479,2273100658112838574729),(1480,17209580676266),(1484,7473129860442765),(1485,4294053211561031725),(1486,31998164625),(1502,17488625599060),(1503,17488609870360),(1508,23660403845),(1515,20036525189),(1517,4618312381515200557),(1522,27836894855),(1524,8175715634696237),(1525,15970754441873),(1526,8633114628807338),(1527,8882982928826964),(1528,14589760940061),(1532,16383072342663),(1533,8493546849000081),(1535,33742489740),(1540,3826349694823768708),(1549,66928270),(1556,15971287884348),(1558,16785826933256),(1568,14252498304657),(1569,16383072353937),(1571,1400186102312719788297252),(1572,29703875726),(1573,28361698446),(1581,8210902163741354),(1708,29581714059),(1710,34287992462),(1740,2365009485291835131916),(1763,8174203790447113),(1845,17349568168502),(1881,17555867406990),(1933,8670640303853206),(1953,27824829073),(1979,28507683357),(2029,32400839364),(2031,34423018160),(2055,17479199915551),(2063,15969948349073),(2067,67238613),(2074,32250052657),(2080,14661179749011),(2087,16588953952910),(2098,14595961962565),(2110,62963761),(2129,47759399),(2133,3028963912753560457798),(2134,4439967002313991318),(2145,21246536734),(2159,16450709168271),(2173,17481632092223),(2176,34291180239),(2179,2365369205355131981349),(2196,27835861128),(2205,33885886509),(2206,28642194053),(2210,16588423639697),(2219,66976469),(2240,34426185948),(2255,66446037),(2284,2143720505839333216388),(2288,34288819362),(2289,17557488001698),(2290,8988677405264034),(2338,2364396008106186006549),(2345,3897348246159303309),(2374,14592735259277)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x635538f7688b7a6c641977f281954e1d38611f9c061939e314e1dd4e1939bc94dfd0965b24eff3bf9a5a7138b7a6fa4eff1939af63bf9e954ded6464e94bb74ee93b64e893ae2ed93a54ddd43a50c8ea250f4dab36a93734dc9bfa1949c0d4dcc64e5c5536b7299bf61999e2d4d7c3ea1c1a28e7e386390eedf461c687060ee53531b484d54d0ca420dc5333034a2bd4c2c8da0fa930a61053177319e7a1949e394c4d16232c938674b9e9a1949f154c3daee09499c54c2d78619498c14c1c94256052fb5f2847123cc8f256f52f7611978e19498c54bae48a7044ef73bd9cda4ba9e9d4bcdeea740866670d52a34a89d1a73386566ee52a34a89e8e1939c3d4bbdd1e7c2866671052eb1999c214a8c6521999c19254d2a24a7895257352a3253894a4a852e34e992db0f494294aaccbe4aa52c735989a5351d2a635192ab920893256452a7573a482567508f50c942a24c94353ebc3ea52b8b393aadc7a6e786567174e6f161908d33dd9326504cab0ca83dd323cc8e72685166b24c8f13984f269e4c2b7759c7e1949d7d2fcd75a5d7a4be7194ad7367a1f1236c3ea236953d2ace08e2a2a20126acab259048db0fa89aa236804a4e249ab0e883ea99648db0fa9415208d3b63aa93b11dae4c60dc47431d083890b9c33e0b988da081888a620a29628288221da8caa4b18c2a624819d236c33e32c82e7236833e45882e601295d62b58bf23a787c233d9ece1d981b626a4ad731a8c6e62195ad0b9c33e0b98c6a62185650b9d3ba33d833e45888da2fc8e9e0ff82e64eb8ad632c8fae4e94ad74eb91623a78206975888a1daa07a323939e06d89561e29e250b9ce9e4eb8ac645882e64af936e4a98ad641e907e7fd8bf6127a1924e586f64e24ad72a68a628008ad64e7893281e93a50b9cac62a68a6a37c91620ca9f360ed878e075820639b8cb244a91362fd813e80082e64f48faf24c9f050b9ccea4f091260b982bea11939133dcbf2329d2ae4ed4c8f5278cb11d2d6be1d287a68e04bf32fc8ace2368fae23691e92fcc3ea65a88db0cf88da029808a47f85fa9ab49132908911236c33e3af8c8e236918e4aa48db2b3833e0ff8aee47f81b64848bf233d8b9e278916229f888e43190da3c488da7df931a32985362434c8f3238ace4b681b65ff87823728e554b6cc8e4aad2aa10c52d353584f26ba52cb77684f26b552ab2b383ea35e8eea39552a74ea804a56f4c8f0cf9fe23238ebd494c82a3da4c8f35da5fe2e7a4c5243c90e3388c8d0cfd2a60cf92513dad0da3da433f4aa918e0cf92ca03ea7594b2d18e232433f46383fe0cf833615552c7069837e97d52ab4a992aa06982954aac3fe4a992aa43183b646380f94ade4420a5829a82f80c244052ab025961d4a9d2a646392aa07f83fe2da85554abc04a57452ab4a991ee34b88c94a9c1f607f83fe47f80a601492972daa00d4a4cb8a0128d42574419f2bba2860ff8052440819d4a3c0522dac69619da0112cacb6a20f8b2915ac3ea1d5959a56f953e57495d615a95814a2daf669686566d152877049e3a1959e794a0e5565094feb509a5565664b4b5748b130128b111fccac61fc888a8a5a37a2b9900e3fa8b4a94d527b45794360f495cd457d15e4ec44cb1329ffd3ebc4ca3eb4f7f1328f7d3b5c4ca3b54d2f132a3152d3c4ca2d349c734b89c5085c2162714b471328b452fccbf227145f317c89c50bcc2f22714bef1328bed28aca2a2714d431328d4149dc4ca82842e313282e108cc4ca08c5273132962d090c4ca090526f132979949ac4ca51046231328621498c4ca95e42fb13282f9495c4ca85b489722589c5494e09e271524362d89c548fd7da2714347132834548dc4ca5cc52331329639010c4ca010522b13296e5489d7f6271521f1329255348c4ca348521b13293710e2c4ca0e252171329515484e57e271520f132940d482c4ca58352071329f95480c4ca48246a313286a147fe52627151f3132a8113c9c4ca3c94737132873547bc4ca7e751eb9f289c5479c4ca82951e3132a321477e21227151d77cb89c530ec4ca30e51cf75589c5472c4ca60f51c794089c5421d08627151c313296e946fc4ca5ea51bb132a23546dc4ca61e51b38d989c546ac4ca8ad519f132a2b10b7c4ca0b74f1b1328f19465c4ca526518f1329fa939ac4ca39a4c371328c35461c4ca7c9453714d89c51e0c782271452f14b89c514ec53a271453f14f89c506ec1ba271452b14a89c5147c51e271452714989c5148c52227141ab06a89c510dc4ca10d4433132843117dc4ca17d45fb13285f9073c4ca07344c713284c5153c54e271478b1328789068c1a227141af06b89c512ec4ba27141b706d89c545ece9a9ee8e9d458d5ce4ec83d24ec9436457c04a573515b9d3805115bc56e42340470118506146a4593ebdfaa8c58fad454c1b2416514f49a804a4904047912850a011514b73984fe79051476ec9baa1ad9b9d385cc322d64b4b3858b4934bce1634b42173858215) (ReplayFast.packedGroup 6 0x32f8e9e25f8ab60f2822215483d2575930216b8d3a35e953e0b48a1a56b83ce560a0ca2508aae415906241a9ff640c8f3696c86fa80795623658782231839622d8cc629343cf54f82d21be8ab625fa01e558896a0f38f3e4558bf604a89921f2a251286c3d20f2930208885520dd86fa80795620c8a17e53e496b0e88a5649781d604a9812894809a0a345af088855232f8e9e314839f3a685ad088c3d232f8e9e39d83ca575930231e8d7a54f8ace25f896a0e88e9a0c88d961e6839e0888a5649781d638091ea3ca9582286a0ce56b949e8748cb53cac7da897812a442828e440897a374a79a21c89fa1cd439f0b48d3a2ad83760e88f2a41589921f288ca05d839e497875a47f4e7732f8e9e2b38e9a8c04a4f2938e75154c5525664d7f5ff9fad359c7da3598d7e3da882a2d654c35309946657864a65054c353099d619799c9530c64219499ed521c3fe1018549511d44652153f34ec93a224793a5452d14a14193f1143c50e6b8546f5168f261d7529f5cd84ee1449c9d40bc4124f1436f58f851251b424f0db929e012824e566418340b924a06093a152cdb3e6a1847e6ab54af14698c9528ca421bf920246a837110ac42a578549b28fa3b1519c512519946d523ca3a52354935249d4211e99a5524c49611f9965511d446767847a67f54471259445523cdea9218d69519c48a519548773f9c6612299494f6ca62a054947521851a1449a71182c60a25153c774a9c7e12299613cbe33e1e24efb13c928939bddf66fd865678b4c8f1f690da4f143bf0ef8c8e13c8efa7154cf38778b552f3d3da51c43bf69e9a5e12283bd2c3c15a073486f21b8ae32b8970a19697492b8c64619096f113ec69a13e49ab30c854921bd8265d4864e5c343fb35389a90f1c0be014439b7fb876d07cc39a14e809607c8b223578d2e19d8a862a084261d3439b25b819e7f88a8629f89f629783fa234839a2368536a17a3f22f392624798b2217884f204287161c282de52683c622c8fe9178c8da2a18a8229f897625e89ee27c89f629789da5a494a23cb969a1c5870618e86d2042968a39b966d0e6c3fa25b897a13ea5860e644fb2a08a5e2e6a66e3728e510e6ca7e297896e0679fe20fe88d22a18a8225d897a0e6949218e851e33c43fb0fa869619d869a0e6ca5e2a1896e0679fe22a08a7e2349492147874d067c39a80386fe25b839a067a1ad0e6c86e1a5886e1a6839a0fe886e0fa8a862a085e10fed48e8d1439b21b83ea5238a8225b8a5e39583fa0e68ae257195a213e94ad2b8c96e2b88e2a2c395950fec96e0fe93a92b8cae222c988a38a984d2b8d68238a96a50feca82297886e0fa8e565238b0e20c94920fe8e2a4ed44e31bf83dd0fed88a5a984e20fe8ae23dc851e042549352494c22c394b214696a5530c96e4ea54932a08a5e395896e0e694b2524959552ccb0e14694af59889825a4549325b818657187665a0486f524886d0e6d7265a9839a618486f27689ee21b54ab4ec85c64db54a359896a6195967d526d88a5c4865660b549327b89da9ae8869493e06a012924d523ca7e29788c1067ca862a08a7e27d8a5e0f78b3a52f83b607f819d522c09e9ac53ef2a189f649783de0ed920a9178152495450f790850e72e53d72319ed14cdd5fa35093d51abc6ae6f09459455d29e4974b3f1f093362cf93ed0ebcc3a4558c360eb5483210883a6c8547f67984ee669547b0818b4222754631449d11038c9f627b897a03852b3518948d30bd2b21448c2d430d0c251dc4ee1449c9551bc4ee64e546b13b851a6b253f730ea4012efcfde4fd45b32ef948910dc43210d802216c546713b9c55518c4ee1449c8d517c0021469aed2dbdfb63048a3a7e4808e3938b6e95b545b3b693894b5cc9a8f0446f3ab846d384e0120144b532d48e113a8ca324b54d8f3a88d8d077c22a0774b2b0198b291d7c75a1d7545724aa025385c40638546db525854d137c6da1374e8b37d8eb23a2a3c63f9870639251231009121215c32a215462318885252ebc9fe2eb516b2f09169513ca665c84027007802535bc10a13b84da6004027009802235b544711f9975510c7661d695450fbc63e0fb40e3038805150dd1fe7f891cd507d41e5d085065d4541f14484fe600540f9c1810a1399751335ccd638a8e2668a4ee702f8ee5384cd6a38453fb0e180514fad3fa4fa993d4fec4fe14199454fcc51272e53eb14499ad4f8c5066b853db012933d4b1d0761d34f2f581960a2a54f171369ad115bc4da3cb8f166af9aca15b98d140ae29a40a4e172ec8e152a8ce4238e8e3647c9496374967659e8aa230c83892a8daee6b98cda34391610bbcaa24b182ee445521f4f6921d4f7d56201293954a7d29e012924903acb8e03a4e4739190424f6caca48d53d340694194f2e54a49740b702d806915ed00e2718751158c57a6da85626dc53c71be8b554f0ca369fd9f86816538f740938e7b94b572d58de91bbc6ee13553bf20c81354e6d0960d887014e4c652)) (q (ReplayFast.packedGroup 6 0x2728c4a21193a21f291fd0dec166492a11659741674eb82423a68ebe059932e0de83da455437b4ee8e9a0908ebe059932e1e286fa4e5879a4ed8df27e6912e8258d960c883ea952933e1b284460de939e04aa4990dec8da4ee87564ed8df24cb93967e6912a44483fa4ea913604f93ae1f6a36e249893e4b887f24e841674ed93ba37c93ae1e283ea059a10e7a192264db878e4e9a5224e841677e393de0ca83822bb93ba4eb93b61f688da1d5936e127912a44d911204f83fa71d93aa34e8f3e9dc87061c4a08287881664e88dce591939e36193a5059d1162b191062cc81663da424309087810daceba458435701293a90b9c4da5d042af6b59aea1959a490a2c94a4c142430da82420e78e3e38e8dde23683ea0a289da27d89f227b8a6e2a182ae07c8056599976a0ed96b213c8b3a04287161c297025d6a6b20d583a6028961621d976220f94210abca7e25b83ea3cc91ee234948a46a85e21428f72399980d0a2c40e3778e3a38f8e32090836a41582e612f82ae1a88b3a0d8828a0de89d2154440f38e8e320da90560b984be0ab87160e788da15b8daa142840d15bc2e62ce836a09083ea46a980a38f8e3a38c90560b984be0ab87222d382890bee56a50b42af0fa94962ce91ee0be82ae15b8f560b188b50abc3ea02782ae942831112fd0560da8e3a1c2870652586a21b042e7415836a0908e3238f8e3a0fa87da2bb83827e38a96154949612f87061eb82e61b0809e4618b66431889e0819c1d1b0c8da15b92d24b2865622d44bf0fa90560da8e3e38c8aee090855252591ee7e3838238e87da843905a8a7a28e1d4808a027a2ce081863a15b8f562cd92fe3ae8eae7ec950e12f45336f79d761959dc50dac3ea34b82420e78e3238f8e3a37790560da8b3a1d080929cd87da1cd85321b186c20d882991b0d2161b083791cdc7422cea73626683623d3837b42592dd0dacdde38e8e3e38c839e09090561d080929cd83ea1f687563a68aee0e09f8e416921e7ca87361eb837a4318c46707a37e075830a0da93324e6934e4d6934a4d18eba33a91611d0c8da1d08aee3d789ae38b970215449af7e383ea1f6870634c863a8a7915205794791d0cb3a26b8cb6485980a9178f961c687161c1873649987428c34f972368daa38b92a246d8cee3cacd124584cb72ce87da2368cb638b815a1c8843a0a64cb72ce87da1c687161c1899a499a30e3ca811204a82c62608cb61cda1da25e91013cad2662cea45e1cd87433ca8cb5090c74238c8f3e1c393ee082824249783dea0da2aa9dc499b5cf84da5d1474317d8d220fa8e3a0e792621d0899a348c4e6525499b0fa91ee55384e647b84f21428f564a6825246a99911d0c8da10384e615b8f3e6ba9a4a1c186566b544e71c28f3d103c8da6a0949668f86561c59a690e7ce3a0e78e3e38c84e61039069139c4fe139840e236899a1c5810a17d97468c38d221d0499b13f840e236899a0569256398c5f636a499b23685f6266474319992650e7c4fe13988da104840e38c8e3e38e839e398871a1c5810a1d0870609fa29e4b74e630e788da1048e3a398899a09f8fae99a92dd266c40e2664e6323684123e5499b8bf86528c347435d1a30e1cd86663989bed0e7ce3a14588da104839e1c5870626687410e7c40e38e88da104839e3e5ce3e1c283ae4b7499b0ac899a84392dd266c3ea0c28f96266a37d41ac8da3cf87061c2839f72186520e750573ae85f940cd27e4ca4f4f0da841d3cfd25e3cde10e0f74f2b26082c723682c656f93aa84397e1398c3ea946a7f63984b672d982fa4f94f170b488f13c4dd266ef86567344ea74af804a4c04e772f3a146012899133dd3aa01297e10e7cf4e145839d331cb8e8174cb772d84da7244c3f137a1dd30cccf664c99d619999210d3e28e2ce42db0d382d9293d4724cf8bce9024a1b4b789c385189920f487bd264d396112936d25ad1661428f161419b1247c88da1a887164a24953510875e4e248b75349bed15bc4da47c850a0fa91ee23694d669186566ad870646a91e610d86d215b477f2368ebe3a78ef51d0c39e19984e6691439f1399acd033c0ce87f416b014816a63f42230e78ea608893b9154c70a1c587221d0439f4eb8223088877e50c855232f8e9e0e78d7a54f875a35d95be0b48ab634e95d601d84127e3956219b8fca3f38fd6419898e27090ca53e45531df8cbe3a7839e35d95be34e95d60889432154930290690563f594fa7e39562a038075154c6fa088877e50c832a2908cbe3a7839e35e953e35d95be0b48d723588aee47e95d63a6878266091ea47794fa1548a5e31c88b632c9e86455895205f897e25a96bd25fcc3227190da856496b1a1a38200f80220709a5122dce9a4778a6247a8e026608cda22d96be30f868643ea86e71148b72978d7235d8d6218589c63c4a86e87ea0ca7bc439f22d8cbe0e78e9d22dce7631485511dfc222012877d088c3d23a68cbe3a7822281395bd16bd21249743cf380a62d088c376) (ReplayFast.packedGroup 6 0x23282ae0faa00e357825d0abdb1a7b78072784425f05983ce6c986a500ac0761e2852a14d83ea8038d5e05986fa0ab802a1e88b560d88d9e4588e9e097836612d854201c8ce26cf45433389e2912dcce27bd43676bb9e6201c9df1097c166013930d00ac2ae01d878a14d8d5e05988da00a825e08a807645e925d00ac2ae01d878a14a85360faa00e357816629083663a7802a367a6622c28de90d9c1662368e6e4a283667e980723e19c3a2c19e8901cc0720529fa622c85410d9c14a05988da7be9c5243f9fa50abc0761e2852a14d83ea35781661be8a421f688da32f94523f982ae0d98b921e8900e39b928a4a1a1e20528b5a30684b67ee8fa619a915645085ea1ed96b519ac166236825f4a2825e4a142af290807619a82ae0faa00e35787a226c88ca2b4466b01d83ea1f68a423f98b8a05994521e2853623689d65de82d20d98b929ad8c124038eca8788b5a225866a3968aba402466b2238ed10d9c0760abc166088c78a14d8d1d061c22245840770fa807605986fa1e091aa479926233c40770618166236878201d8a4e10482ae1c285fa0d942af2368782293841201d81661bea182740a10e07182ae0f3d3ba4e5879a4cb42af0f483ce1e088da293841201d81660faa1828439d025e3978a5e086fa4c28a421d5942e50f941a28582d23659bc60d6836258482ae11c902e71f8dc21ad86ba284866a203906e3f243cf05983cd01dc18605986a251c8076367a18a8eb46a31e08e0206181660fa88da4588222174a1821c1870a17e8daa39186d9173c04a52a8bcd10dc16623693c67c4865267442af29081660fa8b1e2cca26e32341870598e0241083ea1f6a33e1e082ae0618a423a288da10d820a48d923250089123bd87064bc879e1b2a1f510dc16638090421f6a33e1e082ae0618a423a294521be88da21988ae1c5870a17d8ef6500a10e11992de9fe8c2a10489923a391f674342af06181661be88da0fa8d5e1e084364988efa0b88e6d061c7820598f2e38090421a881861b28722500925d061c1661be87da2908e8a3cb8e0241086a606194520ca83822f382ae17d94029d6846617346a7566804a3fa45cf236841217386ca0ca8e765289a5d173d4ea5609552563844a1e5804a1ed9a990abc8da104816638090421be86a6455820a06085ce0ab46a70598e024108f2e1a986ca500872395894211b2cfea7bb86ca061893e5f8859f23687560b487ce1678aad1b2c8da50c95be56683760b48e9696b46a71f68a423a28166236804a7a1830656f95ae56695820b48ab91a8c1661e08e020fa87da2908e8a51486fa4cf86a22d58a0e36686a61c886c90abc8da0fa82ad1c8c8da104816638090423cb83ea1f68a423a286fa1c8939e0c185f6455820a06085ce0abda6610d92620ab47234ea93a21f3883223684121be8a42528935e23e89923aaa7fa71a46cb4cf88da10483ea119a63a1e7899271984360b887511a8c8da1e083ea4cf84120598e024108f2e4798c1277386a24e793aa4eb8fea2be87ce74146a30598e024108f2e30183ea47987da29094520e086ca48d9f361c1870a2fa90222d686a21b646cb0e0832a1f688da7cd83723d7885648e870639846c34e692dd1a8ccfe4f6468b2888d8d195ce9e178ce9a860456f2c48821154c55267e9ed620f9ee1154c55267d88427b6455320e8df914cc626014450b25b8aca4fd44f377a84ee79044db1368cee26f44db7ad8ce279044bf3658d8d03bc30a26980ed121d2560dc44473e6851213f9e4d110cdaa1108eaa1218f11110d372124847614c43fb69086666aa43db66784f263743bf10483bd072c1ca098826e4e498c9059c1663eb42434f7936e4de93b9072c26209b98e9059c3ea1d58e9a05981ca0caa0c231141cb09081661e283ea1f68dde23687563a6925e0f68ebe110a54a29086fa2aa83d2506943a50f81ca365942e0fe8c6a85e913604f8446508812a28a94ba57ca3b1111d25e1f6a37237392e21fc8fe90fec242377878a3af91b249743db05983da1be8eb645883fa56b844631a840f558943249fa14683e81ea1e4840d111d56250c8ad61e3927e851a0fa07a8c76103cf4229543fb0598dde49783da50c92de0fa8eb645886fa5588a422ba97d6560927e8518be21e483fa103a4be118a42a25b9612917440f7708cca76c43fb39f94e676743db49782421e28dde0fe83da32691b10f6c1660f4925e37783fa5f59422090943a2aa878a2368e9a458a00241f8bf6248942e0f693650fec16609083d250e8aaa2368e9a50a8eb6458908e0fe82fa0b48f050fec78a4b7925e1f6903231d85c62ea942208593650f6c1b63c7439f0e0832a1f6a6da52fa10e447870610e437b2268051059c1664eb82424ed878a37783ea3a68eb64588a420dea1164cb86fa4e5933e0e793a624c83da4e7868a04a81b680f94b62f4802610f8c650f6c9322f8881243a936d0e7e1164cf932e4eb8aa65f5939e4db8956288a00241e90823f590268408be2))) (q (q (ReplayFast.packedGroup 6 0x618cb2311856674b9dd2689995a02d40770fa87da00a80768f18d761be8a421e091e2033914229388da104810a06b82d20be41af1ed879e2648bf1042c7b65bc96f66ec841e0f381c64518ba1033c3ea00a878247887da8f18dd235d86fa34e88da1d582be0d8835a584846229384124e6866e3f390660338382843a75a1c283bd033c7b651183ce07183d289a942d01dc02a38d8e4235d8dd21be8a420fa87da03391621e091e204293e601d85fa9cd80923c686c632c890d042c1861f6914205988da1ed85fa36292ea1749871033c02a3588d7236e8a421f68aea86e94ce4348e3639083ea1f6870e1c2878247885fa1b6a2fe0338a9697a9f2a0cb8326440a7a1033c6da236810a9cd926619382e501dc16606185fa22b402b07292de00a81ca1be89c100ac2ae033802a1be81ae01d82e906bc166236930a4bd87fa30a407706b81ca0ab80ce00a80761e281661be8a4223683ea0bd86563a78ff21c2871236791a60d8835a19c925e08a83660e78c0e2e383fa12384361949d467589dae14f80726aa44377539d3a75b853e01c9a910fedc7a38895da56295d22559c6d0e7ce9e53281669988ff21e287da40e839e71e8e225768ce671b439f236848e0e786525f19d62331853e2328d4676e439f5e79d4e331853e2328d4675c436764d996e19499890bdc1ca0ab80ce00a80761e281661be8a421f694523f98c063048b8a403a1e249787da2d688962718eca952854e05d81b639695ee00e859e5de93c229a87b615e42eb033807629087da5b28fe605141af05980ce00a88da3bd81ca0ab80761be8a420fa87da4b781ae2ba8fe63ef9cd619c844a3aa82ea199864e75e42eb6f986526f341af49781662368ef61e287da1df8b8a5148c06304a54a4038eca87889c62d6854e225817606b81b63a88e5a57b82fa00e859d072c2ae033802a01d878a05986fa29087da236a7ba072877e3bd91425148c065b28b8a455900e01293de87895d25758b5a387889621687c656b41cb05980769ee83820ca8aee0ab80ce00a86fa29088da0fa87560af81ca843839e7a1a6da0ba930a3118dc22bd93110bac1669ee878a0fa8e9e2e2977a304a54a489804a3b28e5a088caba56b41cb05980769ee9156033802a1e288da0fa87560888c460d8923a4c5853e07284e9088caee01d816629083ea1be86729ee82ae3a796ca304836208842af033802a01d81661be8a420fa8b563688d9e0ab91560bd96ca2e282ea0d983627e4925e0f993de57495d656b8b0237c87c50d9c1661be807600a80ce0fa8b563688d9e0ab925e01d80ce00a82ea05986fa0fa8b5636782f62e296ca3a78da20ab91561f6a01201293de36195d257595ae38787c621642eb01d81661be83ea2d58d9e0bd8b8a5b2802a0338da20ab91561e288da3b280f20ba8c324ff844214f925e0f98e765748eaa38883fa0e39be50bac1661be83ea2d58d9e01d802a0338da20ab925e05983620bd86fa0fa8b563678a4201d802a0338da20ab915627f86720ba42f729081661be807600a80ce0fa8b563688d9e0ab89fe2368ef60d8925e19c84362f342af05988da0ab8ef60d88a4e11984350abc78a05984b5033c02a01d878a05986fa29083ea1c1a1820338b569fb84de0ab82f6843836612dce9e0f0e54a347436705988da4bc81c60f392ee0f48af250e943e508a23e24f82fa81b94250bdc20e30f42eb08896c90abc7060ab81661be83ea0338b5604a8c3d033c076059870686083ea1bea6121c6802a1e28a42033865645882ea68282b22c98b362d08d9a305835a0d89f364048cae0bd84b262f42f74b7925e29087da05987fa3318a1217f881e14f85566c98fe90bac0761c180ce19588da00a81661c192f21c5936a86083ea1bea10e07183ce13590ae1619bea71f866677542d70718aaa05983ea135a1f642b96ae1658ba9033c0761c1878a033a54a3cf42232e28eca0128e7603c87ee57440cf30480761c586fa00a878a29083ea15380ce02690029c488ba81b81b622f82ea34c925d033c0761e2871600a854e3048a4205994521c1a1820fa86fa98487da0889fde4b9908a0ba82f66828a5a36687fa0d683620b596ca3b283667c681fa033436721698fa03c825f0a69155088c0761e2871600a854e30483ea05986fa984870629087da08881aa06d81ba370925e0ca83c212d8fb5088c3ea01d878a1c5802a153a51a3048a4205994521c1a1821be822211c93fe0368371088c16623682225ad825e4bc42d717f8f75097e10e15a90ae0f3422323696ca2e2977a0b582d27009bd611d9bb500ac0761e28a4205988da0fa8d5e803853600a8706860825e3a796ca2e294520d9915617c88ca14a82229ae87a226c977a0b582d2700992a1209bd5088c076059802a1c1a18209782223a7452b05986fa29083ea11ca65600ca6b69fb44b78018d150d9c22a0d98029097c02a097822a0d9c7060abe10e497425f01d816600a870686083ea1be878a14aa00e357a10e) (ReplayFast.packedGroup 6 0x8d2441b0e1901d105c416002841a1268b85106c00a10684827668cfa763441b00299f233e99e5105c00a7949d5266b8cfa1a443fb002a20e73d43eb002a32a791847673a403700280350f1c7ae3e040b700280b50f0c19214e43bf20c98a90eed1be14b439f002a31e002850e13d850269d438f0028afa430437f46d82990d9c00a352919601e435b0028de210641470a1a21e4638871011c00a3928e9e38385fa00281463928e9e3678e8646581d246392020119fde5f795bd051c00a17e8e4a3a78d9e3a188c61958fbe1ea9cd6539814613ba3190d2c7664ab4313144851a59942fb00294662ef414b00285f6052854a0c4815a49582f90c4c00a05285f6152919634442fb3048c060c48de626c809a3a8414b0028149059cdde46f8dc2304834a0be8cfe09fa662059434b0028dde2fe800246f8dc23018d4a0d6834a11589aa38584462d4945a1978506731435b0028d4a3928c6a345827e30e8c6a242851274c9d1e6d68e2a0d6400300280010c4c00a3778c120be8cfe17d828609f831223199f26e19ece7af904e4689eb10c4cdde37082fa33f91be30485f609fa66205983121448e2a74c43130028dde46f82fa33f8c1217d827e0c48dc299881660d28c3a2428e4a1449d1e6d6835b23795b50d2c51274b4167002831230e890a3928eca216834a56d95d25498926059434b0028e4a3508b890c4c00a3928d4a43088c62be830338995d10bec00a37791be152815a46742f70028e4a2b442eb1e7876610a42e700292224798c860ff8b920b98bfa42d86f619d800a3fb873e0e087b50b9c00a17e8c850b5c4ee1469ad1021ca3684e90a501ac08601a42d356f95aa24695950b1e1aa38242af431a0bd094c3022b68311072c08205483c506be77a8b5a771064c28617d418b279a1ed05ccdde74741677ae8512745414b17d81d1047cda693c410b25a945d033c55a14684ee6b140b73ac8e4901dc78e383810501ce796654406b28c8ecd00ae53229fa151002cfae1be8072002802a290816623683ea1a1a3821c587060088326860a49601d8d7601a878202da4a649683ce61c84123d482d20b140b723686da4e0926648c88a23c583cd01dc02a0fa800a8e0802292581661c1a1820c980321c5868601c8a4201d878a4b78dd20dc812a0f08e9e45880b614f8ffe033932e4e593ba4ed84224db40cf05980ce0e39c35033c16687d82d62f89e2902dc1661e283c24588e9e0fa854e243827a7fc9a061e78b3e15890ad01dd25e01cc00a0ee802901ac3ea8e087821c585f648386d9002c02a002807229083ea04ea64e0188371002c07200a8dd21be8a4205988da0fa8076033811e32f810a1e0800a5cb86723bf9c7e39d925d002c10a01c800a49781660fa87569ee8c45002c36201d878200a8dd2033811e0428cbe01c834a05981720029a8665893c64978252453400b00298ee6cf81926ab400b02d8b7a052998e0028252125806902dddca688825211e80b5052cb7a052417300a8dd21be8a4205983ea19c96c232593265bb414b6638252062410b042814a0598a420fa86fa2bb86720ca811e033807200a8dd21f688da9ee91565b28b8a216804a4f78e7657495d637c87c656ba10e1c29c1e05c8362804913e02388ca396817e6909a5e1939a9105cccbe0dc9f9262a8eca03c98ce65e90e6659414b01d8781047c07218180ce01d854e01c84e5033c0ce042c07249740cf01d853e01c802a3748dba1be8a4205983ea2bb878219c80ce347924d033cbce2bb83ea1f688da425939a02090a280493869dc97420df80ca014407701c85f634880721f680760d8925e0e090a29dc407701d802a1e28e363908072290925e2bb832a7ca848501dc78a01c85f600a93ee3cc851613f8aa101cc0ce01c802aa178d5e0a740730338a421f68072450807600a8dd21be8166236878a04787b60528d8a042879d052c1663a7a54a356937d042c6fa29083ea1f68072450811e1ed802a01d92de1e280ce3748166236972e36287c219c90ae42593c614894921618109047c072033811e290a1e5047c0761e28166860870a01c870e0ae87da42186da95286fa290a80600a80ce4508dd24b781ae2368fbe735844a0429b9e6979c72336838e4ec410b674864e6f7849664740cf29083ea1f68072450807600a8dba1be816604e811e044835e41d82ba10e878a42184ba1b6a54a0a081725ae8a7e29c8a8a226875297a8e861ed407301d836200aa64e08a8dd236e86fa29081660fa878a033a806860a18a1c2810a4b7939a14f81ae3ef9cd611280720529c7101cc8da105949201c814b336985d01cdaa27e9814a01c8f8e76a9fca3549f6506bc16628693c66638496772410b0faa54a1b040cf1e2835a0d8802a9938dd21be8a4205983ea03392de042a54a3569399042c6fa00a87b64b7878a0d8a64e3748a4205983ea0619162325a44e19c879e071939a4f190ae0f48522524943e506859223940cf08a834a05983ea1d59e8623e83c2)) (q (ReplayFast.packedGroup 6 0x22887da01283d23808aba089927a061894a3218a16812907e2fd898e34e86b5089c12a28fa54a4778a2a0a68aca60482269114abb13d8c8e061a54a4778aca50b8aba1a39429323c4f6380a11e321e7c650b4c7b04a84f5311d45a2d287620004c3f25584f530cc5f61474bcf21c84f51c5dd6617340ab3c280a9195c88a87a84f515cc572195453f14f85a61c5435783287ce0d545cf173a1223294ad713a93a5173c5ce30c48f703c8a4d173c5ce84584f63a9a6e6573848660d81d608195ae515903e40988f651c45cf9b984f606187ae2b5915e1738aa631a8baa2f34c331eb8f35291c44a29348e331d89262b08baa4378a4640d88e12efc1d62398a4d13dd58213d91d91a3ceba952868e8444ae31bf84c9266cdde000485b020808a07444930fa85861248715199cdca1ab45eb17a86662ef465f1978671052c1d20598149197c65e1969c5119cdd3219486626f142272168225132ceb686084ca30c8d9e1f6867237a8fe61c984b6272899919cceb6000a6e62ce87da30c8e8a1328eb6860911a30fa6e6516901a37491d23228c9236b8d9e2ba867249792de31190964e68ae25c74c473eea24a0a74c3f1c9a62612d44cb1f68c323a28eb636790b637a91d29b984ca25493c9132c8c64f284ca0d94c332908eb63fd8b3902de3c602d4c2f4748c2b4668c923228d690ccc3320c98639306d3a20129599301ceba1d74b5736da1f1264c78a2bd88de2c2472f09f85e226b840605682ad178e7ba295456f0ab8b39061c18615b44a30e4872d061c4a22b38e9a2d58185128c18626484a2061959a5738e9a56ba7ba178878e4eb94320dd94fa85f832231e8b39128c186264818612885e21e393b24e8936e3018c6a3a693a69ee932e07aa4ea4128b3a3e886fa4e5909e4cf44a30f4856e3a68ba201281861289415301c56e0618df63a6a1b5264c7da15b8e9a234e1ba208cc9e32888d11cbc396690456f15b8e9d1afc51a6a744a3128846e20844a32088c063a691621f685e21e384a24e8872e2ce932e1be92de1ada1ba35c8d6240e936e26493a607a88e9128c5e21e38d9e2318e9a01283920f48b3a4f48a424b7927e11285c612886be3f68fe22fd8f7a89a8d3a197988d128c642192a26a4188f7a33684a1301e2ae33d48232318c063a6a7ba50e83d220847475a384e515bc8c61d186fe516856e57487624eb456f1d1856e1bf945a2318c071d8882115fc35215f4bf3380873e08244ff13f80011dcc51a68d400b0028771063c00a06344db00284d9042c00a04244f300284f12fac00a51b44fb00284f92efc00a4f5477b00287792e8c00a65a4b93002948521bc00a21b45df00285dd2e1c00a5304b7b002941d033c00a0334b6f00293352d9c00a35f46af00286ad26ac00a26a4b57002a48d2d4c00a5034b4f0028d6d11bc00a11b4b470028b6d2d0c00a50d4b3f002947d0dbc00a0db4b130028cd516cc00a16c494700289452c2c00a4a74b0700293e92c0c00a2ef4af700290c12bcc00a5134adb00292c52abc00a4ac4aa30029149295c00a4a44a1b002931927fc00a473407b0028079279c00a3df49db0028fd1275c00a3ea49d30028fc5272c00a3b549bf0028ef126cc00a3a449af0028d49269c00a2d1467f002867d0bcc00a0bc468f002868d231c00a23141e300281e108ec00a08e499b002924125ac00a48f49230029851236c00a5f448d300290f922dc00a32148ab00288a922cc00a66048af0028e4d05ec00a05e489f0028f251aac00a1aa489b0029819225c00a3ce488f0029bc121dc00a9d74867002a6c9216c00a47548570029f41074c00a0744847002a615204c00a7f547ef00291c91f0c00a967440b00284091eac00a93247a300291c51e2c00a30b4783002a4551dfc00a59a475700293391d4c00a5f9474f002a2c11d2c00a8264743002974d1cfc00a7eb4737002a0dd1c8c00a411471b00299991c5c00a718471300297551c3c00a6c1470b0029d8d1c1c00a76546db0029d811b2c00a6bf46c30029e3d1aec00a39546b70028e491a9c00a39446a30029b791a4c00a7ae46870029e4919bc00a6c2466b0029b81195c00a76446530029cf5193c00a73b45ff0029ce117ac00a70c45d30029eb5167c00a79145970029ec5161c00a754457b0029e4115ac00a76245670029b01158c00a636455b00299e1153c00a6d7454b0029ad9150c00a66b453f0029b4d14dc00a1d3452f002873d14ac00a6db45230029d99143c00a67c45030029b850a8c00a14082a26c0450314693e113fc50637542d700282d65ed44f7560804a4e744eb01295ad0dac00a0da8e9a7f544d728e8c028154447222a6010dac4d611183690bec00a0be85dd111c44613544e70029221111c00a11190c23778cde2ef44d70028d4a11144b70028549126c00a17d8549123c43a497448753e804a4db448342f876d111ceee37291e9110c00a38083821d2443b3c091f910dd38a012953d10ac00a3748dde392441f8dda7b6) (ReplayFast.packedGroup 6 0x38a860632f945a7cf866219290b28ce9af24c89fba1b486b21b39aa21179b15115cc221c3808a3e48ede100813a10f9b3a2d790ed100c70e1008e2a1a69b39100c63e3e2862e1db870d0f6c83e13d438b20584f50dcc64a2dc8e2a1208c590d9c5ce45884ca10e82933048eb64668d9e28ea80630a8d820a4948d0d7c27e5bf888a181a37a7cc42df12d828613941c706380ce51a883621083d9055d09629340e30388e82041918e0558d123778d15055d19612d410746380e20718156026819a0b78d0603881c6055809a0418a920a187222938a7a2a18a6a36f8de20cc82fa17793f6254838251186f60ba42df071809a03888b20b78a4e1cb882e10041671158d0a37481650b7c15606641c73a080e1041c0e207181060ff84060b78d020d9838e47e435b0be8a4d041c0e23a081c61f081060d68d02326918e17d836609f838e178878a53e8b6e07a94310d6c0e20b7ca9288a410702681c60388a9229e8a8629a84567e093f62d586220a19076041926a17b41c70388a9246384b60718a9229e8a8629a8389071cc8a88a41371788079038c0e2463835e07487220d68d0634084e62748eb630e88ce2938ac613e83722c887e208c82de13184f612685b2242802e04da66a1be87b625181c60e9873913eca4e85d84c339a84990dcca4e4638d0623689d21398d0217d822a2288cbe20188320dc945a25484121938b622e98be642a905225985b20a0920617743731bf8a4e13984063418d0217d837213086f613e926a12644fb0a0856d126c5de14485de236851a31598c90dcc40613190da8cb8666187862a49aa4862d6435b0d7872246380e20dc840630e8a4e100807a23189d22338ac6144835a2368d0a46e801e12687e21bf84f6491884252b449b1bf880630b8a562e2977e0f293750d6c8c610190b60d6442b1d98b49100d45a254841223186510dcc0e2139435f03889e10d6ca5620b89510d5c9a2364424f28ea761038c8be02688ba038824e6ac918e0d58c3612d435729d8a8209f8c360da8af60d58d0633f89ae264890a2be8b6d0d5caf60a1836e29382fa2c0884213d818a0cc89ea28f910d0ccc40292f833a78d424f463809a269809a7e08499038c24e0678b7a17d824e0678b7a27d88ba22f89de9d680e1067c96e0679fe1038c8be6ac8a6e25b897a27b89f227d809a2de8b52015828610184c603891022c8926a2cea6ee201424f22e88be2a5952a51691ee29384121c48c06204875d083c20e0f7a54a22d81d20838eba1ad8d723588e061f687560d6842a1c084fa34391de25f86d61b88735083ceba1ad8d7238187da083a54a1a381d2993843e04e80222449651083ce064558a4e2908eba1ad8d62516875618284e609384f603c820e0d5842a1be833221ba4be0d743330cc83710d7c5de90e994219199190d5c60a139824e0838a4e381915613d80f23ae86b635d8d6251698aa5848b6610a86fa19e8462177a43a6538356497420f3ae86b635d8e0608395fe3ae8e0651687562908eba1ad88b236e842a1be835e81d886e4978a120eda1be342424f4558eba093460b3818eba1ad8d72993843e04e842a182a00e40a460b3ae86b69938e0604e8a4e4558d7651684f67f88b6618280f20fc467f17c9156093c24e49745f317c8ba251645f318f87da2d185f23049fbe342889e0d988c619f93ae4e988464e8891a274845651d424f09386fa037424f10e8b462b58486079822a43588ea31f93de1e58a4e1f1a78237b8f9e1c88ee2306824e88c4357306835613d428b20b8a4e4cb925e2ce8306088878e0a2a1851e3cb4a1e68a4e49783063a694322ce8ae21e384f6373907a7fd943e1be941a12790311e6d366458478f0c186fa3a6878e4eb93ba4cb93964b08ad6591936d1e3c6fa3a6878e55894321bf828a10dcca60fb84351e3c3061be8e9a012943e50692c250a964640c428b3ab878e1ff961a0c18eba458828a1e388861e6879640c428b0a2894a24792c256b488736583061ff8abe1ac8eba4588e9a1e388fa2218c6e39ca35a10348fb1ff878e23e942a0f495ad23ecd960c187fe2af8eba4588e9a1e392c213d88fa50c8a228028c7240c48fb3a68b1a49f47ff1ac8eba4588eae1e383064eb93ba0f38d961ff894a3a6a2ee38289ba13da19a4b093a51e3c6fa4f78a4e1bf878e3a68eba4588eae23aa66a273848523ad3ba01295d51e3c6fa0ca830629082221e3812a4498a4a86993f20618e7623e9dbd1e3d3ae1be93de13d85ce4ee878e06193b238287ff1ff90791e3d3ae13d893e1f686fa0ca8a4222b87aa4ea8e7623e87ce769430756682273069281088cc4626382267e3a1167a1a10e99a848656b878e07582222938e760c188ea49e4227000898e31188a2089822313d8c4651680022638e021d683960e488a21f6a7c656fa0ca28aa54a1a3822128ac8a2380a7c649e81860a29b31089d45a1d6822604a86fa28f842a7e495ae103d27a49f8c76103498f51680021d683923118abe)))) (q (q (q (ReplayFast.packedGroup 6 0xd8dde04c94ba05081b686b8069050d18e01a41330188a4e065803603d81321bf843104cc062293819600d8dde5ee8b9203d81b6068949a1e8806900dc03607840bb46391be01a406303d810e018808249780ba06b832a4828d0202081aa12384aa0ab40bb03d925e0188a4e455810e02e917e28f813230485d209d859d04cd17e2e481ca2f68d128ea822e12492964d840bb455813202e857904cc2760928529018c0f604c8092018934104cca4e45580f6043925e123832a04c81c206682ae0348d0614e835e177413300b815201740f703d83dd034c0d204c40f70538a4e063819603d8b920438e9a0768b3a344905a05084163b18299050cdbe3788141076c14e0768a4e063819603d8b920b381ee0a68b3a07f8b6a42141ef053818e293819603d8b922ce8c2606882ad076c1da293814e063819603d81a22e481e204e8b3a30980c6431805d076ca4e053818e06580f600d8dda2e48b3a36f814100dc0361c78299065c85a02581e200d871e5e440f7053818e065922a2e481ce0d1815a12d89ca2d391be54a8b3a01789ea2828a0e57c886a03d4197463809a2c384b5063ca4e0438286952827e3408d06010922a48c806a3d8809a17781ce36c84621b7815a4168aae1e289920e99429053c10e0f781b606981b22ce80e203e833e05382863418069053ca4e2e484b643183b6485920600d410f377810e455823e18184d9043d1623778a4e136814e21d892201a8f621778dbe3788bca043918a78d414f0a184d9050c27a91080822bb81a242190c662580c904ec3ea124870904cc57a09b8541034c27609a855902ec2461a840af15e859e20d86c101ac87206384f5017e44245640574db860617e8a4e4ec85b606d805613d805e2f881864eb8c6a31d895628893a6484a0864ed880e8db9082409a155015c46e17e860606d93ae01a818608a936e29393b245c916e45d85b64ed80564e980ae08593a9015caea18191727d388160a082063678a3a89480561f981fa0c98b3902ce5c63279f4e0a088162ba8d9e28e9f920158bb239ea2523718c0e2d687e687882b607e40af28588a224c86368128bde41f8bf631088ca1f2898638a8d3e065856501aca9e84f93a9017d3b213d81864eb88e22ea93a62a992124ed40174e989324eb400700185f646380160a1887213d818e017806a20e84ee5ee9e1901ac00646385f6005828621c84f606384ee5ee9e1d019cace215405f00185f600582865ee8b3d005c00646385f61c39b220059aca01798e6a148fb246a8b9a2769b3a2298e2a6ce9b221c380661a59a55019c2be0e489824f3954e565405f001870e01792624789a566ce8662a0e9389017c676001918e6c89af21a5869a69582da6ce40171c384ee001c53a1479aca308805e8039b220019a3a00598e6022843e6ca8b1e229a4326a884561164017147853a6b2800668e814e017a00e6c887ba0fd870e02c806601a9af279f8f863e2801618b82a6695a64e6ce8e2a192876d01ac53a0019a3a02c806a08a851e6b2814e0178c221c3860e02e821202b9aa2925843e162845a6ce8b263e386623c3a33a07b86ce0e99b1502ec05e51640af0279a56008870e1989b3a8e086ce1d386aa37291dd01ac51e14e9aca0019a3a053805e8039b222dd87ba30883f61c391560349aa2050858a02e845a3e18f6e7f0806a639845e0198022027801669582c219886461f59b3a6bc80f28e086b2113406b14e80d26a88142017870e5a781f2022813a6ce864a1989af269584de0d8806a1334007017a00e14e80ae181853a32f9b2a14e805e80380ae6c88b761479aca30888a631790b242e9fba7f090f6639808a02f813279f883200187d102bc2826ca8872639948213d405f14e81da6a880d2952805e68ea3aa6ca9b363329161017c53a0769aa218f851e6b283f61c3814e0dc9af279f8f863e28fc218b876e38a9b3a9939a560a9861218686b22c5a42a11898e602b805e005437314e81da6a8854618f870e1479aca1a09b3a38a83726c5839a13e43731c384522f29b360e68729076c63e050a54a147853a6b28c22100845a12ba33268e9b366c59b2a07683726cf8ce645843739c582062ce41db4588ce66cfa71639f86f208187b5050d45a151851e14e9aca30883fe12098e6100845a79f9a3a05080be4a3a4d1034c5f614e870e30c9aca0349b1613e8f8a18b81da084876e3868e2a1aa9b39084daf21c3863e0849b3a1989a561b4a4c62c9a339084c63e1a086d299541db183852d034c5f614e8c326b28c221c383fe455860632f84c66bc837215b9b3a3e1a64e4019e7e6958142076864668e945a03482121518e11131c5f61bb863e15184c515bcfc20fd8c221c383726cea64e69586460a9861218686b22c5a42a5b084626399a3a02b805e053801513ee65e9c39b368ea9a39131c5f614e870e30c9aca1a09b3a38a8b721db8ffa3b794067cf448317d853a455826e6ca445f17d853a1c38c326b2843e9258b262d79b3a) (ReplayFast.packedGroup 6 0x2d8d0604d800613d823621c400700da54a02d8d0601d851a00140779528c3a01080b601c88ca340813621088360538282242803b3fa883200e4037952804202d8072341813627488da01d8b3a04a84f620d8eba00d86fe254407723689d2007887213d884220d814d01cc04202d8d06952918e13980720a09206050407302da54a463804201d83121df84e60388d06293807202e849a49a810e03440bb010a54a02d918e34084e630e890a27480e204d8b3a04a803a0c1407702d8d02952804246384e630e890a16c89d204d80ba237942a56b83d24e9407346384e602384c1010c0b63418d02952827e0028072038817a09f80b6340a54a3418192002807246380e201d84f6062809a2d480428088a2e21e8a0a27e9e360d6404302da54a3408d0609f800a01c918e06480422c7835a1b7846501dc09a20c88022c884260db8af62108fdd01cc19205d887213d807205797ba01d800501cc19221c84f605d80725ee800613b99a101cc87213d94621448071057c15e2108836144994d057c5127429d22655904e6d44077210883613b999d010c0b609fa54a06481763418d0204d815e010887213d8076068800606b81be16a99aa164884278841af21c84f6643884220d990901dc15e01080b609fa54a0648d06340813630e84262428b3201d922a11a81ae29397ba952819202d8d06010887213d827e34081c26439b8a168830e20e9b6101de54a0568c3602d800a04d815e064827e0108c0651680fe30e840603e855623087ee2b3861e49a82ea17b8075070c0b6002a54a0108c3a04d83a606383160a241af21c84f606f94ee53c8916643404302d827e340a54a46380e20268041068c78a2c283a616a9409010d23201081ce36c815a264878a2c285aa53c415f952819202d8d06057918e2ab813a05ec09a2c3415f1548bcd053c51a637414700181466388b2a6c74147520883663740b7952815e05381360a2a54a04d814605e80b61d6882e51641670f4956102dc14604d80b61ed936e4e5879204d8b3a952815e05393a245c814605e8a4e22b85f21bf93aa13d87aa5168bea1f3841273e40b745c80b6057c1360578165063d43a1d9932d05eca4e00788c690a89c214841670518a4e04da54a1ed816600788c626c828290a85020e987be14841670518136952842a29393ba4ed932e4db93962e28421057cae22ce41471be8145053c0e23ba873d051cb3a04dc146293a54a05781363408d065ce817a06389d2059849a0a080ba05385b1063e54a057813630e84062bb827e056a66a537a0be0e082ae30d870227d97ae06c809a0688a9505ed2065379269059e54a051813634188da340973a293849a0a0817a2b54137057814695281667e3827e0a0920601e89d20078afa04da1464eb86b6128875a1a78ed9059e54a057838230e81462bba66a8a7a0be1cc831a27d8a0a2a589062a6816601e81360a389d2231881214286b60398afa4eb8ea60b48d3a0e48a1e15f4167059a549057c14695284e60b7827e0db8af605789ae0e3818e13d88422c08cfe5ce899256b418f051a54a05789ae17c85e1057c14695284e609f878a2bd82de0db8a4e3408d065ce8b0a2648b020be94f2125884216685aa13d9c8e21c86de04e922a118414795283fe0cf818e02583c209f926e051922a073805e04c801e2c78b22173815e0d0907232e899e3a68eba0d2877609093a1063e54a463818e46a82e24798195063c69a063828206b833e07ca54a463a5ee13d81c207282e607141cb2bb8c3a90083ad070dfde0bd81a33aea8762b4418f0ffa54a0a3808a068805e04c818ea0f41a30ff801a06841af480a549068c02e0ab419721c81c613d418f28289ea46391c221a417b27485b2237817a11f851a69f417b237851a6a9414f2378ad504ec0e227f4107796883e799406b0a3915500dc6ca14585fd007c01e2668069007c03617d8036007810646388c604e809a0028b0e26b413b2318036007918e04184e601e8d0604e80d2050c49a293413b293896e00d801e46388c601e8d061df84e604185de49a8e6a043c2321ba86e618c8801034ce6a08ca021007c142034810e46386b64588eae3808a1a1ae880a2988aca04e88da33080ba279801e9a4a34104ed182773801e274884e27989024aa410f458a27646384e62748cde33288da02e8b8e2ec89e65a3801e8ed8f59034cdca00040bb19b8516193403700d80d2455403702e916213680360df813a04340bb04380ba0028d1502ec0ba0df84b502ec0ba0434143002800104ed1be12d410f0a79156043813a15e825a152413b09c8256159410f150855a099856103dc69a180406329388c61de850e122852100dc03633b8cca1a1403715e8cce1a4400b043806200282869528d0601a80e2063400b01880f60438b92293819600d827a04481324ae800a0508cfa8fe813a5ee8179050cd121a1866a8988571002cc6a344823a89883ba002853e11d858215341330ca805d00dc06229380f6)) (q (ReplayFast.packedGroup 6 0x31fa819000c00249e4023000916201084f603980aa00a80220e88071008c02a042802201cc8168a2925d008c02a293844a205803628f843a23a8072365879645585c20088c1a05f8c127eda79a361808e90a803e25e93563ed8dbe6ab402300da5c60088c6a2b740e701084f62ac80e5042d3de50640e700095ae13a8135010c042042802a00080e62b895cd039c0420428832039800204dd27a0f4942a46492d5042c83258680e717388e9010c04202a404701186fe10d404339780420128036039813a0fb945a1bf8029039c002052407300190cd010c832039943201c804205085ad01cd41a1e5919239787b600091620a2925e22280728de818e4be8a461b640e7000916200a83d200d8e5e011813a0fb817902ad5ae13a92d900ac03600a8b3a000836623a402b000916200a804604e409f3498d36707402b2ce93de3a984a629340271e5879250f402307581e67d38ad5000c0020128036062802223a9f6e44ba09651ca80e239a35e3a94023008915617280021738a3a3678aee32f8e761819836225a07e5b0a1be5e58caa2844023000a11600085ce10e8aee008a2ae0bb804a32f8b7d008c002012930256f82ca2ad818a0c785ce0088e7600a809e5db8036009409f28ea79a21a80e61f2810900ace76012930256f82ca00d8bd2009c02696688a9009c1366f78cde6f6402300a85ce32f812200685ce1358472008804a4c095be0b295ae10e8e7600980a2953809e21c909a1d18d9e3778e85009ca3a00d9bda6fa815e377802500ac5ce28e8d9e012843a00d8206205a07a7d2802a2988e76539832a34d80aa4c081223c295be0b29f9204dcdde6fa400300083d204f818a00087920c8837604d91fa566a17e56b81923ab88d1064ccbe2df813f062800204d8cbe228813e23c83d24978b3a11b813a00da14610395ae96484621bf953e35387621c18dca148414735586d904fce0e0f487da1e483220f29302497a27a2b1896e85386c613d837632f95ae163922d02cc14204f40030a2943204d818a32f925e11b8a4e171844a0f892ce00085fa063813e90a8585000c1b650c80020a3829690a80b20e5819102cc28e15a812a30f4003464943232f96c205181920e5856a255908e13d80b20004193464803632f9a9e6ab895642380b213d414716183966a3413f063801d04dc18a04d943e0a2803650c9f6e44d813e0f892ce0f991562aaa00213d919232f88a285388f2812908e2ef9f4d04dc7b600d818a32f83760c8879204d94127db91363d183d249783aa07581ea56b888a7d3a29624284f6111a4de9a48c1651ca1462f89d9d04dd41200d9f6e31c913283190e20f48fea2ce925e93a95ae00d819213d814604d41934b086fe088418b4f7816650640f70298b9e86ba34203da00d05ac4b2458408725b8a02021832605a84e5061c03613f41836688836210999d05dde1e786883a669410721c84f605d818204199b9060c83621099b505dc87213d9e6666f883a79741430508175033c0ce8878af505ec6fe516417305c847a3779dbd05dce021a98dca1ae415f4a989322479599053d3a225393ad052c046458414713da58e2509599050cace01191622028c52089413b2d293b504dcac2293410f254801d042ca1e0d4898901ec03619c865e17a4047043810a3ae804601e8d7a1f6813625a410f3ae807a051410b01e820e0118d7a001852614e836a4d5813901eceba0118d7a00d810a0018bf20b582e201e410b00d84fe4868109011ceba1ad40370118e9a380a7c60618812050810e00188c61ad8ba27efa4ae51684f6051921a1d680364ea87ce4e841472e886b6001896a00186b63588d7259389c5050c18604380060118e9a08386b62e891e2074410f0618046043820e3a688124d584e21ad87da04d813b110925d04dc8121ad8d6235c820e18584ba8d1852627190f28a08d1a055410f061804613887da22b8e9a5169156231875a043873e082936e06093aa4e8867e16f84f61ea87ce17d9add043ce0201140d3504943d02ec22a497407728f84f5011c18601184ca1bd807632f83662ce40b7132829217340770618ae2011c0460c088c501cc7f22d0404701193760128b89011c3d22e2403b074803a2c184b6056927648592722e492b61068b3900ec1d200e84b6056809a07389a604e916201c8076011407312d81d2465890d011c1d200e84b6056809a0738aa2269813a458804633789d5011cdde01184fd00ec07200e818613f8dde039801e00d89d621c83d900ec0e60078036052a5ee00e40770618dc613f4073039801e00d8072374887101cc4f620f8dd227540430f4828900ec4f620f89d500dc5061e04007952813602d8d06010807200184e6065882e46a400704d8b3a02d8d029528c3a001801e0a0890a00d88d60108072232813604a84f64ae803a1a886921698569001c036235a54a01c804202d8d06340813632f822a00186be01d82821dc851a6cb85a64ae407721c84f61468145001c072) (ReplayFast.packedGroup 6 0x12952a029819e0458136278853a0918bc2093807206286fe04b41170298b9e0458c6205941172e783fe403815a0454177258893a56b41673808e0e3af8a9229983fe2eba84d056cb9e0298ec2064414f0568199015cbce0608175000c0020154017000801504fc002053411f00083cd040c0022ed40fb000879d03bc0024e940db0009395032c0024ea409300092bd021c0024db4063000932d010c13e083403f011818900cc00200c91621f6804223281fa80384e6018938a293803e02480860a184ba2f8804a0578046062888e1c981fe03481ea0d38051021c09200f8da2293806600c8042232a00e13989e23a091622cd8b1e1f6a66e36489962b187f605988822338be229c88920cc80da032824a01480860ae803697a8dca0a3816a7c340db0008016319409301088ca2cd8b1e019835601088ca0288b1e093803e07e80320008da237a80660158ebd00fc0422328b1e1f68116024803e028824e064a6b22b188ce29ca26e0cea061024c0024e28042232a00e374807b3778079018d1620198061010c032458806601080633138139010c00200c91622c781b606e843e29385da01080622ec8bca46b89624eb4063000803245882460458bba257a0864dba5da4e9404306d81fe00ccbfa0a2945a2cd8b1e0198042018855e02480da364807a1ab8d0200c82124d496d900cc0ee2978a5a0a2945a0248b1e010855e2cd806601880da364807a34086ae2cc842600195ea09e8af606e935229396da00c40ef0a2945a0248b1e010855e2cd806601880da364807a34086ae00195ea23081f629f8a7206e8a4e4d496da084827a00cc0320818c6500ccb3600c882a0478639036cb362c780662b189b5024c28a010806203e8eea0368ac62308a722248b3210985360248b362cc87da0ac9a0a09480520ce8d65036c0420188b320a2842603e8eea9468535031c04605f4063010828a2c7809a01880c60c2819201d804a0d88189031c0420a28062293800657a945a05989a209e80f2616836203b4063293809a00195ea5168b322c780661f68062059827a03c81de0fc81024948205018e00e5168b362cc8b1e1f68d92064807a1ab804a34093524368bd5010c28a00195ea5168b1e232a00e0188d0a368804206b8a4e41793522f5804a064827a85d8c65010c0620a288ca8038e820018b362c7806600f83562c780a20938da251687da010805225e82b20aa874208e8a122e188f601240432c7824e3688b3620a8bd6031935203687520108192062403f232803e224a5823c840630a288ca8038036516806634080622cd8b1e21983561d240632f2828a34088ca80384e603880365168cbe2c7806612e87264e382920938a3285d80a2988865e01842930008bc62f08b362c787da8f2806645a896e1fd8fb61e7428b07e8b1e2fe82462f295ea179800209184b646581b629391ae4eb89364e941fb0a288c9077c0022bb81fa07796d509ec92e09e428b80381d1019cace215806637281421f6873e1ad8dfe2788eea35d8d7240581ba8bd83be0c2824e43683260a44067000938a00d81421f69be2019873e1ad8dfe2788eea35ca4e240581aa06e824e43688660a281920a4406737280650a5c07628d81910a4c04aa1c428f2a38a7229f872697aa1f10a2c7da0ad833a8e042871c68596712865a749428302a80b2014422b07a8229068ca622a286b9000c00212181a109fdb9a6d58496645427b25695ad09dcbb201f427353e80024eb426f01f8bba2eca085099c7664eb425b072825d01cc072032818903ac0ea10742573479161092c0ca4ef42472438f29090c13e458423f222820908ec0ca28482060514237458813e0854233132916108ac1b607c422705081b69704223072805d087cb96064421b2b89161085c38a05f4213012817d083c0460e28189082c38a241420708a8cd1066c22a066412f08a812d080c22a08641ff08a860507ec22a08741f708a85f507cc29e45541ef0a59155048c12245540d3034915507acc7a45541b706d915506cc1b245541e309f9155076c28645541cf0809155072c20645541c707d9155069c1a645541130449155070c2824554007001915505cc1726e341bf0e083c506bc03626f40b71ec80b5063c14206341a3000927d043c14204341970508951064c832201418b21e84f505fc86a13d41671f784f5057c7e613d412304884f5051c85213d413f30484f504dcbfe13d412b1fa84f5049c7e213d411b30284f5045cc0213d410b21884f5039c85e13d40d304584f502cc11a13d40ab04984f501cc81e13d404b20684f5011ca3a13d404328c912100ad3c634a849615d40030008afe7e38001009c8ea034402324a9efd000ca4e011804a4978042042844a0008042011804a2aa810a00d802200a8ae21ed802650f8d96591a16650984f604aa28a02c887e06d8145011c04200d800200a9432011802a2b88001010c3760598036000802a0f480221e481ea0c883aa3d2913a0108ae25754043))) (q (q (ReplayFast.packedGroup 6 0x28032012801a12d807a0558bca8ef89aa22e88be0048b92000827a04990920e080b900cc01201e80022f3802f2568271004c07a001800a006800202e802e00c804e012801209a8105013c1561e994e500cc07a001802a095802e00080de00c81160d8866500cc00a012800202e807a00180de06a81ba2e490c6290a0be08b80be081821500ac02a00bc00a06a81ba005840a431a10900ac016000804e001802200d807a1eb805279d8cde79b401b001807a091400700080de002801a293853a01e800200180661be86fe00c846600a84aa3198272256893601080ed00ac00299a80b9001c00a006853a01e8056005832a2bb8a4e00d807a29086fa539802a033817a0d8800682f865e08b8dba512401b02a8001002c00207d801a02580a201e8bce03880b2000800a1f680ba04c9216232401b02580a201e8002006819632080ad006c09a0258036028807a000801a00b810602b826625688ee02e808a037907a0ca83867fd80862fb93de127802622587ae1e1402f3208001006c0960288002006802e06688c9022c08a020839d026c02204e409700085d6026895e0438aa2025814e13c409b0438002031809a053810e031800217584f205d809a00080ea08f40c700085d6008811213c893a031838a31395b5044c002175807a041a176053810d031c07a031410f01e800209182a222d895e46d823e05d407b038810e293802204e80023748242377807a03c8b11043ca4e00d8002176807a1be8dde04498a279b989e686810e1fe817101ec3621bf8dd205ea6ba01e4113000896209c410f000a21e07d80a503ac15206640e3037800102dc0b64584043010916102accbe07f40a30389161023c716458407f4b5916101ae16245840673409161016cc9a45840573429161014ccbe3af402300080de1bf8065007c5c2021401702e8001002c0aa037400725d897a0d886fe05e86fa18e886d000c0160078006014800a4588a4e2f8800204d80ee32c8021002c00a2328b8e0078006005807e00c952a03a801e001801600285fa02982760168053014801e001801600288ca2e3826d014c00a232888a056801e0019162005800a014808e0158a4e4ef8be23c7821e0d8828605e40574638049014c00a01a81ca005949e3c78a9a0158192028805282199862ce4053002949e2a68036007800645885b60058c6a0148a4d015c00a01a8036007800645885b60058b1e2e78a4e7cc8c6633280532ea827100ec0be071a28e014401f002801e04b4017002803a04b800601581c208f80160008cb1033c3fa14840170158036070823e0019162000816a03380167c140a701288c9015c056195803a293800600d80a62f3804a043800205a9d2e68984967c3410f0018002033cebe089806635e81a1029c03a015865600288ca0128126016cdde00d8a4e001800205a98be62e805a74b9dd211e9a25015ca4e0019162021800232c802608f888a07281d60898e9e2398b3a1be80d900ec01e00185f9007c00a232918e074400b002801e029805606d811a49b8039015c1b6050805604e40a7007800a06d80a646f8aa1029c01e00281b6029825e4708039029c1b606981b2485810e1f680a607281ce01483862ce401f00281b606981b200181e2076916200787da0ab818e033801608f895609c40cf02180ce97580ee04d8a51033d1ba033400b06d814204e800a015cc4e458400b06981b600180e2044805648581b603881a606c8009015c01e04184d2015411346e8d11002c006293800a04185ba021400b0018d1e00281961f682ae2ce81124fe412f04b88c900ec03a065800a061415b20981ce241412f01281d1042dd1e76f847e7c040c3030832a04b40eb2e380ea042a34a00c807d04dc08631d80ed045c72612d40ff0f5806103dc162039c0be08040a709c892603b404b80386fe01280922ce80f6021830600d813a29383fe1bd93de129802602d8c4a45840730019161012c0e6147804a19d8af1012c0720e1804a54a819e83b80a5039c0720e180a606a84ba22d40a72e780a60a583fe014832e1da828204d819101cc0de01280a606783fe06d8072045800622d861612e815a059816e02f8ee6051810a03980fe3448b3a1eb83360888f663ed416f06d811600181f1059c1b601c8116001822a056c0a62e78192056829604d415b07c80be4ef41379a5a4c681b407306d81ee06d800601c8069045c1b63a0807206d804a2cb851e07c407306d80a601c811607088b63b986260e188aa2ce4117059811606d804a54a80a62e7819e0ff81ea0e1811206482f201481362b1816e9004117012807206d81660298b9e0ff811604da85207b41372b6a5f614c411702983fe00b81be2ce407305981b654a80ea0ff819e029804a04d8ac6056811601c416706d8e81056e0e222294a641d413701280a62e783fe064a37603481ea41d811601c823e0728b39045c1b60ff81c21478b8297d82ad01cccb2091404b01281b6278404b2e783fe403815a) (ReplayFast.packedGroup 5 0x401f2c68001006d31e000401793a8001004cc4a000400b25280030008009001c6fa0244003000813e001400b00080160098036021800a03b8c7e0528101002c002021801200580260c1803609c800a382907a7fd8019002c00200d82720c1801200180ba0ca838a01a800a8bb907a7fd80860058026006c14a1be813a12780d9002c38a09c8ae61f68a16032800a04a8f69005c21a004c0de001400f0008305001c0020058306036803609c800e03b80060068025001c21a001400f000800609c801603687da0c18012052807e003813a009811e24f8a2212f4013001832a072a0bd001cb3a00082720248a2600d80061f68306005807200b802a03b81ca0078012020809d00ace0a420902641e903624f802a87281d631a825e212824500bc07200b800200d87da05280b6090810231a8f2900bc0061f681ca007820a91080820348379001c0020018016036830601c827207c81ee052813a08c8026365802e03b81ca03e803224f868900bc002009827200d80da0c1801b5918085001c072006800209c830607c81ee0a8800624f81ca00c401b000802e00f827200d80ee15187da0c1807207c81ee075802a00c803a0ec801900fc07207b81ca20b403307a8b3900bc072074402b0b18971008c0fe09c401f01c8259006c0021f680b60098036052801e0108019007c00200980361f680d20488222006c0ee0408c7e02140177e38afd001c0020014013072808d003c1ea010400b0118235001c30624680ed000c016038800a004800604b8a4e00380660298e8200d807a000a7728ea810a09894b1003c01a004800229380ba037801e03c800e85d82065fc8021003c00a00188a265498e21569a12003806e307864210b40230ca800a00180a61398e820088001007c00200680ba002807a037832a2bb800629380a61398e821958076007818a008c0f60ed401f002800602988ca01e8a0627b814678d8c65006c00202e80063a088ca000801a975827a057801e53e802203083b5008c00297595ae079800a0018a4e029807a6ae95d631f827d007c93603b401b000801a00b8655006c00a00180a6139816201e800209e80f608080d600f401300080aa002812e001c00a0048002006827a00c81aa0018b9206e80de03980b20a0832601780b9006c07a001802a0958022006813a0008dca36f8de22938ae600780de02e889a0ca8a1223fa0bd00cc07a001800a00a801a00c804a22e84b6055804e01682fd013c006)) (q (ReplayFast.packedGroup 2 0x987da00d8272002801204ea2ae3aba1ba0328086812907a40d801620880ed000c002018808600d8006036801e29340070068005000c382021801a02480369dc9f8e07593de0008a4d006c022003803609c800a289a2ee41e9ff602182720069f8e4f7402b04e8013004800d000c8e6) (ReplayFast.packedGroup 1 0x2a00180028488025001c00e0188002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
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
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  intro h16 h32 h54 h78 h84 h87 h92 h93 h96 h104 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34294 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1780,(zp false [23,29] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨(R u124 Z2662 124),(zp false [9,23,33] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z164,(m.conC 8 (by decide)),Z164,Z164⟩,⟨Z1109,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1109,Z1109⟩,⟨(R Z2043 u104 104),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2875,(zp false [17,30,63] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z333,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),Z333,Z333⟩,⟨(R (R Z1251 u87 87) u96 96),(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [9,20] [40] 1 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3376,(R (zp false [39,51,63] [] 0 0 (by decide)) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z934,(zp true [14,38,61] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1856,(zp false [24,63] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u54 Z2736 54),(R (zp false [9,39,63] [] 0 0 (by decide)) u104 104),(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z194,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨Z1138,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1138,Z1138⟩,⟨Z2061,(zp false [3,17,24] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2953,(zp false [18,20,51] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z360,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z360,Z360⟩,⟨Z1312,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),Z1312,Z1312⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [5,9,18] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3203,(R (zp false [23,29,39] [] 0 0 (by decide)) u104 104),Z3203,Z3203⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1514 93),(zp false [17,23] [40] 1 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk113.1.2.1.1.1,(zp false [5,54,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 47 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z995,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z995,Z995⟩,⟨Z1890,(zp false [33,51] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2809,(zp false [17,20,23] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z263,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z263,Z263⟩,⟨Z1158,(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1158,Z1158⟩,⟨Z2175,(zp false [3,18,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u124 Z2987 124),(zp false [18,29,30] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z385,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z385,Z385⟩,⟨Z1342,(zp false [5,29] [40] 1 0 (by decide)),Z1342,Z1342⟩,⟨bk109.1.2.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3255,(zp false [24,29,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1554 93),(zp false [17,63] [40] 0 0 (by decide)),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u93 Z1088 93),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1990 u104 104) u118 118),(zp false [57,63] [40] 1 0 (by decide)),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u54 Z2841 54),(zp false [17,23,57] [] 0 0 (by decide)),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [22,61] [32] 0 0 (by decide)) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1207,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96),Z1207,Z1207⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [18,51,54] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z469,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z469,Z469⟩,⟨(R Z1382 u28 28),(zp false [6,23] [46] 0 1 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.2.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3317,(zp false [29,51,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [18,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 33 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z894,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z894,Z894⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2671 124),(zp false [9,23,63] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z172,(zb 61 1 (by decide)),Z172,Z172⟩,⟨(R u54 Z1113 54),(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2048,(zp false [3,6,51] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R (R Z2889 u104 104) u118 118),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),(R (R Z2889 u104 104) u118 118),(R (R Z2889 u104 104) u118 118)⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [31,61] [32] 0 0 (by decide)) u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1275 u29 29),(zp false [3,9] [40] 1 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2241 107),(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [20,30,63] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,35,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(zp false [9,33] [40] 1 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,29,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3390,(zp false [51,57,63] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 39 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),Z958,Z958⟩,⟨Z1867,(R (zp false [29,39] [40] 1 0 (by decide)) u104 104),Z1867,Z1867⟩,⟨(R u54 Z2750 54),(zp false [9,57,63] [] 0 0 (by decide)),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1145 u118 118),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2065,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),Z2065,Z2065⟩,⟨(R Z2968 u60 60),(zp false [18,23,29] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1316,(zp false [3,57] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3208 u118 118),(zp false [23,29,63] [] 0 0 (by decide)),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1518 93),(zp false [17,29] [40] 1 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,17,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 48 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1002,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨bk109.1.1.2.1.2,(R (zp false [39,51] [40] 1 0 (by decide)) u104 104),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2818,(zp false [17,20,33] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z270,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),Z270,Z270⟩,⟨Z1162,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z1162,Z1162⟩,⟨Z2180,(zp false [3,20,23] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z2997,(zp false [18,29,54] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R Z402 u104 104),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u92 Z1346 92),(zp false [5,33] [40] 1 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk109.2.1.2.1.1,(zp false [5,18,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3262,(R (zp false [24,39,63] [] 0 0 (by decide)) u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1589,(zp false [18,20] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,39,51] [] 0 0 (by decide)) u104 104),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 54 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1097,(zp true [21,35,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R Z1994 u118 118),(zp false [3,5,20] [] 0 0 (by decide)),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2846,(zp false [17,24,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1214,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1214,Z1214⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,24,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [18,54,63] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z478,(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z478,Z478⟩,⟨(R u92 Z1388 92),(zp false [6,33] [40] 1 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [5,20,63] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3322,(zp false [29,57,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1754,(zp false [20,23] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z906,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z906,Z906⟩,⟨bk107.1.1.2.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u54 bk49.2.1.2.2.2.2 54),(zp false [9,24,63] [] 0 0 (by decide)),(R u54 bk49.2.1.2.2.2.2 54),(R u54 bk49.2.1.2.2.2.2 54)⟩⟩,⟨⟨Z180,(zb 62 0 (by decide)),Z180,Z180⟩,⟨Z1123,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1123,Z1123⟩,⟨Z2053,(zp false [3,9,24] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2893,(zp false [17,51,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z351 u87 87),(zp true [35,41] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1283,(zp false [3,18] [46] 0 1 (by decide)),Z1283,Z1283⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u54 Z3169 54),(R (zp false [20,39,54] [] 0 0 (by decide)) u104 104),(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,37,55] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1500 93),(zp false [9,54] [46] 0 1 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1879,(zp false [29,57] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u54 Z2759 54),(zp false [17,18,29] [] 0 0 (by decide)),(R u54 Z2759 54),(R u54 Z2759 54)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1150,(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1150,Z1150⟩,⟨Z2069,(zp false [3,17,63] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨(R u124 Z2973 124),(zp false [18,23,57] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1326,(zp false [5,9] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk109.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3220,(zp false [23,33,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1538,(zp false [17,33] [40] 1 0 (by decide)),Z1538,Z1538⟩,⟨(R u54 bk49.1.2.1.2.2.2 54),(zp false [6,18,33] [] 0 0 (by decide)),(R u54 bk49.1.2.1.2.2.2 54),(R u54 bk49.1.2.1.2.2.2 54)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 51 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1011 u28 28),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1943,(R (zp false [39,63] [46] 0 1 (by decide)) u104 104),Z1943,Z1943⟩,⟨Z2830,(zp false [17,20,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z276,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),Z276,Z276⟩,⟨Z1166,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1166,Z1166⟩,⟨Z2201,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z2201,Z2201⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [18,30,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z406,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z406,Z406⟩,⟨Z1350,(zp false [5,54] [46] 0 1 (by decide)),Z1350,Z1350⟩,⟨bk45.2.2.1.1.1,(zp false [5,18,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3267,(zp false [29,30,51] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z724,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z724,Z724⟩,⟨(R (R Z1594 u29 29) u32 32),(zp false [18,29] [40] 1 0 (by decide)),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨Z2575,(zp false [9,17,20] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 55 3 (by decide)),Z139,Z139⟩,⟨Z1101,(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1101,Z1101⟩,⟨Z2017,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z2017,Z2017⟩,⟨(R u54 Z2853 54),(zp false [17,29,33] [] 0 0 (by decide)),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z309,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),Z309,Z309⟩,⟨(R Z1223 u32 32),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [20,23,30] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z485,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z485,Z485⟩,⟨(R u92 Z1392 92),(zp false [6,54] [46] 0 1 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3337,(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1769,(zp false [20,30] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨Z2647,(zp false [9,18,54] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z930 u84 84),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 62 3 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1129,Z1129⟩,⟨Z2057,(zp false [3,9,57] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1293 93),(zp false [3,29] [40] 1 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [5,6,29] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3188,(zp false [23,24,51] [] 0 0 (by decide)),Z3188,Z3188⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1507 93),(zp false [17,18] [40] 1 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 42 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z988 u87 87),(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1886 u104 104),(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2796,(zp false [17,18,51] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z244,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),Z244,Z244⟩,⟨Z1154,(zp true [26,37,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z2983 124),(R (zp false [18,24,39] [] 0 0 (by decide)) u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z372,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z372,Z372⟩,⟨(R u92 Z1334 92),(zp false [5,20] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk109.2.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3236,(zp false [23,51,54] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1544 u29 29),(zp false [17,54] [40] 1 0 (by decide)),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u54 bk49.1.2.2.2.1 54),(zp false [6,23,63] [] 0 0 (by decide)),(R u54 bk49.1.2.2.2.1 54),(R u54 bk49.1.2.2.2.1 54)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 53 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1065,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1065,Z1065⟩,⟨(R u54 Z1962 54),(zp false [51,63] [46] 0 1 (by decide)),(R u54 Z1962 54),(R u54 Z1962 54)⟩,⟨(R Z2837 u87 87),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z286,(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87) u96 96),Z286,Z286⟩,⟨Z1174,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96),Z1174,Z1174⟩,⟨Z2205,(zp false [3,23,30] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1360,(zp false [6,17] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3292,(zp false [29,33,63] [] 0 0 (by decide)),Z3292,Z3292⟩⟩,⟨⟨Z767,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z767,Z767⟩,⟨Z1617,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),Z1617,Z1617⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 57 2 (by decide)),Z160,Z160⟩,⟨(R u54 Z1105 54),(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2022,(zp false [3,6,17] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2859,(zp false [17,29,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z323,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),Z323,Z323⟩,⟨Z1243,(zp true [38,41,55] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,29,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z499,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z499,Z499⟩,⟨(R u92 Z1442 92),(zp false [9,17] [40] 1 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u16 Z2453 16),(zp false [5,24,51] [] 0 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3359,(zp false [33,51,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1774,(zp false [20,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨(R Z2653 u60 60),(zp false [9,20,29] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1781,(zp false [23,29] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨(R u124 Z2665 124),(zp false [9,23,51] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z165,(m.conC 0 (by decide)),Z165,Z165⟩,⟨(R u54 Z1110 54),(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z2044 u104 104),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2884,(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),Z2884,Z2884⟩⟩,⟨⟨Z335,(R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u96 96),Z335,Z335⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(zp false [3,5] [40] 1 0 (by decide)),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,30,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),(zp false [9,23] [40] 1 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk49.1.1.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3378,(R (zp false [39,54,63] [] 0 0 (by decide)) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z936,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z936,Z936⟩,⟨Z1858,(zp false [24,63] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R u54 Z2742 54),(zp false [9,51,54] [] 0 0 (by decide)),(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1142,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1142,Z1142⟩,⟨Z2062,(zp false [3,17,29] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2963,(zp false [18,20,57] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1313,(zp false [3,51] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨bk45.1.2.2.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3205 u118 118),(zp false [23,29,51] [] 0 0 (by decide)),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1515 93),(zp false [17,23] [46] 0 1 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,57,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z996,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z996,Z996⟩,⟨bk45.1.1.2.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2810,(zp false [17,20,24] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z267,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z267,Z267⟩,⟨Z1159,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96),Z1159,Z1159⟩,⟨Z2176,(zp false [3,18,54] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u124 Z2988 124),(zp false [18,29,33] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z391,(zp true [7,25,38] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1343,(zp false [5,29] [46] 0 1 (by decide)),Z1343,Z1343⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3258,(zp false [24,30,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1563,(zp false [17,63] [40] 1 0 (by decide)),Z1563,Z1563⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1091 u87 87),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1991 u104 104),(zp false [57,63] [46] 0 1 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u54 Z2842 54),(zp false [17,23,63] [] 0 0 (by decide)),(R u54 Z2842 54),(R u54 Z2842 54)⟩⟩,⟨⟨Z296,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),Z296,Z296⟩,⟨Z1208,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),Z1208,Z1208⟩,⟨bk43.1.2.2.1.1,(zp false [3,23,63] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u124 Z3089 124),(zp false [18,51,57] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z471,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z471,Z471⟩,⟨(R Z1383 u28 28),(zp false [6,29] [40] 1 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3318,(zp false [29,51,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z776,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [18,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z897,Z897⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,54] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2677 u84 84),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z174,(m.conC 7 (by decide)),Z174,Z174⟩,⟨(R u54 Z1114 54),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2050,(zp false [3,6,54] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2890 u104 104) u118 118),(R (zp false [17,39,54] [] 0 0 (by decide)) u104 104),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨Z348,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),Z348,Z348⟩,⟨(R Z1276 u29 29),(zp false [3,17] [40] 1 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1497 93),(R (zp false [9,39] [40] 1 0 (by decide)) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk49.1.2.1.1.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3412,(zp false [54,57,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,(zb 41 0 (by decide)),Z35,Z35⟩,⟨Z959,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87) u112 112),Z959,Z959⟩,⟨Z1873,(zp false [29,51] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u54 Z2754 54),(zp false [17,18,20] [] 0 0 (by decide)),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1146 u118 118),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2066,(zp false [3,17,51] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R Z2970 u60 60),(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z365,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z365,Z365⟩,⟨Z1317,(zp false [3,63] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3209 u118 118),(zp false [23,30,63] [] 0 0 (by decide)),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z593,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z593,Z593⟩,⟨Z1519,(zp false [17,29] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.1.1.1,(zp false [6,17,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 48 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1005,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [39,54] [40] 1 0 (by decide)) u104 104),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2819,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Z2819,Z2819⟩⟩,⟨⟨Z271,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z271,Z271⟩,⟨Z1163,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1163,Z1163⟩,⟨Z2195,(zp false [3,20,29] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u92 Z1347 92),(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2328 109),(zp false [5,18,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(zp false [24,51,63] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z685 16),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1590,(zp false [18,23] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,39,54] [] 0 0 (by decide)) u104 104),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1098,(zp true [21,37,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R (R Z1995 u104 104) u118 118),(zp false [3,5,24] [] 0 0 (by decide)),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z2847,(zp false [17,24,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z300,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨Z1217,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1217,Z1217⟩,⟨(R u43 Z2225 43),(zp false [3,24,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [18,57,63] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z480,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z480,Z480⟩,⟨(R u92 Z1389 92),(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,23,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3324,(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,(zp false [20,23] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨Z2626,(zp false [9,18,33] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z907,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z907,Z907⟩,⟨bk107.1.1.2.2.2.1,(zp false [24,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z182,(m.conC 6 (by decide)),Z182,Z182⟩,⟨Z1124,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z1124,Z1124⟩,⟨Z2054,(zp false [3,9,29] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk49.2.2.2.1.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z352 u87 87),(zp true [35,61] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1286 93),(zp false [3,20] [40] 1 0 (by decide)),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,54,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u54 Z3173 54),(R (zp false [20,39,63] [] 0 0 (by decide)) u104 104),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1503 93),(zp false [9,57] [40] 1 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,33,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1883,(zp false [29,57] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨(R u54 Z2760 54),(zp false [17,18,30] [] 0 0 (by decide)),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1151,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1151,Z1151⟩,⟨Z2072,(zp false [3,18,20] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨(R u124 Z2975 124),(zp false [18,23,63] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z369,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z369,Z369⟩,⟨Z1327,(zp false [5,17] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨bk109.2.1.1.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3232,(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),Z3232,Z3232⟩⟩,⟨⟨Z606,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z606,Z606⟩,⟨Z1539,(R (zp false [17,39] [40] 1 0 (by decide)) u104 104),Z1539,Z1539⟩,⟨bk49.1.2.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1042,(zp true [21,25,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u54 Z1955 54),(zp false [51,54] [40] 1 0 (by decide)),(R u54 Z1955 54),(R u54 Z1955 54)⟩,⟨Z2834,(zp false [17,20,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z277,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z277,Z277⟩,⟨Z1167,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1167,Z1167⟩,⟨Z2202,(zp false [3,20,51] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [18,33,39] [] 0 0 (by decide)) u104 104),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1351,(zp false [5,57] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨bk45.2.2.1.1.2.2,(zp false [5,18,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3272,(zp false [29,30,63] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1610 93),(zp false [18,29] [46] 0 1 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 9 (by decide)),Z141,Z141⟩,⟨(R u54 Z1102 54),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2018,(zp false [3,5,51] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u54 Z2854 54),(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),(R u54 Z2854 54),(R u54 Z2854 54)⟩⟩,⟨⟨Z310,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨Z1224,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1224,Z1224⟩,⟨bk107.2.1.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [20,23,33] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z488,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z488,Z488⟩,⟨(R u92 Z1394 92),(zp false [6,57] [40] 1 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,23,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3352,(zp false [30,51,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z792 16),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1770,(zp false [20,30] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨(R Z2649 u60 60),(zp false [9,18,57] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z931 u84 84),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1849,(zp false [24,51] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,30,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 62 4 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1132,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1132,Z1132⟩,⟨Z2058,(zp false [3,17,18] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2942,(zp false [18,20,23] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z356,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z356,Z356⟩,⟨(R u93 Z1299 93),(zp false [3,29] [46] 0 1 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3191,(zp false [23,24,57] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1509 93),(zp false [17,18] [46] 0 1 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk113.1.1.2.2.1,(zp false [5,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z990,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z990,Z990⟩,⟨Z1887,(zp false [30,54] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2797,(zp false [17,18,54] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z247,(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),Z247,Z247⟩,⟨Z1155,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z2984 124),(zp false [18,24,51] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1335 92),(zp false [5,23] [40] 1 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3237,(zp false [23,51,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1545 u32 32),(zp false [17,54] [46] 0 1 (by decide)),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u54 bk49.1.2.2.1.2.2 54),(zp false [6,29,30] [] 0 0 (by decide)),(R u54 bk49.1.2.2.1.2.2 54),(R u54 bk49.1.2.2.1.2.2 54)⟩,(zb 19 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 53 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1067 u29 29),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1965,(zp false [54,57] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2838 u87 87),(zp false [17,23,33] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z289,(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87) u96 96),Z289,Z289⟩,⟨Z1201,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),Z1201,Z1201⟩,⟨Z2206,(zp false [3,23,33] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,39,54] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1371,(zp false [6,17] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R u124 Z3295 124),(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [18,51] [40] 1 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.2.1.2.2.1,(zp false [9,17,33] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 57 3 (by decide)),Z161,Z161⟩,⟨Z1106,(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1106,Z1106⟩,⟨Z2035,(zp false [3,6,18] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2865,(zp false [17,29,63] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z328,(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),Z328,Z328⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(zp true [38,41,62] [] 0 0 (by decide)),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨bk107.1.2.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,24,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z500,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z500,Z500⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [9,17] [46] 0 1 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u16 Z2454 16),(zp false [5,24,63] [] 0 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3372,(zp false [33,51,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1775,(zp false [20,54] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨(R Z2654 u60 60),(zp false [9,20,63] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(zb 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1782,(zp false [23,30] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨Z2666,(zp false [9,23,54] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z166,(m.conC 1 (by decide)),Z166,Z166⟩,⟨(R u54 Z1111 54),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z2046 u104 104),(zp false [3,6,33] [] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R Z2887 u104 104) u118 118),(zp false [17,33,51] [] 0 0 (by decide)),(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨Z341,(R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u96 96),Z341,Z341⟩,⟨(R (R Z1253 u84 84) u96 96),(zp false [3,5] [46] 0 1 (by decide)),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1494 93),(zp false [9,24] [40] 1 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3380,(R (zp false [39,57,63] [] 0 0 (by decide)) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 38 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z941,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z941,Z941⟩,⟨Z1862,(zp false [29,30] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R u54 Z2748 54),(zp false [9,51,57] [] 0 0 (by decide)),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1143 u118 118),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2063,(zp false [3,17,30] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2964,(zp false [18,20,63] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1314,(zp false [3,51] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R Z3206 u118 118),(zp false [23,29,54] [] 0 0 (by decide)),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z565,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z565,Z565⟩,⟨(R u93 Z1516 93),(zp false [17,24] [40] 1 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z999,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z999,Z999⟩,⟨bk109.1.1.2.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2815,(zp false [17,20,29] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z268,(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),Z268,Z268⟩,⟨Z1160,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1160,Z1160⟩,⟨Z2177,(zp false [3,18,57] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2990,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1344 92),(zp false [5,30] [40] 1 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk109.1.2.1.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3260,(zp false [24,33,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [17,63] [46] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [6,33,39] [] 0 0 (by decide)) u104 104),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 54 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1095,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1095,Z1095⟩,⟨(R (R Z1992 u104 104) u118 118),(zp false [3,5,17] [] 0 0 (by decide)),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u54 Z2843 54),(zp false [17,24,29] [] 0 0 (by decide)),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z297 u78 78),(zp true [25,37] [32] 0 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1211,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),Z1211,Z1211⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [18,51,63] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z472,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z472,Z472⟩,⟨(R Z1385 u28 28),(zp false [6,29] [46] 0 1 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.2.1.2.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3319,(zp false [29,51,63] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1731,(zp false [18,57] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z904,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z904,Z904⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2681,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z176,(zb 61 2 (by decide)),Z176,Z176⟩,⟨(R u54 Z1115 54),(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z2051,(zp false [3,9,17] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2891 u104 104),(R (zp false [17,39,57] [] 0 0 (by decide)) u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1279 u29 29),(zp false [3,17] [46] 0 1 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3158,(zp false [20,33,51] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z512,(zp true [11,35,55] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u93 Z1498 93),(zp false [9,51] [40] 1 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(zp false [5,30,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z960,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z960,Z960⟩,⟨Z1877,(zp false [29,54] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R u54 Z2756 54),(zp false [17,18,23] [] 0 0 (by decide)),(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1147 u118 118),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2067,(zp false [3,17,54] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2971,(zp false [18,23,51] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z366,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z366,Z366⟩,⟨Z1324,(zp false [3,63] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3210 u118 118),(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1536,(zp false [17,30] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨(R u113 Z2521 113),(zp false [6,17,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1008,(R (zp true [21,22,25] [] 0 0 (by decide)) u87 87),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [39,57] [40] 1 0 (by decide)) u104 104),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2821,(zp false [17,20,51] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z272,(R (R (zp true [19,22] [32] 0 0 (by decide)) u84 84) u87 87),Z272,Z272⟩,⟨Z1164,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1164,Z1164⟩,⟨Z2196,(zp false [3,20,30] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [18,29,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u92 Z1348 92),(zp false [5,51] [40] 1 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2329,(zp false [5,18,30] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3264,(zp false [24,54,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z688,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z688,Z688⟩,⟨Z1591,(zp false [18,23] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u54 Z1099 54),(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z2003,(zp false [3,5,29] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R u54 Z2851 54),(zp false [17,24,63] [] 0 0 (by decide)),(R u54 Z2851 54),(R u54 Z2851 54)⟩⟩,⟨⟨Z303,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),Z303,Z303⟩,⟨Z1220,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u96 96),Z1220,Z1220⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 Z3095 124),(zp false [20,23,24] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z483,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z483,Z483⟩,⟨(R u92 Z1390 92),(zp false [6,51] [46] 0 1 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,23,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3326,(zp false [30,33,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1756,(zp false [20,24] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z2628,(R (zp false [9,18,39] [] 0 0 (by decide)) u104 104),Z2628,Z2628⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z908,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z908,Z908⟩,⟨bk107.1.2.1.1.1,(zp false [24,29] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z185,(zb 62 1 (by decide)),Z185,Z185⟩,⟨Z1126,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),Z1126,Z1126⟩,⟨Z2055,(zp false [3,9,33] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z353,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z353,Z353⟩,⟨(R u93 Z1287 93),(zp false [3,23] [46] 0 1 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u54 Z3176 54),(zp false [20,51,63] [] 0 0 (by decide)),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1504 93),(zp false [9,63] [40] 1 0 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1884 u104 104),(zp false [29,63] [40] 1 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2787,(zp false [17,18,33] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1152,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1152,Z1152⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,18,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z2976 124),(zp false [18,24,29] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1328 u28 28),(zp false [5,17] [46] 0 1 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk109.1.2.2.1.2,(zp false [5,17,24] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3234,(R (zp false [23,39,54] [] 0 0 (by decide)) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1540 u29 29) u32 32),(zp false [17,51] [40] 1 0 (by decide)),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,20,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 51 4 (by decide)),Z87,Z87⟩,⟨(R Z1063 u29 29),(zp true [21,25,61] [] 0 0 (by decide)),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1956,(zp false [51,54] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R Z2835 u87 87),(zp false [17,23,24] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z283,(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),Z283,Z283⟩,⟨Z1168,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1168,Z1168⟩,⟨Z2203,(zp false [3,20,54] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.1.1,(zp false [18,33,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1353,(zp false [5,63] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,18,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3278,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),Z3278,Z3278⟩⟩,⟨⟨Z750,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z750,Z750⟩,⟨(R u93 Z1611 93),(zp false [18,30] [46] 0 1 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 55 4 (by decide)),Z158,Z158⟩,⟨Z1103,(R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1103,Z1103⟩,⟨Z2020,(zp false [3,5,57] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u54 Z2855 54),(zp false [17,29,51] [] 0 0 (by decide)),(R u54 Z2855 54),(R u54 Z2855 54)⟩⟩,⟨⟨Z320,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z320,Z320⟩,⟨(R Z1225 u32 32),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u124 Z3099 124),(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z489,(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z489,Z489⟩,⟨(R u92 Z1395 92),(zp false [6,57] [46] 0 1 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,23,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3353,(zp false [30,57,63] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1771,(zp false [20,33] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨(R Z2650 u60 60),(zp false [9,18,63] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z932 u84 84),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,(zp false [24,57] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,33,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 62 5 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1133,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1133,Z1133⟩,⟨Z2059,(zp false [3,17,20] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2946,(zp false [18,20,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z357,(zp true [7,11,61] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1304,(zp false [3,33] [40] 1 0 (by decide)),Z1304,Z1304⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [5,6,51] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3197,(zp false [23,24,63] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1510 93),(zp false [17,20] [40] 1 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 47 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z992,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z992,Z992⟩,⟨(R Z1888 u104 104),(zp false [30,63] [46] 0 1 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2805,(zp false [17,18,57] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨Z261,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),Z261,Z261⟩,⟨Z1156,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1156,Z1156⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z2985 124),(zp false [18,24,57] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z380,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z380,Z380⟩,⟨(R u92 Z1336 92),(zp false [5,23] [46] 0 1 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk109.2.1.1.1.2,(zp false [5,17,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3239,(zp false [23,57,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1550 93),(zp false [17,57] [40] 1 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u54 bk49.1.2.2.1.2.1 54),(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),(R u54 bk49.1.2.2.1.2.1 54),(R u54 bk49.1.2.2.1.2.1 54)⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 53 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u93 Z1076 93),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(zp false [54,63] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨(R Z2839 u87 87),(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z292,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z292,Z292⟩,⟨Z1202,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1202,Z1202⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (zp false [18,39,57] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z455,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z455,Z455⟩,⟨Z1377,(zp false [6,18] [46] 0 1 (by decide)),Z1377,Z1377⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u124 Z3301 124),(R (zp false [29,39,54] [] 0 0 (by decide)) u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [18,51] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 57 4 (by decide)),Z162,Z162⟩,⟨Z1107,(R (R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u112 112),Z1107,Z1107⟩,⟨Z2038,(zp false [3,6,20] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2871,(zp false [17,30,33] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨Z330,(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),Z330,Z330⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z501,Z501⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [9,18] [40] 1 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u16 Z2455 16),(zp false [5,29,30] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3373,(zp false [33,57,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1778,(zp false [20,57] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨(R u124 Z2659 124),(zp false [9,23,24] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z883,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨Z1784,(zp false [23,33] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u124 Z2668 124),(zp false [9,23,57] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z167,(zb 61 0 (by decide)),Z167,Z167⟩,⟨Z1112,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1112,Z1112⟩,⟨(R Z2047 u104 104),(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2888 u118 118),(zp false [17,33,63] [] 0 0 (by decide)),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z344,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),Z344,Z344⟩,⟨Z1254,(zp false [3,6] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [20,29,63] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z509,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z509,Z509⟩,⟨(R u93 Z1495 93),(zp false [9,29] [40] 1 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3388,(zp false [51,54,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 39 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z957,(R (R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u87 87) u96 96),Z957,Z957⟩,⟨Z1866,(zp false [29,33] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R u54 Z2749 54),(zp false [9,51,63] [] 0 0 (by decide)),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1144 u118 118),(zp true [25,37,41] [] 0 0 (by decide)),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2064,(zp false [3,17,33] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2965,(zp false [18,23,24] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z363,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z363,Z363⟩,⟨Z1315,(zp false [3,54] [40] 1 0 (by decide)),Z1315,Z1315⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3207,(zp false [23,29,57] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1517 93),(zp false [17,24] [46] 0 1 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 10 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1001,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1001,Z1001⟩,⟨bk109.1.1.2.2.1,(zp false [33,63] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2816,(zp false [17,20,30] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z269,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z269,Z269⟩,⟨Z1161,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1161,Z1161⟩,⟨Z2178,(zp false [3,18,63] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2991,(zp false [18,29,51] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u92 Z1345 92),(zp false [5,30] [46] 0 1 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk109.1.2.1.1.2,(zp false [5,18,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3261,(R (zp false [24,39,57] [] 0 0 (by decide)) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1572,(zp false [17,63] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,33,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 54 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1096,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1096,Z1096⟩,⟨(R (R Z1993 u104 104) u118 118),(zp false [3,5,18] [] 0 0 (by decide)),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u54 Z2844 54),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1213,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1213,Z1213⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 Z3092 124),(zp false [18,54,57] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z475,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z475,Z475⟩,⟨(R u92 Z1387 92),(zp false [6,30] [46] 0 1 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.2.1.2.1.2,(zp false [5,20,57] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3321,(zp false [29,54,63] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1742,(zp false [18,63] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,18,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z905,(zp true [14,26,37] [] 0 0 (by decide)),Z905,Z905⟩,⟨bk107.1.1.2.2.1.1,(zp false [23,63] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u54 bk49.2.2.1.1.2.2 54),(zp false [9,24,57] [] 0 0 (by decide)),(R u54 bk49.2.2.1.1.2.2 54),(R u54 bk49.2.2.1.1.2.2 54)⟩⟩,⟨⟨Z178,(zb 61 4 (by decide)),Z178,Z178⟩,⟨Z1122,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1122,Z1122⟩,⟨Z2052,(zp false [3,9,18] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R (R Z2892 u104 104) u118 118),(R (zp false [17,39,63] [] 0 0 (by decide)) u104 104),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1281 93),(zp false [3,18] [40] 1 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk43.2.1.2.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u54 Z3160 54),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),(R u54 Z3160 54),(R u54 Z3160 54)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,37,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1499 93),(zp false [9,54] [40] 1 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z962,(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z962,Z962⟩,⟨Z1878,(zp false [29,54] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨(R u54 Z2757 54),(zp false [17,18,24] [] 0 0 (by decide)),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1149,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1149,Z1149⟩,⟨Z2068,(zp false [3,17,57] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R Z2972 u60 60),(zp false [18,23,54] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1325,(zp false [5,6] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3211,(zp false [23,33,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1537,(zp false [17,30] [46] 0 1 (by decide)),Z1537,Z1537⟩,⟨Z2522,(zp false [6,18,29] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 51 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1010 u28 28),(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1939,(R (zp false [39,63] [40] 1 0 (by decide)) u104 104),Z1939,Z1939⟩,⟨Z2827,(zp false [17,20,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z273,(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),Z273,Z273⟩,⟨Z1165,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96),Z1165,Z1165⟩,⟨Z2199,(zp false [3,20,33] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [18,30,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u92 Z1349 92),(zp false [5,51] [46] 0 1 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3266,(zp false [24,57,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z696,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z696,Z696⟩,⟨Z1592,(zp false [18,24] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 55 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1100,(R (zp true [22,25,61] [] 0 0 (by decide)) u87 87),Z1100,Z1100⟩,⟨Z2006,(zp false [3,5,33] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u54 Z2852 54),(zp false [17,29,30] [] 0 0 (by decide)),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z308,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),Z308,Z308⟩,⟨(R Z1222 u32 32),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [20,23,29] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z484,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z484,Z484⟩,⟨(R u92 Z1391 92),(zp false [6,54] [40] 1 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,23,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3328,(zp false [30,33,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z788 16),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1768,(zp false [20,29] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨Z2635,(zp false [9,18,51] [] 0 0 (by decide)),Z2635,Z2635⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z926,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z926,Z926⟩,⟨Z1833,(zp false [24,33] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 62 2 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1127,Z1127⟩,⟨Z2056,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z2056,Z2056⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z354,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z354,Z354⟩,⟨(R u93 Z1292 93),(zp false [3,24] [40] 1 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3181,(zp false [20,57,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1506 93),(zp false [9,63] [46] 0 1 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u104 104),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z986 u84 84),(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1885 u104 104),(zp false [29,63] [46] 0 1 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2795,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1153,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1153,Z1153⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,18,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2979,(zp false [18,24,33] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1333 u28 28),(zp false [5,18] [40] 1 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk109.2.1.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3235,(R (zp false [23,39,63] [] 0 0 (by decide)) u104 104),Z3235,Z3235⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1541 u29 29) u32 32),(zp false [17,51] [46] 0 1 (by decide)),(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨bk49.1.2.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 51 5 (by decide)),Z88,Z88⟩,⟨(R Z1064 u29 29),(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u54 Z1959 54),(zp false [51,57] [40] 1 0 (by decide)),(R u54 Z1959 54),(R u54 Z1959 54)⟩,⟨(R Z2836 u87 87),(zp false [17,23,29] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z285,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z285,Z285⟩,⟨Z1173,(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1173,Z1173⟩,⟨Z2204,(zp false [3,23,29] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,33,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,35,37] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1358,(zp false [6,9] [40] 1 0 (by decide)),Z1358,Z1358⟩,⟨bk45.2.1.2.2.1,(zp false [5,18,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 Z3291 124),(zp false [29,33,51] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z761,(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),Z761,Z761⟩,⟨(R u93 Z1614 93),(zp false [18,33] [40] 1 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 57 0 (by decide)),Z159,Z159⟩,⟨(R u54 Z1104 54),(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z2021,(zp false [3,5,63] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u54 Z2856 54),(zp false [17,29,54] [] 0 0 (by decide)),(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z321,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),Z321,Z321⟩,⟨(R Z1227 u32 32),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3105,(zp false [20,23,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z495,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z495,Z495⟩,⟨Z1397,(zp false [6,63] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,23,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3357,(R (zp false [33,39,63] [] 0 0 (by decide)) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1772,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1772,Z1772⟩,⟨Z2651,(zp false [9,20,23] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z933 u84 84),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,(zp false [24,57] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R Z2731 u118 118),(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z193 u84 84),(zp true [7,11] [32] 0 1 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1135,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨Z2060,(zp false [3,17,23] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2952,(zp false [18,20,29] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z359,(zp true [7,11,62] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1307,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1307,Z1307⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3200,(zp false [23,29,33] [] 0 0 (by decide)),Z3200,Z3200⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1513 93),(zp false [17,20] [46] 0 1 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk113.1.1.2.1.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z993,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z993,Z993⟩,⟨(R Z1889 u104 104),(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2807,(zp false [17,18,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z262,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1157,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1157,Z1157⟩,⟨Z2155,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),Z2155,Z2155⟩,⟨(R u124 Z2986 124),(zp false [18,24,63] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z382,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z382,Z382⟩,⟨(R u92 Z1337 92),(zp false [5,24] [40] 1 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3246,(zp false [24,29,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1552 93),(zp false [17,57] [46] 0 1 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u93 Z1077 93),(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,(zp false [54,63] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨Z2840,(zp false [17,23,51] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1204,(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1204,Z1204⟩,⟨bk43.2.1.1.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (zp false [18,39,63] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z459,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z459,Z459⟩,⟨(R Z1381 u28 28),(zp false [6,20] [40] 1 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.1.2.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨(R (R Z3314 u96 96) u112 112),(R (zp false [29,39,63] [] 0 0 (by decide)) u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [18,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.1,(zp false [9,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z163,(m.conC 2 (by decide)),Z163,Z163⟩,⟨(R u54 Z1108 54),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z2041,(zp false [3,6,23] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2873,(zp false [17,30,51] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z331,(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96) u112 112),Z331,Z331⟩,⟨(R (R Z1250 u84 84) u87 87),(zp true [41,55,62] [] 0 0 (by decide)),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,29,33] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z505,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z505,Z505⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [9,18] [46] 0 1 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2456,(zp false [5,29,33] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3375,(R (zp false [39,51,54] [] 0 0 (by decide)) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1779,(zp false [20,63] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨Z2660,(zp false [9,23,29] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 30 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
