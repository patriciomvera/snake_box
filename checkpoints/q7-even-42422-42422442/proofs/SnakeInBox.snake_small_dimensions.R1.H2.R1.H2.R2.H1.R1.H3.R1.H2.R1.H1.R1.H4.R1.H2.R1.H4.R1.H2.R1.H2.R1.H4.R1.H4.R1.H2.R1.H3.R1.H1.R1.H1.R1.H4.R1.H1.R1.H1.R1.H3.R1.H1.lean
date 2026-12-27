import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32567 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 102264782405656) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11585104749883086422042) (lf 130851011411976) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1892581)) (node (node (lf 92919001325701) (lf 3195235) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 9297915704756752678942) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 1392682) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235)) (node (node (lf 113810124955783) (lf 1134999476013858856) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449436175) (lf 9371864818334892130348) (lf 7449436175) (lf 7449436175)) (node (lf 1071971074416656582) (lf 6789203556619568693296) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16846332147)) (node (node (lf 117110136316053) (lf 810727101253779472) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 113263120072776) (lf 134702322573477) (lf 134702322573477)) (lf 1777815) (lf 139105067245805))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 17114259615) (lf 7674638245168773726220) (lf 17114259615) (lf 17114259615)) (lf 7852597349)) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 105563719991326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 1949806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980484331)) (node (node (lf 44533509398541) (lf 1144013272338382900) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 9371846808334429126708) (lf 97318390276241) (lf 97318390276241)) (node (lf 12396576851988690042896) (lf 129754720993336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 139104664576181)) (node (node (lf 10268893331) (lf 98965710602256) (lf 10268893331) (lf 10268893331)) (node (lf 11437512781245968695318) (lf 139651802185806) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 15101272217) (lf 17114603713))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 1008900880973791260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 91268994875406) (lf 614467) (lf 614467)) (lf 15369543845)) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 7822230227550390878248) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 7674638258362913259556) (lf 44535388872717) (lf 44535388872717)) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 918844288233209928) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92487031301390908245950482) (lf 7822347328837284118582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15101206733) (lf 17114783987)) (node (node (lf 10330573028832560971784) (lf 116557896908816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 6124958618387998687240) (lf 31339772813353) (lf 31339772813353)) (lf 137453719077018) (lf 3293449))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 40133852209159) (lf 40133852209159)) (node (lf 22542605918217) (lf 13422362652) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 93469494558756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621353597059760168)) (node (node (lf 1171471) (lf 116559171977244) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 9371954888128416448552) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 96768163708966) (lf 130305886822541) (lf 130305886822541)) (lf 16040960177)) (node (node (lf 29138736029715) (lf 15033720928) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 9298113878533520130106) (lf 1482805) (lf 1482805)) (lf 134704738771093) (lf 16980599019)) (node (node (lf 3959660571) (lf 92369177608216) (lf 3959660571) (lf 3959660571)) (node (lf 101717107875993) (lf 6272640657369000624136) (lf 101717107875993) (lf 101717107875993)) (lf 16980353237) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 1335429) (lf 1335429)) (node (lf 157232243359758) (lf 9371810764144247308312) (lf 157232243359758) (lf 157232243359758)) (node (lf 12550758555) (lf 78074720927756) (lf 12550758555) (lf 12550758555)) (lf 1876131)) (node (node (lf 110512261177481) (lf 3178857) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 7084360459103108497438) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 1441840) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987)) (node (node (lf 927828394321764490) (lf 954857689941966892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 8560118009296671146032) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846315699)) (node (node (lf 954862087250813074) (lf 9663905808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702591025301) (lf 123158724870216) (lf 134702591025301) (lf 134702591025301)) (lf 135254427353238) (lf 210015244730486))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 810740295393411100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650863120542) (lf 114358605185036) (lf 139650863120542) (lf 139650863120542)) (lf 7315693605)) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 9298077834343338311710) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 129756331606096) (lf 5302231115) (lf 5302231115)) (lf 139104127639725)) (node (node (lf 10035389090457605750796) (lf 12215148598) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 9371873829932193398836) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 127556503011396) (lf 123709085573325) (lf 123709085573325)) (lf 139104664330421)) (node (node (lf 10671546515) (lf 9297978747454954586128) (lf 10671546515) (lf 10671546515)) (node (lf 12416639155) (lf 9372081013107238862932) (lf 12416639155) (lf 12416639155)) (lf 1007709) (lf 1843393))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 1008905279020367900) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 114358739402766) (lf 1613893) (lf 1613893)) (lf 6912794663)) (node (node (lf 112709673787531) (lf 13087408144) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964965) (lf 100066832859176) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 101166076067876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735143)) (node (node (lf 936845489248256136) (lf 927853686511222860) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133602945179827) (lf 9371900852629469298742) (lf 133602945179827) (lf 133602945179827)) (lf 123709085524113) (lf 16577781943)) (node (node (lf 119307280490633) (lf 9372080975723843518480) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 90169080578056) (lf 31339772715033) (lf 31339772715033)) (lf 8389402717) (lf 3375377))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 14227767324) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 114360215797796) (lf 5302198343) (lf 5302198343)) (lf 1621353596925313064)) (node (node (lf 43432789811215) (lf 1335324) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 101166210285606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941737)) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (lf 1098999269854716052) (lf 17114816699)) (node (node (lf 10671579283) (lf 7379508360984463310872) (lf 10671579283) (lf 10671579283)) (node (lf 106115288604825) (lf 8560036922513145774088) (lf 106115288604825) (lf 106115288604825)) (lf 1585320401323098192) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 87421510402190) (lf 112160387203096) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953542815) (lf 1146892) (lf 12953542815) (lf 12953542815)) (lf 1892515)) (node (node (lf 7379454313395251101828) (lf 3195245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 7822239229252087496734) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 130853695766576) (lf 128106595147973) (lf 128106595147973)) (lf 15772246187)) (node (node (lf 9346855575561) (lf 13087637548) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 139649520484396) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 129754184122416) (lf 44535523155985) (lf 44535523155985)) (lf 68727329415221)) (node (node (lf 1237015) (lf 7084306408210998558736) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 116561923440716) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 5973385241) (lf 2089211))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 954855485616750620) (lf 99517145063557) (lf 99517145063557)) (node (lf 21475369016) (lf 96766553096206) (lf 21475369016) (lf 21475369016)) (lf 16443580645)) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 102815948431499) (lf 9371900839435329765406) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 91270471270436) (lf 13758980235) (lf 13758980235)) (lf 15906676909)) (node (node (lf 97316511015053) (lf 12483584058) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 138550545711156) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 130855843250256) (lf 14027448521) (lf 14027448521)) (lf 1135041812513849524)) (node (node (lf 12282159239) (lf 7527136352371890192400) (lf 12282159239) (lf 12282159239)) (node (lf 12282388647) (lf 139654889193596) (lf 12282388647) (lf 12282388647)) (lf 1007643) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 819747502366670982) (lf 1008906378532012060) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 114359142055956) (lf 117111747322053) (lf 117111747322053)) (lf 16577847527)) (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 105564391079976) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 127554355527716) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823)) (node (node (lf 3422773267) (lf 13826023502) (lf 3422773267) (lf 3422773267)) (node (lf 102816619585683) (lf 9372080996614564446262) (lf 102816619585683) (lf 102816619585683)) (lf 1744981) (lf 8389615723)) (node (node (lf 972878684850667668) (lf 900803493189877784) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 114358336749576) (lf 35737953443865) (lf 35737953443865)) (lf 6241820701) (lf 3293461))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 1144037459110920220) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 101166210285606) (lf 15503794375) (lf 15503794375)) (lf 15638241449)) (node (node (lf 5301723143) (lf 10940039198) (lf 5301723143) (lf 5301723143)) (node (lf 3288686631) (lf 105564659515436) (lf 3288686631) (lf 3288686631)) (node (lf 1695823) (lf 8560226090190170095654) (lf 1695823) (lf 1695823)) (lf 15906513073)) (node (node (lf 46731190509573) (lf 17046986878) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (lf 974937) (lf 2072701)) (node (node (lf 12550627467) (lf 7600878297068635340824) (lf 12550627467) (lf 12550627467)) (node (lf 864792845495894168) (lf 96766150443016) (lf 864792845495894168) (lf 864792845495894168)) (lf 123709823844560) (lf 3490079)))) (node (node (node (node (lf 1597579) (lf 3211577) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 123155503644696) (lf 417827) (lf 417827)) (node (lf 17114341535) (lf 6494001588452941152268) (lf 17114341535) (lf 17114341535)) (lf 1990851)) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 7822257243650597011486) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1605700) (lf 128106595131529) (lf 128106595131529)) (lf 68726792478765)) (node (node (lf 44531361898505) (lf 12080930868) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 9297996781644673400884) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 134152364916786) (lf 53331750395977) (lf 53331750395977)) (lf 13724936101522781798452)) (node (node (lf 3691175955) (lf 94567664025616) (lf 3691175955) (lf 3691175955)) (node (lf 1499191) (lf 116562057658446) (lf 1499191) (lf 1499191)) (lf 15101272277) (lf 17114833121))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 1144006672784883740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581241) (lf 129751902421006) (lf 1581241) (lf 1581241)) (lf 15906676933)) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 139648580960286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 6494019616045590200356) (lf 1679437) (lf 1679437)) (lf 139104127590605)) (node (node (lf 97316510998665) (lf 12885426211) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284424723) (lf 105565330604086) (lf 32439284424723) (lf 32439284424723)) (lf 14027448465) (lf 8523800691)) (node (node (lf 10330428896601853558792) (lf 9371810759746200797200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16577388711) (lf 6493884492663606050824) (lf 16577388711) (lf 16577388711)) (lf 1810587) (lf 3318163))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 900825483422728220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 101165002326036) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959)) (node (node (lf 7527046280383705464964) (lf 92369915805724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 113260972589096) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 8781695104366632828964) (lf 121510062301325) (lf 121510062301325)) (lf 140203773452495)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273753084066) (lf 112162668904506) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 12544308438262711230484) (lf 8523833403)) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 6789140484234552836104) (lf 101717107974313) (lf 101717107974313)) (lf 15101305045) (lf 3424537))) (node (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 6715371534432717832222) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 127554489745446) (lf 15503777927) (lf 15503777927)) (lf 7315742795)) (node (node (lf 87420906365063) (lf 810740302842593320) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485351) (lf 109962706092076) (lf 7449485351) (lf 7449485351)) (node (lf 12322920481182758551566) (lf 114360618450986) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1071986469257216176)) (node (node (lf 117108257235091) (lf 684626310076760080) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (lf 974871) (lf 1711436586065756252)) (node (node (lf 10478164980977407000588) (lf 9297978751853001097240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1414197357163462698) (lf 9002839845076273135624) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 876647) (lf 3162407))))) (node (node (node (node (node (lf 1106053) (lf 3162419) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 7379562404179991855128) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 8560226073697495678984) (lf 12550824107) (lf 12550824107)) (lf 1925349)) (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 9371702681051725103134) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 114360618450986) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603)) (node (node (lf 711647915559436422) (lf 1135014319756378152) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449403407) (lf 7822347323339725979692) (lf 7449403407) (lf 7449403407)) (node (lf 936862535504150670) (lf 7674647272159237783600) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443662515)) (node (node (lf 117110136283269) (lf 864770297587531792) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573461) (lf 116561655005256) (lf 134702322573461) (lf 134702322573461)) (lf 2023623) (lf 16980549869))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 810734797835190300) (lf 1351717) (lf 1351717)) (node (lf 105565600006302) (lf 8560081960708442816524) (lf 105565600006302) (lf 105565600006302)) (lf 7047258181)) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123400) (lf 7822320294045380313118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 1998964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726093)) (node (node (lf 44533509398537) (lf 954863187500105782) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686313) (lf 112162266251316) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292496) (lf 134152767569976) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 134706483601589)) (node (node (lf 10671562903) (lf 9297969740255699828752) (lf 10671562903) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 123159530176596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14564270233) (lf 2072801))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 11543085084) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 93468018163726) (lf 1614019) (lf 1614019)) (lf 9003074085041038983332)) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8264952085320225423400) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 8560081973902582349860) (lf 59928820162573) (lf 59928820162573)) (lf 1957999)) (node (node (lf 936828446616682632) (lf 927851487487967304) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319405306755432466) (lf 113261912113206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 123709085556881) (lf 16577880247)) (node (node (lf 84122774184073) (lf 123154966773776) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 6493893499862860808200) (lf 31339772813337) (lf 31339772813337)) (lf 1810525) (lf 3391755))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241189) (lf 954875276826345500) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 96768029491236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282128667113555558440)) (node (node (lf 1140973579) (lf 116561319460892) (lf 1140973579) (lf 1140973579)) (node (lf 130303739076749) (lf 138549740404776) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 7674638259462424887334) (lf 130306960629901) (lf 130306960629901)) (lf 1958121)) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 9371900854828492554298) (lf 31339638579237) (lf 31339638579237)) (lf 134704470204565) (lf 16980598971)) (node (node (lf 2080595987) (lf 9297915701458217795608) (lf 2080595987) (lf 2080595987)) (node (lf 106115288703145) (lf 6494001586253917896712) (lf 106115288703145) (lf 106115288703145)) (lf 16980353229) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 157232243326990) (lf 8265042148516679974936) (lf 157232243326990) (lf 157232243326990)) (node (lf 16845856939) (lf 7674485122781442850828) (lf 16845856939) (lf 16845856939)) (lf 1925351)) (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 7822230222052832739358) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 114361021104176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819)) (node (node (lf 927828394321764486) (lf 954870334929666092) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288703017) (lf 9371900847131911159852) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 107763951239216) (lf 1712209) (lf 1712209)) (lf 1126035163149394098)) (node (node (lf 7822230218758660702340) (lf 6641539514444890226704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 138551887888456) (lf 134702322458773) (lf 134702322458773)) (lf 1777753) (lf 210015244730478))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 819747494782369820) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650460467358) (lf 129751768203276) (lf 139650460467358) (lf 139650460467358)) (lf 7852564549)) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 3959775243) (lf 113260301500446) (lf 3959775243) (lf 3959775243)) (node (lf 99740291179273090748661770) (lf 130855843250256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130307900154029)) (node (node (lf 10035389090457605750792) (lf 12214362166) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751733905) (lf 116560312827956) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027448525) (lf 129755526299716) (lf 14027448525) (lf 14027448525)) (lf 134705544077493)) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 12416639143) (lf 138553498501216) (lf 12416639143) (lf 12416639143)) (lf 761883) (lf 139654889996480))) (node (node (node (lf 13355786375) (lf 3408207) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 12080021532) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 91269397528596) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375)) (node (node (lf 112711552835723) (lf 774708756306296856) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964941) (lf 8264979106917989695528) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 7674674287159932289060) (lf 114912724082885) (lf 114912724082885)) (lf 7449927759)) (node (node (lf 936845489248239752) (lf 13691543628) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102816485367955) (lf 123157516910646) (lf 102816485367955) (lf 102816485367955)) (lf 14027399313) (lf 1144050111280365750)) (node (node (lf 119309428007049) (lf 756688302966538264) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542185) (lf 96766150443016) (lf 35737953542185) (lf 35737953542185)) (lf 6510321693) (lf 3408145))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 1135023662652096540) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302181895) (lf 127554355527716) (lf 5302181895) (lf 5302181895)) (lf 15638257865)) (node (node (lf 5301739535) (lf 548892) (lf 5301739535) (lf 5301739535)) (node (lf 1062946280693907596) (lf 7822239236948668891180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 7674674288259443916838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906709681)) (node (node (lf 29138736029701) (lf 16912449603) (lf 29138736029701) (lf 29138736029701)) (node (lf 64324987412517) (lf 139650460008506) (lf 64324987412517) (lf 64324987412517)) (lf 1098997070629994644) (lf 16846315707)) (node (node (lf 10671579275) (lf 98966247473176) (lf 10671579275) (lf 10671579275)) (node (lf 864792845495992488) (lf 8781397851398063046664) (lf 864792845495992488) (lf 864792845495992488)) (lf 193520556802136) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 17114341563) (lf 114358605185036) (lf 17114341563) (lf 17114341563)) (lf 1990891)) (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 8264961087021922041886) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 1458226) (lf 110514274869385) (lf 110514274869385)) (lf 9224444023324234301610)) (node (node (lf 26939175854093) (lf 819754099167117364) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 7822239241346715402292) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 130853695766576) (lf 53331750412361) (lf 53331750412361)) (lf 68727329300565)) (node (node (lf 2080579607) (lf 7379454313390888255504) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510288969) (lf 2089207))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 1008898681950502940) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369008) (lf 1163278) (lf 21475369008) (lf 21475369008)) (lf 15638241477)) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 123155906297886) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 7674593222366639472676) (lf 15772278987) (lf 15772278987)) (lf 16980484301)) (node (node (lf 114908697059469) (lf 12482797626) (lf 114908697059469) (lf 114908697059469)) (node (lf 864788446778294416) (lf 139650057355316) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858284177) (lf 134154378182736) (lf 114912858284177) (lf 114912858284177)) (lf 1103514964915290292)) (node (node (lf 6715326495144419672198) (lf 7600923328666862616592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388631) (lf 5239505895649074839560) (lf 12282388631) (lf 12282388631)) (lf 1558312547454107674) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3293521) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999074) (lf 12214255644) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 90169885884436) (lf 125907840344261) (lf 125907840344261)) (lf 16040911047)) (node (node (lf 112711552835717) (lf 1143997876691820568) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 109962437656616) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 129753378816036) (lf 130305886871693) (lf 130305886871693)) (lf 17114718439)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 7822284280641524072506) (lf 133603213631667) (lf 133603213631667)) (lf 64327135043605) (lf 8389615675)) (node (node (lf 7969822186296669536392) (lf 1008889885857382424) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511056563710617616408) (lf 127552476479496) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 8389369933) (lf 3326229))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 16912449564) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 1359910) (lf 13490512007) (lf 13490512007)) (lf 15638012073)) (node (node (lf 5301854223) (lf 10603749406) (lf 5301854223) (lf 5301854223)) (node (lf 3288686607) (lf 7527172396562072010796) (lf 3288686607) (lf 3288686607)) (node (lf 61028331806735) (lf 8781695105466144456742) (lf 61028331806735) (lf 61028331806735)) (lf 1908945)) (node (node (lf 46732801187861) (lf 17046683715) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (lf 729111) (lf 68727732084845)) (node (node (lf 837756402512576650) (lf 7822239225953552613400) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864792845361676440) (lf 8560081958509419560968) (lf 864792845361676440) (lf 864792845361676440)) (lf 843877) (lf 3522847)))) (node (node (node (node (lf 1335443) (lf 3326265) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 9371954879332323426328) (lf 1351843) (lf 1351843)) (node (lf 12550856863) (lf 8560036924712169029644) (lf 12550856863) (lf 12550856863)) (lf 1990819)) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 102265185058846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 1704016) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792429645)) (node (node (lf 44533509398543) (lf 12080144436) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 9371783757939645825076) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 107764488110136) (lf 44535388905489) (lf 44535388905489)) (lf 13724936101522781667380)) (node (node (lf 2080563207) (lf 6862999522521609830416) (lf 2080563207) (lf 2080563207)) (node (lf 31339772796967) (lf 9298113889528636407886) (lf 31339772796967) (lf 31339772796967)) (lf 14564368585) (lf 17114833089))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 900814488306286620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581233) (lf 130851414065166) (lf 1581233) (lf 1581233)) (lf 15906676901)) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 9372080983420424912926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 93469494558756) (lf 44535388921869) (lf 44535388921869)) (lf 139104127590573)) (node (node (lf 114908697043081) (lf 12886237248) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225878470707) (lf 7822320307239519846454) (lf 63225878470707) (lf 63225878470707)) (lf 123709085556937) (lf 8523800679)) (node (node (lf 10330573011789929414664) (lf 109960827043856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 8559919828922833928200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056395) (lf 3326211))) (node (node (node (lf 13745036271623) (lf 3490133) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 918839882200645660) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 9002839851673342902292) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266164902)) (node (node (lf 918828891648401546) (lf 94568939094044) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 116559507521576) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 93469628776486) (lf 130306155323533) (lf 130306155323533)) (lf 1144045712696983758)) (node (node (lf 801725406134829203) (lf 1135023665269669972) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8929043885775664726162) (lf 113262180548666) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 12544308438262509764628) (lf 8255332411)) (node (node (lf 2080612379) (lf 9297870665461944008728) (lf 2080612379) (lf 2080612379)) (node (lf 101717107974297) (lf 90169080578056) (lf 101717107974297) (lf 101717107974297)) (lf 15101305037) (lf 3522841))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 7822176178857304195102) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 129753513033766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742763)) (node (node (lf 113809185431687) (lf 864783498371137576) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485327) (lf 7600977387255553949740) (lf 7449485327) (lf 7449485327)) (node (lf 12322920481182758518798) (lf 127554758180906) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8255348851)) (node (node (lf 117110136283283) (lf 7084234350616960499728) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 138551351017536) (lf 101716973740181) (lf 101716973740181)) (lf 1540295949652901910) (lf 1711436586065690716)) (node (node (lf 1279072873654468628) (lf 7084387477402337886232) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1414197357163462682) (lf 107761266884616) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 942183) (lf 3424553))))) (node (node (node (node (node (lf 1138821) (lf 3227955) (lf 1138821) (lf 1138821)) (node (lf 1288046537603203086) (lf 7822284261949826400280) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12550824091) (lf 8781695088973470040072) (lf 12550824091) (lf 12550824091)) (lf 1990885)) (node (node (lf 92919001391241) (lf 3309923) (lf 92919001391241) (lf 92919001391241)) (node (lf 89462576903014139050622984) (lf 94568603549726) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259970569) (lf 129753781469226) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091)) (node (node (lf 7600770206283894702214) (lf 810742501865848876) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1360113478563840014) (lf 8265069181109560524844) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 1071971074416656526) (lf 101166881374256) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16846348531)) (node (node (lf 810731505810817156) (lf 900799095143366672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 9298113886230101524552) (lf 101716973625493) (lf 101716973625493)) (lf 1630359) (lf 1139548161054703836))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 927828389891653660) (lf 29140078370853) (lf 29140078370853)) (node (lf 139650863153334) (lf 97865930522636) (lf 139650863153334) (lf 139650863153334)) (lf 7852630117)) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034107016) (lf 109961766567966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 114362363281476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726061)) (node (node (lf 10035244958226898321416) (lf 954870335600754742) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751766673) (lf 9371864822732938641460) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632368042000) (lf 7674728341350577111096) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 139104664461525)) (node (node (lf 10268893319) (lf 9371756716550672252944) (lf 10268893319) (lf 10268893319)) (node (lf 11437512781245968597014) (lf 138552693194836) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1008925627771322520) (lf 2072769))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 3691323431) (lf 819754091852234780) (lf 3691323431) (lf 3691323431)) (node (lf 1630403) (lf 96766553096206) (lf 1630403) (lf 1630403)) (lf 7449944167)) (node (node (lf 81000834017453136196747268) (lf 810727102260609040) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416811) (lf 98967321215016) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 8781442902787499622436) (lf 59928551661581) (lf 59928551661581)) (lf 8523735147)) (node (node (lf 7674638247921714299016) (lf 13423108168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619602099) (lf 116560447045686) (lf 102816619602099) (lf 102816619602099)) (lf 14027432081) (lf 17114783975)) (node (node (lf 101715094462601) (lf 138548129792016) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558569) (lf 78074452492296) (lf 35737953558569) (lf 35737953558569)) (lf 6510321749) (lf 3195149))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 22541666164741) (lf 22541666164741)) (node (lf 31339370061863) (lf 13690830876) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 101166076067876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282128667113555558440)) (node (node (lf 43431850270727) (lf 123156241842204) (lf 43431850270727) (lf 43431850270727)) (node (lf 792728653582860428) (lf 139649252048936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 8560081975002093977638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958097)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638579221) (lf 123157785346106) (lf 31339638579221) (lf 31339638579221)) (lf 1098999269854716100) (lf 17114816755)) (node (node (lf 2080595979) (lf 94568200896536) (lf 2080595979) (lf 2080595979)) (node (lf 106115288703129) (lf 6789149491433807593480) (lf 106115288703129) (lf 106115288703129)) (lf 1135030266232471756) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 10671579279) (lf 109961363914776) (lf 10671579279) (lf 10671579279)) (node (lf 1126002723126591642) (lf 93467883945996) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1990887)) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 98966650126366) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 127555160834096) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040943787)) (node (node (lf 927828394254614662) (lf 1008900885470511148) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 123156845821996) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 114361021104176) (lf 44535523156041) (lf 44535523156041)) (lf 2007157)) (node (node (lf 954862087049461892) (lf 7084261372214724771856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828761849185206420) (lf 139651399532616) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510288981) (lf 210015244697710))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 864783491727163420) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 90169483231246) (lf 1581121) (lf 1581121)) (lf 6778560549)) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 7181131819) (lf 9298086841542593069086) (lf 7181131819) (lf 7181131819)) (node (lf 13893214411) (lf 6494001601647080685604) (lf 13893214411) (lf 13893214411)) (lf 16980484325)) (node (node (lf 10035389090457605734408) (lf 13087719478) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460905) (lf 9298113875234985246772) (lf 12953460905) (lf 12953460905)) (node (lf 114912858316945) (lf 127557308317776) (lf 114912858316945) (lf 114912858316945)) (lf 1135041812513980628)) (node (node (lf 10671546503) (lf 9371783738148436525072) (lf 10671546503) (lf 10671546503)) (node (lf 12416639127) (lf 139653010145376) (lf 12416639127) (lf 12416639127)) (lf 1007691) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 127004935774343) (lf 1144013269854748700) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681079912863791333380) (lf 101165002326036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863)) (node (node (lf 95117487743109) (lf 10200834072) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 102265856147496) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8560118002699601379364) (lf 114912724082829) (lf 114912724082829)) (lf 8523735119)) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 133603213615283) (lf 138550679928886) (lf 133603213615283) (lf 133603213615283)) (lf 15101206673) (lf 2056315)) (node (node (lf 828746454143238280) (lf 810731499300290584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 101164197019656) (lf 35737953542169) (lf 35737953542169)) (lf 6241820749) (lf 3457297))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 15033171996) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912794631) (lf 129753378816036) (lf 6912794631) (lf 6912794631)) (lf 15638257833)) (node (node (lf 2080497675) (lf 1597468) (lf 2080497675) (lf 2080497675)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 8560118003799113007142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941713)) (node (node (lf 46730922074117) (lf 16913031292) (lf 46730922074117) (lf 46730922074117)) (node (lf 64324987412501) (lf 7527172407557188288576) (lf 64324987412501) (lf 64324987412501)) (lf 1098999269653250196) (lf 16846250171)) (node (node (lf 12550660251) (lf 7379517368183718068248) (lf 12550660251) (lf 12550660251)) (node (lf 864792845495992472) (lf 8560054936911655288840) (lf 864792845495992472) (lf 864792845495992472)) (lf 193520556802128) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 116558433779736) (lf 319523) (lf 319523)) (node (lf 12953510047) (lf 129751768203276) (lf 12953510047) (lf 12953510047)) (lf 1925315)) (node (node (lf 7379454317793767399558) (lf 3309933) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 100066161770526) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1507384) (lf 128107668906181) (lf 128107668906181)) (lf 1941613)) (node (node (lf 44531361898509) (lf 1008905283517022260) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 100067638165556) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 134152230699056) (lf 44535523123217) (lf 44535523123217)) (lf 68727329300533)) (node (node (lf 3691192343) (lf 7600815242275805528080) (lf 3691192343) (lf 3691192343)) (node (lf 1098977826827436180) (lf 138552156323916) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510288921) (lf 2089199))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 11274616860) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222979120) (lf 107761669537806) (lf 175926222979120) (lf 175926222979120)) (lf 15638241445)) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 9371954882630858309662) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 8560036937906308562980) (lf 13893197963) (lf 13893197963)) (lf 16980484269)) (node (node (lf 97316511015049) (lf 13087752250) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (lf 15101206735) (lf 1135041811574325428)) (node (node (lf 1253401) (lf 105562780467216) (lf 1253401) (lf 1253401)) (node (lf 16577388723) (lf 76974940848136) (lf 16577388723) (lf 16577388723)) (lf 1810635) (lf 3285391))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 1035920284480454790) (lf 12482723868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377215173) (lf 96766955749396) (lf 125908377215173) (lf 125908377215173)) (lf 16040911015)) (node (node (lf 774698310208405636) (lf 1143997876692082712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 112161460944936) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 134151425392676) (lf 114912724033677) (lf 114912724033677)) (lf 16040911055)) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 105565599039546) (lf 133603213598867) (lf 133603213598867)) (lf 12544308438262711230532) (lf 8523833459)) (node (node (lf 972878684850667656) (lf 10200776728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11511025036863824265240) (lf 6125057697579801018376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 6241755165) (lf 3375385))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 17046683676) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 107763280150566) (lf 15503843527) (lf 15503843527)) (lf 1049465172316979368)) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449485355) (lf 7600959372857044434988) (lf 7449485355) (lf 7449485355)) (node (lf 12322920481182758551622) (lf 96768432144426) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1908913)) (node (node (lf 83418980840614172431630340) (lf 17047249022) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 113262583201856) (lf 64324987297813) (lf 64324987297813)) (lf 974919) (lf 14020088513050675347548)) (node (node (lf 15944730714125) (lf 8264961083723387158552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 101164197019656) (lf 1531963) (lf 1531963)) (lf 876645) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 138548666662936) (lf 1368227) (lf 1368227)) (node (lf 17114292407) (lf 93467883945996) (lf 17114292407) (lf 17114292407)) (lf 8929278100447367282850)) (node (node (lf 5033517067) (lf 3178869) (lf 5033517067) (lf 5033517067)) (node (lf 8560118009301034123428) (lf 9297996769550045495326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 1900648) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68726792233005)) (node (node (lf 26939175837705) (lf 13087703092) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 105565196386356) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 114361557975096) (lf 53331750395921) (lf 53331750395921)) (lf 13724904574675183108148)) (node (node (lf 3691241495) (lf 7084360451406527102992) (lf 3691241495) (lf 3691241495)) (node (lf 11437233557518980268054) (lf 123159127523406) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14564368537) (lf 2089185))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 918828887084204060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 134149948997646) (lf 12953526449) (lf 12953526449)) (lf 16443547845)) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 94569274638376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 6789194542823244169252) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845)) (node (node (lf 114910844559501) (lf 12885450816) (lf 114910844559501) (lf 114910844559501)) (node (lf 92484965266054652776169490) (lf 109963377180726) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432137) (lf 8523800631)) (node (node (lf 10330573028832560988180) (lf 112159850332176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 78074452492296) (lf 1515577) (lf 1515577)) (lf 1663131) (lf 3350935))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 22541129293831) (lf 22541129293831)) (node (lf 26940786663461) (lf 954868679756480540) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 134150351650836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1908841)) (node (node (lf 918828891447050372) (lf 107213926793244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125925) (lf 123156577386536) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 8560054953404329705510) (lf 130306960629957) (lf 130306960629957)) (lf 16040960233)) (node (node (lf 1220629) (lf 1135023667417153620) (lf 1220629) (lf 1220629)) (node (lf 8929061900174174208146) (lf 8265096210403906191418) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 134704738771141) (lf 8255266875)) (node (node (lf 1946378259) (lf 6641584554839210524696) (lf 1946378259) (lf 1946378259)) (node (lf 106115288719529) (lf 8560027915313891016712) (lf 106115288719529) (lf 106115288719529)) (lf 16980386013) (lf 3375389))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061833) (lf 8264898036627138740254) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 130853024677926) (lf 1646665) (lf 1646665)) (lf 7449960523)) (node (node (lf 113810124972175) (lf 11275624488) (lf 113810124972175) (lf 113810124972175)) (node (lf 2886000655) (lf 8265060173910305767468) (lf 2886000655) (lf 2886000655)) (node (lf 12322920480632667160590) (lf 129753781469226) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7852679219)) (node (node (lf 99516071190661) (lf 83572547584016) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 139650862661696) (lf 134702591025331) (lf 134702591025331)) (lf 1777863) (lf 1711436585663037532)) (node (node (lf 1279072873654468620) (lf 7379535382582227583000) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1414197357163397146) (lf 114358336749576) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 942187) (lf 3244331))))) (node (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (node (lf 157232243359766) (lf 105563317338136) (lf 157232243359766) (lf 157232243359766)) (node (lf 16845856947) (lf 6493893502061884063756) (lf 16845856947) (lf 16845856947)) (lf 1876163)) (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 6862999530218191224862) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 130853293113386) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 927820697673220230) (lf 837764099630121004) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1360147563826954254) (lf 113261241024556) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 1071971074416623758) (lf 7674674293757002055728) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577880243)) (node (node (lf 954846693886673028) (lf 927820693310242832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025317) (lf 9371900862525073948744) (lf 134702591025317) (lf 134702591025317)) (lf 2023575) (lf 2089087))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 24741763391493) (lf 10603446300) (lf 24741763391493) (lf 24741763391493)) (node (lf 139650863153310) (lf 101164465455116) (lf 139650863153310) (lf 139650863153310)) (lf 7315693637)) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 112160789856286) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 127557308317776) (lf 1663051) (lf 1663051)) (lf 139104127639757)) (node (node (lf 10035389073414974177288) (lf 12214255651) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953460909) (lf 113261777895476) (lf 12953460909) (lf 12953460909)) (node (lf 114912858317001) (lf 114362363281476) (lf 114912858317001) (lf 114912858317001)) (lf 139104664461493)) (node (node (lf 12282175639) (lf 100065222246416) (lf 12282175639) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 139652204838996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 761931) (lf 16980385985))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 864790088797028380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 7674638246268285353998) (lf 1663171) (lf 1663171)) (lf 7047274535)) (node (node (lf 95117487743115) (lf 10939924496) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 8264961092519480180776) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 97867541135396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449960527)) (node (node (lf 936845489248256140) (lf 13423370312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 100617462112403) (lf 9298113876334496874550) (lf 100617462112403) (lf 100617462112403)) (lf 15101206729) (lf 17114783927)) (node (node (lf 101715094446217) (lf 139647641436176) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 8559928836122088685576) (lf 35737953558553) (lf 35737953558553)) (lf 6510321741) (lf 3293453))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663433) (lf 13825064988) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1343524) (lf 1630279) (lf 1630279)) (lf 1621353597059530792)) (node (node (lf 2080514063) (lf 286748) (lf 2080514063) (lf 2080514063)) (node (lf 1062946280693907620) (lf 98967589650476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 7674647266661679644710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958065)) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 9371954898024021098554) (lf 64325255864371) (lf 64325255864371)) (lf 990910679573102740) (lf 17114816747)) (node (node (lf 3959676955) (lf 7084360455804573614104) (lf 3959676955) (lf 3959676955)) (node (lf 101716973658265) (lf 7674593206973476683784) (lf 101716973658265) (lf 101716973658265)) (lf 1843297) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 10671546511) (lf 9371846792941266337816) (lf 10671546511) (lf 10671546511)) (node (lf 12953542839) (lf 96766418878476) (lf 12953542839) (lf 12953542839)) (lf 1892547)) (node (node (lf 7379382255801213173892) (lf 3178861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 9297969747952281223198) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877768) (lf 129754184122416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250155)) (node (node (lf 1187857) (lf 11544059948) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 138550008840236) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412365) (lf 127555160834096) (lf 53331750412365) (lf 53331750412365)) (lf 68727329415253)) (node (node (lf 954862087250813060) (lf 86871082516496) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296319140) (lf 113263388508236) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 5973385289) (lf 1720444884832141422))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 900812289282998300) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926222979120) (lf 91268994875406) (lf 175926222979120) (lf 175926222979120)) (lf 15906709733)) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 116558836432926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 6789149506826970382372) (lf 15772262603) (lf 15772262603)) (lf 15906676941)) (node (node (lf 79724190736521) (lf 12482723875) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879653521) (lf 123157382692916) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573321) (lf 129756331606096) (lf 123709085573321) (lf 123709085573321)) (lf 1135041812513980596)) (node (node (lf 12282224791) (lf 7379562399781945344016) (lf 12282224791) (lf 12282224791)) (node (lf 16577405111) (lf 9372081019704308629600) (lf 16577405111) (lf 16577405111)) (lf 614427) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 918834384642424860) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 1212436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831)) (node (node (lf 112709673787525) (lf 10201096216) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416805) (lf 7379562412976084877352) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 114360215797796) (lf 130305886871749) (lf 130305886871749)) (lf 17114718443)) (node (node (lf 3422740499) (lf 13825761358) (lf 3422740499) (lf 3422740499)) (node (lf 133602810945683) (lf 139650191573046) (lf 133602810945683) (lf 133602810945683)) (lf 8265082710607389065360) (lf 8523849851)) (node (node (lf 972861642219094152) (lf 864774695634042904) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 1114120) (lf 31339638497305) (lf 31339638497305)) (lf 8389369941) (lf 3522833))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 1135030259721961500) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 96768163708966) (lf 13893181639) (lf 13893181639)) (lf 15638241481)) (node (node (lf 2080497671) (lf 10603487262) (lf 2080497671) (lf 2080497671)) (node (lf 1062946280693858444) (lf 102266124582956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 114360350015526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941681)) (node (node (lf 46732801155093) (lf 17046683683) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 7822320312737077985344) (lf 31339638464533) (lf 31339638464533)) (lf 729159) (lf 9372081034555501134010)) (node (node (lf 12550627475) (lf 7527091320773662916632) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 6789194527430081380360) (lf 833265998702641304) (lf 833265998702641304)) (lf 193520556769360) (lf 3473695)))) (node (node (node (node (lf 1335435) (lf 3178809) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 9298113859841822457880) (lf 352291) (lf 352291)) (node (lf 17114341559) (lf 90169349013516) (lf 17114341559) (lf 17114341559)) (lf 1925283)) (node (node (lf 7379454317793767399556) (lf 3342701) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 9297978755151535980574) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 127555697705016) (lf 119310502109321) (lf 119310502109321)) (lf 68726792478797)) (node (node (lf 26939175854089) (lf 12080021539) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 102266661453876) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 101167015591986) (lf 53331750412305) (lf 53331750412305)) (lf 68727329169461)) (node (node (lf 2080563219) (lf 92368640737296) (lf 2080563219) (lf 2080563219)) (node (lf 1098979476296204436) (lf 139651667968076) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 5973286937) (lf 2089213))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1134999473395925020) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926222979120) (lf 114358739402766) (lf 175926222979120) (lf 175926222979120)) (lf 16443613413)) (node (node (lf 15944059559947) (lf 3359103) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944578930204834) (lf 138549069316126) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8634004080183119200394) (lf 8781397866791225835556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301)) (node (node (lf 114908697059465) (lf 1008911880586788928) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439284441139) (lf 9297996782744185028662) (lf 32439284441139) (lf 32439284441139)) (lf 123709085573265) (lf 2023543)) (node (node (lf 31337759285257) (lf 9298023783451228373008) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282290327) (lf 6124949611188743929864) (lf 12282290327) (lf 12282290327)) (lf 2056413) (lf 3293443))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 1135009369000722460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 97866467393556) (lf 117111478853765) (lf 117111478853765)) (lf 16577781927)) (node (node (lf 918813498284261508) (lf 89620801110044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 9371864816135868874792) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 8560226089090658467876) (lf 130306960662733) (lf 130306960662733)) (lf 17114718415)) (node (node (lf 12013707411) (lf 14227767363) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 109963645616186) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12544200349672429617172) (lf 8523833451)) (node (node (lf 972878684850651272) (lf 6198817661073102192664) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719541) (lf 6493992579054663139336) (lf 106115288719541) (lf 106115288719541)) (lf 8389369885) (lf 3408153))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 6641584558137745408030) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 114360350015526) (lf 13893165191) (lf 13893165191)) (lf 7449976939)) (node (node (lf 113809185431691) (lf 1135014319085289502) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288653839) (lf 8265042159511796252716) (lf 3288653839) (lf 3288653839)) (node (lf 12322785372643846045710) (lf 101166478721066) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1712305)) (node (node (lf 99516071190675) (lf 1144052856904466556) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716797751741530132) (lf 116561118134336) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 581655) (lf 1711436586065756268)) (node (node (lf 1279038238836817932) (lf 100065759117336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 8560117987306438590472) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 942181) (lf 3227941)))) (node (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (node (lf 17114292383) (lf 96766418878476) (lf 17114292383) (lf 17114292383)) (lf 7315726437)) (node (node (lf 80396297311661228071944203) (lf 3195253) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8560081976655523119240) (lf 7600923336363444011038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 1933420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429720636300764741676)) (node (node (lf 44531361882121) (lf 1135006073083625524) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 127555697705016) (lf 53331750363153) (lf 53331750363153)) (lf 139104664576213)) (node (node (lf 3691175943) (lf 8264952072126085890064) (lf 3691175943) (lf 3691175943)) (node (lf 11437512781245968695334) (lf 138552290541646) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 15101272265) (lf 2089153))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 927836086473162780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 6493992582353198022670) (lf 565315) (lf 565315)) (lf 16443547813)) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7600869298665473605672) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 96768029491236) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965)) (node (node (lf 114910844559497) (lf 13087801408) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031319406406334308386) (lf 112162400469046) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 114912724066449) (lf 7986798647)) (node (node (lf 10330573028832560988168) (lf 113259361976336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 6051171642093026263048) (lf 35737953558581) (lf 35737953558581)) (lf 2056347) (lf 3547567))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833174565) (lf 12885426204) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 91270471270436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1621353597059760200)) (node (node (lf 918828891648401540) (lf 112163272884252) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125901) (lf 9298167911833444024360) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 6789194543922755797030) (lf 121509793800333) (lf 121509793800333)) (lf 1958125)) (node (node (lf 15944596496403) (lf 15033172003) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929061901273685835922) (lf 116560715481146) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 119311307415701) (lf 16980599027)) (node (node (lf 1946378251) (lf 7084306412609045069848) (lf 1946378251) (lf 1946378251)) (node (lf 106115288719513) (lf 8781388844198808289288) (lf 106115288719513) (lf 106115288719513)) (lf 14832804045) (lf 3391773))) (node (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 92369580261406) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453701) (lf 96768432144426) (lf 44535120453701) (lf 44535120453701)) (lf 7449960491)) (node (node (lf 113810124955787) (lf 13087604776) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449436199) (lf 112161729380396) (lf 7449436199) (lf 7449436199)) (node (lf 131405532684431) (lf 130853293113386) (lf 131405532684431) (lf 131405532684431)) (lf 16577896691)) (node (node (lf 117108257235077) (lf 756683904920027152) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 112163608428616) (lf 99517816152213) (lf 99517816152213)) (lf 2023641) (lf 16980599029)) (node (node (lf 10478164980977407000588) (lf 7600896311467144855576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104749883086422042) (lf 127552476479496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 106994141370981130044981282) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p32567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78474b4ed98bc21e1276bc0bd03f13b5625685c09da705e400f4ea78b921d3c7534ed18b0611dc23a825507753b3e3f2887b11653b366a682069d97069c764c59d03a13b1e6ee84329d8b00bc1c64ec3810e35ba760c07b00e6007a75fc1e707423af61fd880f1d7722bc40f4eb98896155275bc8b91019217e45c885f0af51d163a087450c393ad62d88e1c9d6716742b44831906620c2758c8bf109b226c4264eaf8d6615142754ead80d606fa755c16903793aa61f281cc9d4f1e24752ce270bd5053e1cf83a5029e0d0a751c33703ad3a860c085689d3f0dcc0dd4e9d9a72007a74dc5390a0d3a663a78e1c9d2f059c0fd4e9580d606ea749c635047538de0ed874f1ba707ec6e98e369d2307ec747cdd3116d39be3a78e6f1a793a362c9851f0bd13a2e45c88b71c393a262e58e189d0f1d647404e85904e20bc45c887b0fd221e472382069d0705dc00f4e3b9c7638623f9c8330fe53a064388879117221ec40e88b7105e39fe1fe878b05ea10ca73ecc9519460dc46334e7b8bb6150c2f84e79914a204273bc5cb0b2a386473ac1bd1ce721d4738c8a50fb139be6a58e1c9bc337841034e6d8e9e3852735c827105e22e443d87e910f2081c734c5ab0bd5385670a8e1c9bbb377445b4e578b96395a71ec6d70a0138ee43888b9032638ea716ce3d0fd11d963b387650c391fc63f88e2d0865399e07e85029ccb177c2b44e6388a21592730c4ad09cd397e0ce8e089cbb20bc6f282089cb721ec43c4e5982ae0d5a72bc5951cab38c42f54e5383c207ea728c7df0fad393e0ed81931bae081a726cd4f0379025e0c98e08812b025400180969c970c542194e4981ce082a723c5730bd539160b48dec9c871d4c3bc4e418d9e1b4c30e4e3f87860e8271ec8b910e138ee3f482069c7317ac43888b91c6f1fa445b8dee9be3175c6f84e3583d603d41084df58b2237d240ac833102938ce6a18e31886238be43c8e2d90f620ba715c15d071938a63a78d431c3a389e4388e25917222da711c11103f138860b98e009c3f21c46a14e1d8e7a1e2270dc5ab0ef138662ca85ea9c2f1e2470ac8b71172209c21848ad8b92376c6fc88ad0ae222bc43985ea9c27079c3a9819d066e0fec40f88af0fd6081a708c73d1bf1383e23784a29c1b35943bc4e0b915e22b2704c1e7040d381e45888590ab138164398d429c07216c43d88b30ef1215e42b88af1075216645288589c0317446ffc58d1bfb15646fdc6691a8537e63a78ddb0f1222b46fbc8af117537d62ac81bd1be7215c45787d69be31d3c6ed88ad115e1fac45d8def9abe081a6f6c5591bd7216445287e103f535966b288ac9bd3069c0e84de78e1a1de26f2c87b0fe11f7e45787de9bc71aec6f0c4311bbf1fa46eec8b9104d376e3a787789bb3076c35d8dd783f637563f48dd391721f726e8c5df08a2159a6e7c0a51b21195e32c86570b11373601980dc9b5b029406a47f590061fd206fc64f1b59036e06d800501bd372e34382b69b8b08846e24dc98c7a1cba6e3c103009a16226e2c157070636526e1c5d90ad1370605582b89b7f000c081483990de20e26dec4d309c617026ddc1571b7300cc0c24db78c9618726dac473003d113e21f8553089d36ce2cd85889b6300ec2b1818c9ae700ec6b94daf83e207bc00f4dad809e09623e2c8a90f891eb63d680008f5f1ebc000489f913e22a44454dab8b3615a26d4c4dd099e1702401c8a710051f6e0df87bf8f7e1f6a232c44308c9228602a85889133226445047b5906e1ed4450871c9b4f013c12a489784a2094c006860b05791ef63de88968ff3229c3fc4da5843600f4320823e910f223c34f46858bfe1ef444346838d061a142e04da388f2007a6d0c01505620d726cfc803114e22726cec68705710cf60a6833c9b37200c45388168fa3110c01e864108c11ee6221803d0c82118a277c1750f721f42274c4ef0b6a13a26ccc4b109d5062e00784730316365e2d184a28f8f21bc3e34d958e060d726c9c21b007a190411e488391261fde45187f6804f18a401382288f671ecc44185fe9b231a3415c4d8f8bb216642f84d8d8f92042e45c87e882130424006810a9b1726844e087171389362638186310e5902b605685c09b0f02ac34382bc9b0b195434086da9b07167c2a485f09b0316642c44d7f84d209745ee4d7d8a521256256850285af029416b80d48923125424885889af71a3c15c4d79881a35de3b6876b0c3935d60f5801e894b11c42398258893f12942be849e9ae7110c2b1863d08c935c62d181d29adf168c0ea466990e6199e45788568be719a42f986669adb07ac0594d6b8ba2155c0fc8d6990b222943f04d678fbe359645788729ac712a42644d61896a14226afc5790f11357623784ad0a4e140a6adc46f0a0d35663b187849aaf12b42724d5587d229fa6a9cbe317de09b45f94d518d1a0af26a7c7e911721f526a6c7891a971fc443d88c083af07841fd41cd83ae16040e64525890611342928d49906a22a442846a78d4e1ae430e46bb83b634f2354c6a90d7618726a3c3bf066e0e821bbc33706ed247648e89190c3935160e781d1010a0faa6a1c58d0b8a17aa6a0cd411a7f34fc59c83c31639350650389f7077e27aa69fc3cd078e2c5269ec19d040d34ee2e3851d099134e605180a70b8134de30b86030072090269ac15706b5) (ReplayFast.packedGroup 6 0x56a7c1c63d08c11cd625685008e631cd430287309f0312a427b4f7f8b5e13da7bec1a902b53dee2b687d1072d3d8e3db88669e0b175c7214e979be606ea722c0a501b938de01e8641048137fe25484f49bdb172c7bd4dcb807611826d0c09b0f5a205a6bfc63308b922e6119823108c922be237849a9153057473248a7805a00c42b348a580961622451c46f0939226e0d5801e912f16747b14525887e1492448c5d11bd922162eb8e3691031744722418b8006062a43fc73d1dd121ee2e28dfe90df175c74b4377877e0dda436c5311e0921ae10f889690d3087c6e5483384ce35fa19ec0171b41084e10c833c804f084c013434184320d0219fc219067d0d0e10c8342855f085c157444d887e1132114c2130451208e419882290c321ec43047c390f61f0a3f2c87b0fc91ec645187b090cb22a443247af91521eba41ac8a91069211645488909087226c42247cd91361f322bdc8a50af51fee45287fa90172294405483f915e20fa04fc8af013d21064578842904b22e4420481d917220723ffc8b90ffd1eee41287ba90a721bc42947c190de1f022ffc8a70bfd12ae45384aa8f5b229c3d645ff90fe17fa433c8850bfd219644085fe8b6721b42d9486390d216ca430c86b0b65210643285b2907f219c2d9457b90c215ea3e1c8630af512ae41f84aa8f772104255409f8f86027a000c7bb00011ec63d88000848f08541234f7b8b2a17a27bcc403056e184c15a8f77802a0d72731c59b0bbe398a22ac5e108a93cfe2d18f3e9cb3088472c40df843a037a6e0c21f1b81369e10e8da69b9f087c6e74d87843e361a6cac2211b29129610e84a49af7087c6bd4d51843e3542120c21b048108fe10d823e88bb110c22e44638886118a11dc21b047508f610d823c8473086c11c4257843a095a12cc21d04b10ad610f82b484ab087412a4253843a094a128c21d04a112de22384b688bf110c22f44618886118223dc44508f50af610f82bc856f087c15b42bb843e0aea15cc21f05710d76110835c86bf08841af435b84420d6a1abc22106ad0d6611083589a6b088469a4f618b3e3d827bac1a1039d3dce23885889ee311bc29984a29edf12b427547db8fb621f27b6ce35003d3dae015808c88ab1c9422a4f6988de16227b3c37306ea33227b2cebb0fd53d8e0e881d502f23b02703c7171c0d3d862ed853b0be13d7e1e48eee9ebb175c7294f578e2e3d5a7adc1db1cdd211e43d88469c0f175c7034f5990b622ca703c77902e6381a42bc85709111fa645c87e91a793d5e2eb8dec9eab12b42ed852909c93d4e2f387aa9ea30f6c0c08eca9e9f064c1034f4d8ba205a47294e9384363a4a7a5ce71037d3d266ee84349e8f05740e84f45904e10ca7a1c7610ebe1872790c5b90b7e1e1241ec8a51079391e0b48e531ad2155a350c6ad0d411f663ec88a5105610c2406caf1101a2af472387971e413cee78e842e9e43162c790859f1e753d0643e8e530fcf20cc3f34f219e863d045778b0d0b323c844f28af9161201bc2e88169037239447294f438b16168479dcb0d1e762bba723caf1101a391c3cb87a3161a2bbc4f28b111d0316547404f419e42395c4f24e4795e220343cb8e468d431a8430e4f3f8346021c0e74e47957a1e8c5868aef16221d6474085710b1a385c58483cb1c8e2b9a57ec50d15f922de45c88b70f113cf61e28eea9e772c44740c1e10b961d6474085ea900b228c4024f398eb238726fbc73d1e623ca440fcdf7103d3cde2e587591e6b078471cce390ae63cce2b88ecc9e631d647514f2f83d235d2733c46f0a66399a796c313048a31ba795c59d1c8d3ca63ac87889e4f033c00f4f25817a07f2791cefd086d3c861e889e49beb05a46fa4f1f80da04b278ec7df105120363d1880c90231fb445288111dd1123e234848e9e3721243e44ed78baa3b5a6f6c1731bd93c6622584889e2f05cc0fd4f1586da07ea406c80d16192c1e40387b7800221bc3db480d901a1e5c588480d8b96203457881db157a3a147898ae71da2279478a887111721fa445b86bb0412081c57681910af20d141ed878d0d862c1c07389989da3172c0ed8e3a960f038448780f3160e3b4474d4f158bd6350c2c58b091c8f1ca47234f13879610c26c8c21f1b213c460c981bc9d6717847594f0f810e152c0a44f0d816a0512785c15d0ab13c26377814a9e0f07340e781a707d53c162378e3c9e07168c043814b0292028406e803700661274778c585039d1f2e3ef87ca901b1e8c4064beb82ba1754778485b90f6216a3e7c8330f9d2f7e6028bdf04c62faa424c8b91091367601580d48383087c6ce41b9838215cc0dc4f019d6e209a77fc5b10b5207ea77ec1bd1df739c44154ef98a2e172c2548ef30f921f3445c889b109221dc27b8ef78ade17a277ac5730ae20e92779c0bd0a2204a2778c0bd04013bbe0ca8e76901b1e5c406445588aa15926d5c5e10e5236aa406cb1115e22a1420d8b0d157a172c57683c510193bb641384349d5716447554e478bc23a8243cc1a3042207540e880f51dd92036576873d0622091421a8827105e22e443d880d10f2391c1d24d5399ca0a0c6a94eed82ee3b02775c311086d3ba612283a49dcf14c46ad480191362002772c16903f53b8e18a80e71cbb39742194ee19c1620a276fcedd07221c8c395861c9dbb060c0bd801e9db7)) (q (ReplayFast.packedGroup 6 0x2f409651258c7e08ea65dc2d31975448e01a823887df0f741f75075a0ea1faa890cd391f89447e6b381fc9f271f7c7c9511d8d1a0ada88dc26f195944668328edaa22f0f0488ac24518e1444e5258a55066e294a888cb2f16ca0cdc5a5510f802a0632886cd3921620352885c01b003a1d12884c63b0475441e019818c8403175405f81fe83ef07dc2d58200a20b192c3a5510389f2169c2f4507d8ce641f2880c5c70bd143fe3bf85c0a1fb1e7c4d250fb820203fc00f50f9806e43de05080d6a1eb1c34731412780d6049a879c0a501ad417601c803d0acd0e8e82e85ea842b085410c83a2a1e30b4464450ef8b9217a27efcfdf0fd543b63f580bd0baa3f7a875c6370e5d43a6397863d0acd439e2b4856502ae00ec0c25049a0921aea872c54b0ce6128a871cf432035438632b8258824f02f428d8126a1bf11dc28150dd8b0a06b428190db896a007a6e8c59b1ba1321e17982fb190d31f617b8c7ca16300cc01b85669f331b3423484a91f321e3a03ec07d00ea007a84ac03521290f7685887a907c60f7459750d78142041a1eed0b107c60f7486b50d99c6e0a7a86bc3e321620fa44f550d58eb241ca869c5bb09c90f761ee8b15032a2cac1de906f1495412e8258d3ca1a311dc07d8502a19f18f425050ad811242b2866cc93189e0da463350cb8e2e21ea6fec5c51bf943263d48a6ca18f152c0a54f7d83d23df285ec7a5175542c685883e9217a313a862c8731d11430e0f485c0a183143c85fc4a909f1408e2cf9022a117065484550bda17a29a40b789d4a17b059c0b98a149f2306b47c850bb969a1c5c58a4e4d82d216440ed8e4ca1731b3461d4df58ba206546fa50b78d2a1dea85ac1db1e9d42ce25b85c0a1630fa41f181889c9b06747268d3c9c07380c2ac50af8d3a1dea6c3c2e51b0e0bba856c6730a96127a855c6b505dd42a685490ad215633d2856c2c1059a3072855c2c7183d42a665f8cbb0586305a853c039214b18fc12050a38d6a0b9a850c1931c9a3d3a84fc73d13ed42762d485eaa1371e3471385e88c9b19343258588a13317142ac4a0b8b1a16442c78a0aa12f28542ca8ba2a11342246515073a0e617a284ac63b05c60902849c1950379424622585569eb33d646ed508f8b9e174c5c8508d800a0ae2845c19315294226649836b18cd421e16f81c0a10b0c7c177508385661872840c815118541fe0f085d703f941f623785310945415e82b849a9cef059c73b507b90121ef434f505f82ce417a83cc6b31aad41de0ce8e48a0eb1f7c0fe5073916e21c2838c7e5104138163ef8e04831f178c35984e48313063c0038188a0df05a473b506d90ee13ea327c64f04b13a5e2a281449c47064c0ed859102d2174474b855910aa217408587e71c460812835c8250fb941a601a80d480b702ac00f40018d0a016c00050678e9e381a3f4c7e910e141966b38e88a0c739c40dd506184860a8a82fc3c3037941767de8870a0b714ac282505980923daa82bc03108c9415622385c0a0a718fc396505181e60812827c5c50bd141362be8500a09738b46a150499a961e32823c73d1d4d411638b8e42a087112c69350418d2202c415c503f83ce082275ac8131cf2379445e8eb4a07b079c81dc7591c7140e631d9037806a09027f1c0e91fc613e281ac63908c140ce0f580ff042140c60ed8206a05f11ec2c4502d8ea62092815c71702e63172814c19d1d321cf42bd88bca04f039c10450258c1a1cba811c6730a8e128a810c3fb1047208c45a501fa00e359c2f5501d9cb617aa80dc7010e5d40660d28090a02f1acc3568460a02b028406a50138b06128a808c1a703a9403e2378500a01b38d444b500b80ee06940e7500990e63e2e3ef8e0b1f15401e0ed81faa00b396c2f6500389522092800c03708bd3ffe2de84ea9ffb00dc7fdc63d08c53fe62348dfe9f2b17142c6851908963e527fbc0fb003d3fd6231863909d513b627687849aaf14ac6ab48878bfe221a7f9c67910493fc671685e89fdf02140e64fed810a07521a9c3530e153fae2be858503a53fa6339854b065e127c152803b1fcf19042324ca7994e31dc1318c689b130e346c4839690ef213443b4fe583460752353c6a70f093f8e2d782049fc3012414e4fdf8fbe07e27eec03708c11f0e0ca873d0f8623043c74fdb8a623eba74bce970ab13f6641e848a89db16ec2764fd784961d2432d4fd58062023a421c0b509d91f8e42187e29fa722f47e8c1950af53f3e42687ee9f9b3d0c2e04f0b8e1a3c2a7e5c031005613a27e4c5d50fbe21040fc8fc78b5e13227e2c03301a90d263a183490e153f0e2d6878e9f8316c43c44fbf88ae12727dec10b1c4a3ad675a8d3c9f7718747dcc4b30da214027dbc6d10c3935360738d4d04153ed600a81849f6700ac2734f858c1a1cb20d5c1ab1f0936460558d909f4f3e9c70e4fb18d9a1e327d7c46f0a053eb625884e690cb11a427b46618cc221944454fab8062117a7d4c4af0b81226e05080dc836306c444d4fa791823e966f2820a9f47064c0ed82049f43042c43885ea8cd319a42aa4f9f8b9617ac0ed8f9d90e2042c1024f9b9baa08127ccceb109e93e5e27d8eb10f153e562ab86671f2721cc2f448578b9a112c42b85569f2306a400f4f8f8e9e1e227c6c21103da10927c5ceff0ef13e2602c848a9f0f22c43bc4f85868e) (ReplayFast.packedGroup 6 0x498e128825300a6195a930c5991b863e0c2b140b181620af2239c4731b6501d603a824984920a6a92fc21b043e0b927bdc7291ef5497620182e6a10b08ac842525b8c7608fa92cc687057948b62c0857f0776471491652578e021dba92ac6030c261cba929c0e909ed4946022808ca49f20741fd524d8c06184c396524b8c7e0b848c25219853a486415243b3876a0ecc2c452498ea61d3c5b352478e06486a77bc4a90a1e1b3477b878ca48b143c8804fe981123fa2921c63b0481490605280d89fef03dc7fb523fa03a22ca91ec57709f948ee34a82eaa47318fc11f52378a72141291ac6370e5948ce3868335072148c61738761223548be2378db2a45b092400f522b8a1e358a7f0cfe1054948a66b28e42a43b1d0c30d921c904748941548822a44f1a6c3ba52258ea642ba911c6a50c393f867f0808e9047208c1fe52218c02096290fc46f096919a628c844b0cd217a290ec46f1ed212d40d8521b8c7e1cba7bdc5690b363dea90cc04904b1485e10d838ca42b0aa41fe52139e2239cc70c52118b620822907c8a7039d48360f38ee2a4173b8421952098006001408152078b3e14bc70752059f9e13da901c15d0e1a0e5a900cde10b62385a8ffc74908ea36028fec4450b1147ee06380cd003d3dd62ce81791ee922e645c82a4a3f30d2c8fa51f78c06182c33a51f58342056a8f9c1a500ad47c6374909505494716110821d077534560d391c503a931566858d150aa63152778c57d1de1470e2398056a37b021c8e191bca3df128c24e863308c947b6022802b012147ae45d8ebb07f5238e2e6883e91c32384471801ea3d306048f25155834e455285fc78d1d6242fa816c1e72059479e0d3808507c207528f2c3e71fdd478e1cb838d0e060d7a8f0c1a500f2073a8efc08b07ce07327d7c5331f5d47762cf852f0be1476e2be85f0a3b314dc2f8857d0b02140c8ebc5bd042142462e69090a3ab172c1d14f258baa3c9282fc19520bd3e9e0ce8fa690af163c42b51a987c646a28e9c1a904210e7e1b9839ea00f172c80344ab888212aa3ddc4410f7537c60ed8df087f318f41fc5059851a41626dfc0a51b7d474605582b48ac716642b150a78716429a22ac59b08a9473e19a83ff054e0baa80fc173203d47361fd88211d76379445d91baa1b7141c282847721b513d6289846909e946668cc83969eaf3d5c2d88e06a39707b43b185e30b8147260f68210a38f068c0ea8e351d81407e2e2858d203d47162bf83baa387183c3038bd70ce947062a284e69c071c5c7014cb78b3217642b24c058886111c2ed854309c92f7e6028bdf04de09ec65b51bf8a7e46d28d7c4430c32181c2ce85670aca06043974cf38b1e25620e1c1c30b113366148823c980b3014679826119b12f5e2a591b490672f5c8d78833196a09cc5f451bd888611142d184a0a377079c6f751b98af2081a0c7c545031d102620485c0a36f446c17349498e8e46aa4a1c52b031d25064a0850f0a32250a4a0c9490a2625020c7c443088e063a8dac443088a021c2d1849ca36314e48d851b38a1a410a8d8c447088a38f28d7cbd717e6330c1308ce4a35b171488f904ea357069c2c451a984560c7c15251a782e617446ec48af84560e3a25ac0f7096a140a440c531115d158e2ec856687f3158c23143f787f216c41fb477d8b2222023bbc7770b521df28d2ce891c4f389c79c51a383b645828d0c5ed1c5a08228cfc7f311863ec28cec5a90b6238ea8cdc3970c6e46661c687030e59465e5be86cd16e9462e15a82b7000a462a8cac221043e1032843c0a5210d464e09d86f88feb1fd41a15059827241628c8c60b0571463e21a8ddd0f19463600480dca25700d4895518b8c0608f28c4c0a50569461e31a9185806a08f2481c3ab0851240648189011d81460e31a8299230300bc11e517f8dc60a728bec345085145ee4068a42a2f31ad43c2517787620eac1c951758092095a8b9c65504a506ae0bb81aaa2e3013c128516f805a02428b6c04904a945ae0248250a2d33bdc3c54b6f8b262dba8b3c5c9207945963c287aaa2c70eec21451618e9e38e28afc24f077545766a188710216456e0798208a2b307847438d429e6b175c3a98f34a2af121c331515587b607528a9c0a1020945460558d50a29f076c2e581f8a29b17b42f785a70ade13da827c58d209d0e7e1b78cd4873b0e7c2bc839ca2970e3c2b1838ca29301540278502a28f1a1c16c8dc09107220c34f51458b4239ea8a1c6cd0f154506381835aa1ef00ac09790f6a27f1b5423a85009f9b177c256852b0d5e116427244998bc63f32018c4990c6600c4231513d8b26144c2f440a982aa02a400f50ef8b2643ba89dc5930bdd44e629c83290df144de2b785770bd238b4103513590ee13d277bc8bf1182213472d8ef709e944ce2ce807b02fe073a72ac5cb1ca9344660f8cbf05a6344288dc2b7057a02941774dbf85b600d406e4bdd9b7e333465a826b17b936fe6df825f04ee2fa26dfcbf704c233b25f1c009002e03525ebcbd704ea09a41408bd497af2f5c13d826317c52f5e88d8bd699fb36fc06b4cfb99f633441608d0e99772f4c63c826118d530761cb815706bd0b1e1638cbb183a0b2460b4cbb859632ea163cc2b19a60b1c67e51318006003c0c3512f8032002c06e512d83e61702895c63b047944a63e7887ca24f))) (q (q (ReplayFast.packedGroup 6 0x4f563a7878a89ef21dc27b53d3879221fa9e8c5c90b8a2e929e5c06927954f3e72d8de51c3216ac7a7519d8b2a064c39e83a3233a16ac76652138b2a484a802d0051181019e033816d03754f362338508a7970f240df48678e1e1c4c4334f7f9092042c074820b041215dc7bf53c98326082a9e3c59525a541863399060a78b1c3c3898f62a553143c95453c38c423d8a9e0d1f70df14e7e1f3939ea567039c959521f8a66487a920c66f27813e8601a92409b1308ac1c6469b9b120a9234bc6970d363d8a580cfa127292b5e580822b15ad4f06335861ca77f06940e95361a6c21c8430e872726c14ef61868432a7771b5c82d53b98d6e13aa9cdd39b11814ede6c986412576118a829d05307194ed693b887088e71cdc23953b38d6614f427253b186a247d290bc221242d4ebe03c8d70a75b14b49d5c4ad0a094ea635f8784a74f1d4c2e492d3274b35943bd53a38b8a15529d0c4ad0a5613aa9cfc08b1ae14e7602c81d2a737396c2f753998ce6126a82dc4ad20b54e46256852b227e4e4222dc45b0acd222e256852b227e355c35792b08cc7198c2268835906a222a9cbc4af05713f8e0748fe30aee13ea9cac1e7204d149e2568527201d4e4e89f92b0a7233f34958538f8a5612b489f92b10d5e114c6ab538d8b5617a2881c7ef0216213443891029fb312b44364e3d8a7238f2757c4751d3533c62f18eae99af144c7ec913c8fd31fa42f44c039806335c1308cf0a6eb4dd445d531387ce4c4a9c5c4750b114e266a582048317062c08653878076127277bc5c71ded4e1643b85e8a70706840bb81cea70305a42ac537f8d7e034499c537d9a7203729bdc4bd11c54de6044832125d14dde2b4856d0b361f429bacebb07f90b261648c80a6e7385c9b8d35708610fe601d83f8a6df3a1421953638bc64d8a9b6c2a3053619c4120536ba10e1be29b4c79708513e0e2b38f830ad14d9e80e882ea6cb178c06886bf25ed4d8e3598d58a6c30d24353535f905210da8fcc17723f14d161f39344a6bb05040a5853302194d6e0ce820aa6b3168c0bf803ea6af20a43ef8efea6ab0c3440653538e1a370a9a8c71f06a54d3e11a82e4a5d314fc9744ed98e523b627bdc5e11ef5473e19491cea69b1adc9a5c32905dd4d262568fcd227e35dc2e09347a1a236ba9a2c22b262d12362ba848ca68702d40ff534181f647ea99fc19d1dd14cf631c86370ac920460ce88111a794cee0198186a67308ac19082eea66f175c99b52878b0615fc3399286a66f1a749868ecf0ef512562968494a66b37040a353338e1a15aa998d06520fd4cbe0ce8204a65b05747f7532b810a0cbc0a5532988b6139a94ec5cf253922e60448673215a0cbc45c53278e460d2271dc5c91c75484e2e49212a64b3d941fe53238a961272990c54502954c7e2198f1d9e3a07f298ec5a125d547e60f791f8a63710b43d54ff59fea139a98cc2f507f94c5e042832103aa4c56152829b034a193a989c08102fa0732988c5431b1d4c3e2ff889ca61b175405f81fca6170cd41fd53098f0e1eaa983c07323f6051a8e6c1e723994c162a284e889df053427753038cf21a7a095c31502554c06303801ea5ff1cac97ec4590ad94bee2a28146a5f3218441052f7895a14b42754de987b637a22fbc3430bee08a2277c4ef100d4bd618d8432a5e702ec0fe52f18112052a977c04f0205115e85880d6807f115c45390b120ba00fa3f8c7f1040d3fe62868ff88fc712a43f184c8a5d7176c97552ed877a057476552eb8a8217c2974c0d102954b9e17d8208a5cb1d4c9058778a3b7176c29491db0e6948f62d7923ca5c714a42f852e18a92363a96fc5a10be14b766d785c0a5b7116465b4fd99fb221d296cc0a102954b5e39885bb0b6e406c22c863709c94b562eb81faa5a717242f551358b5a11a42899134a5a321c443987df1c1607f42e98825259f12fc3bd4dc98ace37242b452cd8ba61dec2d684c6a597152c36b8d5b08de03dc07d849d08ae007a771c1db1dc53e062878f80a5930f9c93652c78ce60a92962c08b20f93dce3a48f72a4830b6c92050cf8b46022c1f3822b1fd646641cb8d89219d4b0e20e87aaa58318e422e52bf834e0f840e950c78652431a95ec46f0a6647ba95dc1a701160f846b852b987c23fba95bc5d3215d4ad639387210c394ab611592aca5670c5409452b19aee1702957c345115d4ab619182eea5570a9c1fe4dc38b32370a954c5751bfd14be2cf846f0a5e1272953c22b07e136d62228db48eef1a543bb52a58b3242c493050578a5e11bc2cf9057240d4a8e4158434a54319cc37c529f8a6e363a94ec16f1c054a6e38683bd072101d61ec822b064201d294ccb0706814a5e25488e2a44b174c9125295845642aa949c317086d45f68be840c90471d4c2e98822a5231c942b4528f9a6a1032946c4790cb51ab639286ad0f094a2e42484fca51314cc6ad52878112128a942c6d7246d4a0e304861b0e5d40963009024a503332468b836918b149fe32a82a2a3fb183c30c874b23f9037e14d80df054949f628486e50a0549ee0509279808a040a863c087218d49de712878c9fcf00f47f35275870a49ce01c823e88033ad41d04219842e086420052718072490a937c15d24db08ac1cb4c1d983a0e3a935c0a1020549a630186050edd499e0ab835ca4cb1bfc39786010e95) (ReplayFast.packedGroup 6 0x209c7358e851f8338942b88fc0a457069403c8d6ea40b0f1c70a51d9a7da3d127c6ce0b1d3d3466357861c99af164c2348cd6914f229c7c148058bb2229c93047f58196034c00f45fd8a1e44042facef310e108a62fa85fd0fea08a23fecc4f19460dcc64a47f78c66118a3dac5530f6a113a2fbc7fd0fee20142fb4c918d6e13a263ecf8d08510c0e1818c9118fa30ea181cd1905f60c0c6374d1998620be46174cd5801a0014048437586ea314c66a836d198d0dd61ba8c5706d631721bac37506d234628e1c00d000a0232383c6ff0e0e0e520bac14d02e946f637e8340a1f343e487b849ca29f0f1c2185093878e424a89bc331018e3c0a756c5971d5944a62d18db5003e01e424e50c781c24a1280cc0fd0a7250e2801d07103fd3eb602290d6826f04dc7cdc1e904213c3e29b91d89ae703cc1049137240935560d280f9042114fe04385a30bbe11446e8853f26b212740bc8db501923eb2673c1d120320732634cfcf062a3bb2200c73d08012f9e1c18d34901f001440744a185ca4964177446582aa07ca063c0c7010e168c23283dd23ce35bc0e681a1094203349a2818c894311940438325018e0f746b781a50342400c0e685a323ce4d149ae80050319119623291bd094206840d291fb218d298e2e285c70b96298a409c1db1f3a17b2407c0ab24b51f8e38b940c894310e4761447383b6412a232c0c7010e0c9497485a30c12002400d846509420f94239818d039d11ce04385a308e5128604385a31ade11ce2c29322818f0c9404380c7044208748638f0f016a038425087e3039a400c68a818108e51f8e25083251e1e038486380b50a96021c063813325d20f941ef87e308e7186c30b821b0c2218241108929123a23c4474819d08e6057486647e387be0f9430d8617043a18443048221082203f4494891d126223f44a5894f066e143c1228ce68943031c97089608267086c10e83e90535031e5eb80871eea0c9497485a3218e033406391fb1b6a47840d281811d860fa425081330bc244a46b986b505ce1e146ac8761057911ce0ed8f9b229d04ce2d180871eea431c8fd91e1030203340638db5034a3b0c1f484a1064a4ba40d28ec307be0fa404385a31aaa2f9c93181a51d860ef48f0815d016a021c2d191c301c204cc07d849d1b1e11243f1881308e6203a409cb3f16962d0c2878c69191609cc5e847e395c62b5456c8a3515ba174c28787e3200d203e0ce933f101e204c4208de5040a16ac0ed8a6714da48ac5324d5581f2498c8f94be7834a3b0c1ef83e9010e168c6aa8a95154e091493191c3026603ec6c78aab1566143c5f38cb304e6338a250cda5047e18d425051a183b64682894c0870b464c8a754c0871d5104a678d91290251379e6f38dc2a87f359c7ae543d9166396c82740a983aa0744022802d01514c0610d9301047d50ee31a823ea41f16740bf920ea873068c71a8211029207a47604f938ba602f47c9907ea2af0e2c939461f8c3e191c8ab543781560af2a1ac5171efd3446022808f000a041a669cd1119a550ce03694318a362f42750c59d1d4100fe2cd803ea3eb07a48fa542f9a3233541b18d22916f1d3c0ed87f1086615e445b541990923894a0c542d8e9e1e2c6a58f4ea857173c9fe53538bae1f7c7058f5d26a6390aa14c7dd11563d74782935382ba4d4a874c59d0bbe43a473254279a86359478252a99c4a212436692a90f1d5096280850508ee040aa11c38724714f960248289012532f665e8ccd04d232ba688d3e51a220b3461553e585a60b3c60f4cd399a64f9468854218cae40baa0fc42d1a81507639e83a4a837059c7275003834635ba78dc5c70a3a17b2779c5c7200513e6254851101d613e478d8ef2a83313ec27c85751f85476607e91d90b6a16e428194178b0a0842a0ac3df1d85504e3c68eb109f9463e3668315231d504610582090aee15e42d785b109fa3ac43c7540f890a11321acc2dd24850d5e1ab8359001e183412c540d83c22242a05cec71d3150260ce940783b61fc243cc87903d2471a701c7171c0650162b88df8a8070f3421854018d0e3702829d05307214ffe2e585eaa7fb05a472753fb877e10ba6afce250216357a9c6c20b041215cc9c64fe39092042c7f151038fde440c426856f09f53dfe2e485ec8b4f145c7bf88710b4d0fbe1f783eca133163484c53b183de4ec29d1c58d27454a1e2a5928686a71d0c1a950918b1e42428f6c12f23d947862d191e0a3a707a48e940b18d2202c29fcc5c922c1240604289009f3314347cc50dd83524372292c0230a494fde2578692a7eb172491492d2a7df3f3c43853e78b924e92929c1e71c4a042c3ac8deea4231c5c5af488b895a1d8c8ca86b30a56222c3c2863d27253f3e085921127cd169e074851727de17bc2d585a70ade08247e79252a5df02ac977521181ce48429f9cfbd27c1357e104820b0b62357a9f8c51f22754fbe28b85ed1efe21c2238c471093522de45b8826a7db042c712878b0f1a16c48dc4e6b904e20bc7358e251cb642746af53eb8e9e4fa61df8e14a4b70bac92d82e4a7cf38940858d5f1c914f961688c16a7c717242c68e02a7c321c42f653df8c6a4f7601c8240a5fb429497e82409d3f1d3c3bd4c0b9d3e06fa08ecc0b023a311a9edcbb1233a2d329ecc3c508694f5e98787189f4b450c46080f31f49)) (q (ReplayFast.packedGroup 6 0x1ac491150099d12059c8044295852a508aa07c5c9287a41129ebc1811ba13b260c08ec8a7a71f7c83f53cba5a615c47c753918b2a411a327c29b0c9e0a92836d13d08d241b271fc73d1c7e3ce2925c2110b7a399a8b6c8bf109a3fe277dc3c713c93ab621a8efb1d5944de12f8d0886931c841a450c78eb24732852c7a3161d42869c0949d0c564f5a83cc7591a0d41d62de84e49c7f420471f500f9fce0a7a798c54d1b1d38fe0ca83371c7d210e34a884297cf2f9c78d4eed817a3c6c6b381f69d7f06042b54ebd87be4042750c73d1ded387e9f68e1e9d2b0bec9f64e738bd615cc7044df59f7a0f1c7764d478e1a3a82683cec70f1533d63a78ceb8e7a3e62671c3cd02de3c4266cc5971d29332e01d8fab0399330682e90a49967175405e81db20ea34f2450c8a1284131e61e38df498bf076c8038dd5040d2f9e6b38f2495fb1cf43ac8f31103e1e3a57bc44915e7178c83c46658b9e199244fc70317cd223663c827918bd22264448d0719d609746654889911233041328cb29113097c1388ce2907306549e948359d6e351a3f4c5cb03b61fa23fcc3c7032a1f067a68e511d551b3e36786928f6b33b413a8cde8ccb163c2ac465f894e431a323c20510e215cc2f446279ba22bfa22fcce1188a0bf467a403b8076117a30fd171029117ee2ca85f3832a4f2a27cc5df272111f62eb941a889f152c89b42cb9d7a0e72164c6c3058b14c480742938c1a19d2148c73d033a1d6419b8ebe851f076c8504287850e144c57e428795ee143c57942479ce6424a0dbc3150d9a13e209ec6230902113441a865e80e350940844029859200a463340438c663f72014c28f005232041628695057e0b2c64c8c89192a19046c98cd9206e096c1498287179e32746398647008604f464d84870c3e222444687f90f82091c1cd8c9306fe313c0db802100e104f609e8290851f00a464082c505920afc6338c9919120a3c6c9429189aa036a06cc59d0ac900a63138c81058a0b2434a82bf18ce0b2c64480350052096c1488293050e2f3c64e8c730046121432382fd1866028409880d909721994a0740298d2a0b2463382cb006a32041628c89057e08e48c3924b193a17cc6278ca306c20afc23e80290c4e113c3da88390bf6223432f45f3858a32249258ca3057e00d411e8601230e327411c8361070a0dfc64a8c930be611f623e8485297e2f3a2f9c6fd058a322444f8bcf298a17cc136916d18e5531637e8627087e19ec10b88890bfe19143738ca0913f189c0118283298a113434e8719113e17caa62c839111a17ca227c029089d52fe09c94bea987023ca60c00d01a952fe66a80d485970b2c60854bd8592327a66cc02f19b10b2e64f82cb190152ee6448c110586320263fc6130d81305615f80da981f303c16882cb18fd303e64282c3191d30366078c15058a30329ecc31d27b152e60ae817703f6007c0ec8d54a96f4c4c00f54b583b6172c9b754b39b2615aaa58c8a703a5447e2e581e10176447c2f651bb91761fac3ac91ba80c715c40df400180c60002a4dd49b212139361e38e4ca7fb17449fe54af9f2216227a2d2531e8952b61958085028152ae234851509f53e5e3668f96a9531b34a53c7590f15496692c904ea68b16b49a254a58e7a3f0a596c5c50b922cb2142c2450509528e02c812aa943076c3f884330af2209c4148e250fbe527e77f878886931d7c1a450af8bae42ba7e1d13d0d9a21c44248e251f8613d2a4ec1690aad4ed69da8e88a93721544248ff8a933175c0f088252851525e0c981db1d994e062e893809f0f21642d88f86a92b060c01f5493801a035aa48c5d102d207e2a47c51510c952362f085c0a7f3076c9fc548b821640c2a44c7dd0fbe389443994878f1252162b885eaa907076c0fe87dd02163894a40d0310af23e3a78fc47d0896146c609900119490c6618c8f1ea8ff02040e952b38eb23ca445d8ebb289504de0d18e35026e3b026c6d0271b1a4acaa3ed3951baa41faa3dc3bd03a151e63d6881706220f52a3bc08503a54a8e73892a2a8eb15cc96954458b8e143ca2244ed8bc61afc27651578c7e455aa07c623281d300ea3a8cb304de300aa3ac22304f6300aa39c5df08a213926cdc3671b3551c669a87090b8151be1f3946d811635baa35c111037551a658b9211a4222da28b7c04922dd519e0d18210a8c7518c5465465877e269aa31cab70e2e2abaa30c1a51149517e5bd8b770e2e2c72a2ec1db0e9e385c2bc8de0a8b716848f35459826208427b3c0db0bc634e2691c411082a0d7a68bcc591ece348a1b5c36b06ce0dc4663436b99920dac68b545782ae34d4207835ca8ab1b448075453877e378a0e2c073010e07148174f178ba23c5aa28c5e30d7e35626cdc3d51b3646f2332c8350cc9513e0d191c88d3702040be82310d354b8e2ed92e29ecb025c7b2944aa89b079c71d51eb866e47ac79c544b83c24852a24c7532429511e3a981d6a88b1b348b4c4a922d1510e1df8430a883164ca1cd367086540762b8901ca6bb1d3c2e485950bd63a9c438887310fa1cec39c8e251c1620c43c5877b0ef210c43628625079a4c3e987871ca68b15d427e43939e0a057419a870d07254c8e3a792049f533ea430e52e98e7a4dca02ac05504a9498615382e8a4b717242ca9367229d40863a990210ef14966a0c88709cd7) (q (ReplayFast.packedGroup 6 0x63c47a841b125a041426081ed12a2002c17e8965180a451473d8f611b7a23443ce858b128e1d344ba84690d9a1f0a17ec0190c2a0ae448880130c1e106c12c892d088e472c0f680290a86321463d82fd05e230e40988c8e8a8715144b68dbd0a861da4835897527222342005c10506ee24d40c788f50032185415c80130c1e106c12c892d098223b422389510886002c00e8545260a42dc27389590bb625942a1851320d6251c4688187215a05a447f82451895150e3778c7719060bc4645418f91da063c468819309820414221800b088e00740ed860712ca150c73d85db26223d842c584e712b2061c4a380b502d235aca488c510fc2120c83146478b96210c3234607831e23442e586071087042c4388e188c0f063c468864712a1063e4a88105098245144b291bf128e144c221800b0c1e181c009818f11fe19d4a688545047a0954653418f92a20414260914512ca46fc4a38513031e151499588ed235e02d40ed91ad12b11306260894d020a0ddc49a8951108625942d08bd7128e14344a088f50346106c20f91fc928304144a88377126a252400c8013040604342a68c36908723b44a88377126a253442188f503b625441bb8935020a2534260884311ea171c4a084a91ae5252607080f3289e23d2260c951129a04141bb893511a213044b2850f11da37b4438810b0c8e23d4421c41b125a107c75089748c8f064c0ed90508beb0f1c72b44c191da13043d4893e898325342ea88d1088611142a68f3112b216440b485f50a1a251c2cf9399093a23fc02c83d103721f5c3ef866703ee1304a4e45f591a23cc44ac8169001600740c3854d18a1041608285f511922344476800b0032004c46f9065129a035c4a3808f017a01ac5da45f59192254407580190026041c1bb89350bea23d44a8864706ee24d42fa88f5083624b44b288ed020a23444a888c90a2e37b443e88311086453c49f48438c2a183c3cf86da8c8f30ec20f88428beb232408288d112ca254428b80e9032623b40ed8f9d1bd904161bb893512a217d408288f512ca23b42e588c90a2e03a440988c911da191c0ce892d083a210e36689748c8f172c0ed851701d2440c7f18646820b23242fa88f500260064082895101d21854307884312ea1b6c85c48438b42110c30c84450c0e1e644a488ed12da508c49681db0bae25643968d3d186a30f43f585530fbe07ea2fac377126a00640098107289d0dde1bb87a506ee254447685f50f5225922fac96d0bae07843a9884311a241ac8e091af129a17d42f651c192da210c468906b12da25648e0904e908707844218e8912b221cc3ef8ee4a0d7145c28988c917ae251a421c1e10ea61654835894d0bbe210a8e0c8730fbe382c78284431eba154c64c4ee58b963b92421ce89108621ca8d9c15d0e1a2472421c5d70886111c3ef8e0b03fa210c3bd50b78886111c2ef91c0a0d707843a985fca0cb110c00584450026167c9cc8547299933ce0d18ec2992321f446ec8311c9514ee2d1894886ef237449f89510a76259447681e106ee25642218cf31192145c8d680b5017a02ec4a689110a7a3242679cbd711a2202e8328f4c8a77254446e853b11a223b40f08bd70f46237c464896d129a1d4c835453b8f4624fc46e895106ee25644b688ed0b9e1d4c221844703c23d343ee87e7104a22d4254894d0bb614ec85b84e486ef110c1bb89650ac632dc0ae870d101625b4476891d8bae3d743f388b51c85202e67987a328450dde2cd91b311da07841bb896d235e1d4c779894c86ef110c47685cb0c2a186430786070bc23cac2b38565123a05743868e530fba1f843ef8e25101621cc1bb892d299e25d42f594998eb248a62b88788a36723442cd8443001600748d9815d245217844bb8564a45316544b685c925a63d0447651b38b36110c2b3856b11da170c2f0870d1d1248a44b64cf38886002c00e8563196e25de394818491bb254446e894711da531c4bb854d0886253460286e9193232742408c9a92ef531c3ce87a312ee12a48d981b512da526467951b38f46153422188d1284646cc4ac4cf38baa33cc46889590896391aa63c79d11be07844a688c912ea1d6483548df8886002c2238019298d23764a3893f12a225942c9851311ba12a42e3924510e621f43ef883111da07847298f2502ba5354464897529a624b446f842111e953563ac85fca9a7185430c860f0c0e10c4a2183c5078e247447f91e511a1237e0f38d7291bb254449f896511ba144c2c985ef10fa20c472588c891bb144c46e894d0c2a0fd400c82bd0886063c2a294d129aa2c3a46ec61507ea006415e84430ea6172487788730fbe382c3bd869529a6237c2a294d111ba53561548cf8a9a7110c83f80b5260a253290ac81d242953462a280d1192146be2ef91aea99f11142ce8948a99b023424e54cb8a7a1adca3954c98ac6429c65b54c78bb6150427294c709cd4e6622184450b3e151c9cc54c78d6e0352334c58d0cd130be17f8c2ea85f164c28987e886d70daca1754c5a00a3ce27f8cff1206152fe2899072a97b1c5c708506b895217548358f2492ef1d643a989769de7143c77988711efd41563b19054a53b164494e543d8b3a159a82ac1ed20a9508e2ec91ae9d7f167475f51b5a97a319a4a0c50b236a2502876c1db21da40c2a10c07f0295506e2f08564a447) (ReplayFast.packedGroup 6 0x418c6364c8f8b3a5332636c029190a31b46474c8580523212636c2c118d948de07e9236a007400ca2554cf856a4744057c0af04214dd63ac82a926ea3ca2a66c5e11c6e3304a0d456599821592a63c6570c9a0972887c015000e035255fc517157d3dde002910e85773ddc15d51258c7e40da7c2c02f0471325e21c82a498e30c240918117023922363008f84870f0e1c892425f84be2234638425fa98e325c12f8c6aa98f098c632c26d18c952f665d826304de2f22a4ec06913a1526e0c9859517ed522e0e881a123c548ce0ae9232a4e706040e64d618fa62b8a3fed48124e635843fe8007228149cea409457113e18149398e7c9a9b1cf43a7819d1a993656a408d951cfa3714a3f4d959b2a520664a8c9306c60d9c1b28ca318ce455c6274d618ffa48e4a3f40ff81fe3582a3fcc9518ce0dbc62753a98bc64ea29a6c8b30fca07da6cad47f0ffa3654003934ca8ff00e49338605047d515603d81cca75f06949d7542381d63e5a443c625110d19e67c787390e761d3c2eb81db1be222dca4094830fd6382c41f87670cf2189416884bf110d224e449869e8fa71f4c53f4f7f9d461f1ca2147d3959a1f4c56e4e5f9d76511a3e9cac90b92079c0ce8a3518be397c825815d0fd6042c56d87df1c1621c40fe85c90ea63c142f58f7f0ef61c342c584c31cca2b523dec69f0f7a1f4a94dc6bb0fd63aeca2383351c16175c6ec815d1bc64a6c7214f718b463dc2804c6b729a203442a28cc305d61ee40589008a713140428186c301c24e243c74ecd833a3b32a0cc33126410c6605d83189fe71e5c21347518ea23fcc3bd4fc790e63c6a423c0bd0fca211c7e38f24a82b10cc413882f27cb389472d93caa7c33c7421753b79696294c5a293b38b964e967a08d42a73b2d2c6a18b44a7332d946a18b5e981f0ae482082b703e21702606cc0f18194e069c092fc9df73bec576538187a20f144fb52918bc24a429b7c3e728fd4d860f38e8508613e2e2eb8f8a996f32dc6e58dc2a6a305cc78b8d6921214d361c09238977b4d3408d812317794d365e59317823230c297ec9e115a20f1c56452f98262435a965c34f0e1532962ef8f6e98273294609504d8b7616dc82685f0a54b1cac2b4527b8b16372484bd0970b1a164450c52618fba47c62b9948aa3970ff48e0c0b524c146fe1e083370597091416551b98d6e03442754dd783c2375c9ca4fb58fba3c5a502c17302ce28127b6c0051f6914266aa8f6c802711140058d7100261b5c28451b19536407c5af4633a74a17a20b7c16f14b918c631986310ac94686085916990e24ffa862c3c316993b6e2e590c50fbe3b6c5b4514f821640fa62ec73128be317288cc5cb223144de71691028123001c048512b834e5052881c5cb1d1913be21683ed1a8232520a6c14d004a13bc8de50e59eba41c4a2350b99d82073a85bc65308f541ae1e583cd13c141962ce8dc8a0c7029466950518b9617ac441c59317151f1e40e88268c5346e47c740e58eb203162188e17203a20ba061c09b0f8e030c06280e502c61eda013c6291106009a822c75303c24be41fe4d49872e1e0c8cd435f87520d7a2fbc00505790abe14e825d157908a611485f7055d14862268d490a4140262ef84ea9fe31f448ab85649fdb08dc1c74fe387a22b1200ccb65156648345bc4013802600640814eb98b1e3ae27cec15d21213e4e1d683af0b1138b671693949a2f02ac081439f886a37743c543719a2e0e7c629837118b9102e00780150205102620584089b6f1d0c6db435787620d5a407c0a1101d204e2e588129d6314747c9488b8bc6222a4a3c58d128d1d9e2eb8e9e8d9f1d9c3674291877e0a4273dc591293920162cc88048cd3171c3344dff825e49ea6fec591270137b625994549b4f00bc9f24cad8ed632b214ac02f052935ce171912a9ae346c400549439286002a6b5cda70c1637026a9c5e326c134268d892ca99db479c98b488b9286222a672c6ef23e1337e01e93b6999b177c97e40678b22019a200c19d0801330e068934c997b178c9d94cb58b9e4112657c08921c932b63a193509953176495246ad8bc21ab2653c78f1d6252aa5fbc5cb1fe104a628e812897e702f42e987df1c163c940fb85b102ba379a5f7c1db25e52fa60f385c926dd1ed6015901486a71dac1a9445b80720e1411c4271999a09bc657426b8bbe116a132c26504d6354c13f827d17d109ae1328be519be0a04676426584ca09ac133826917ed09ae1328bef04de3422132c26504da09ac5f9425d84e2097465e826504da330a138cca70f6a09c413c8ce4994f32bc656827f1969097612e8263226d329665484c51949322e6398c8905f23282641c5cb234131ee0ae8f3e98ef16347034c51831a007c0d288969897174405c817103f130f611583e7053530ee1f394769873172c8044c358b96076c602c4a90a1e35ca5dac51312a3172c07991a0929b0e2464a49498aca0e2c2b3494782d237f2471c5e120a9212e1f48fec83eb3fe442588410baa12a4225949b11c607d4264494183b60822488c5cf297923fe74c88dd11852346a0c93e09087143c2e385710aea17a443b8dfe8c2b021c6b846078b8e45a22a1c8c11cb650d2260c0f30d9a440ca0844438b26411a1bbc15d27390bf618694b4831f0f1c837410582d2424a005c4c1020a110ca688377126a))))) (q (q (q (ReplayFast.packedGroup 6 0x3448bf900905d602147f8915102894c063cb91568317455c5a2818b0f2e2ddc557929b1749062e5bb818b155d4bce3ef92a19052392a018c14b028e00c48a886f8a4f71e7c93d46178c2e007a93dc0a9142e455c0d18ba7082a47ae3d28b450eb2172c6fb8ba5165652248238f5d07ca475e2c58f46a2af2e9c79b8aaea2771ee417451178e7a4dd2642c2a91909437640e8ea2a19f01ac66b507b83c24bca802d30b07213c564388873103a1f7c678ce0b008129ae3ac87531751285e53580a919e23c5450b8e8910e2042c04b8421155d3d2e312875303c25124a2383fd237a0ab483d4a178732172c2f390970bd621c4439881d0fbe382c3cb8041142d3c5650a8d199d1207845bb8e87174d33c650a8e8910e2042c04b8415155d2c4e19a944694d729ac5a28f15142929eea2487c7277929ae05485cb0bce425c2f588711c4a1e7c5a28f39174d02a65348b5f14d62e4489d80a914f52b063518d1894f729ec20d8aae94f729ec5608797155e07b44458b1313822d142e58ba717321cf47d8851720092c4e3b181ed232a068c2f186b31ab2250c8fc85451aaa38d4a27801f1d8205f406781cd19e2052c1be84af06523704a6b4a7b94f62b06557841f1ea529ee5bb87970ec6178c53d89c1168a2abc5958ba703da0efc39e918f1daa2e62545c5cb15162b6a53dca7b065e151499580d116122a461868c8894f70fac53d81ed1aaa09445608b45222e2b6a545c245078a2c4c9ec4a7b8b962a445458a7b077e510c1228b13904e20bc75b8e5b1dea17aa560cb1315820f1488a40a9a27629ac0548b908317514c59540a99e9602a420e90dc81532ddc0c583db083a069c2f186b31ab2172c5d38e6b0152433c9de8b08a19f4dfc86740a992aa250c4e08fcf0b4e21c45cc93ff27e2222c2c58b8301523572867ccc329a2455c30a87b88317069c3cb86b30406172c5958ba71cd6392c2198f1308622704184830d15b60ef42a28b09010a330ca6880d126ca3a5c3dc82eb015619cc0c586149e97475c5bb8f4b168a076c2e58e850d76042c43893ff0b2652d45c18dd91e7a0c340ae8adb219e2c227a5c797168a172c5d3873d074641242c986c30d9a3d2a8ebcb771656514c5a251c5862252d27b8cf71169145fea688da5198544ee208913b155d437686e8ba6a2773c443d290dda7f22e92851c7df1c1607f43bd80b5247541ae2088aae9fe314f49504f978f72330a7b8d3f9168d3d2e5c1852717313d26069934e94d729a45358b5e9d5f21cc9ff4a6b94d6106c50a8ed1155d399e085902694d7399c50a8eaf168a3c54535925b14b93c9e0648f269e2b17d45bb4eaf968a28547578f118f3e2e9a757c595208e2e92733c7a514d228545a28797174e24345bb4c0b8b2a10c460592049b93079c3ac91ea863321f43e78318981716a49b34835877e395421885730ae220d44134715810e3dc2388c4b30a0905366a5867880830784a2385d71e0a3d7483f8f15029900860c9874f28061c4438a83cd104e20a44158e171bc2042c9f68e0b1ce215c439d81e303ca4f2474f8c0b1e2219dc02080211ec533a670e83c71e912f9618e83d100d210cc70b882b0af215c47a54a0587ca21e248fc9cf123d0ee61318be4876f0edc1dc88a0939f1f444a4492188d203cc7cb491fa0ba3fc491c9376922b16840d181ce9227176c76a490d9d1221f441888711d6e0f1c0ca873d283a10d417c93b4920f42a41728abc920b1b5475748f9806a50ea46dc26319d105be502816f139d232e28c913a828703f429c8e9b02861b9ca76472fa0d63f8a0a1ce9b0dae050c07e8c1b0a723c3c86e88cb0b0a06bca6a85b50b7616f48ca84250f4a0614304861b0e5e086c110927b06ea24544898921208e247a465c53901fa306c86e8e9b0dae050c78782110b7a061473394d50afa160c10885b92392186c10d821d11f20cbc4658c7d0f4a37241ee917e91970cbc10f821b082a1eac36f90a318da232c4828907121a446446d48f98022024c0a4833118fa0fcc8e2414381fa306c29c8f0f0346513c74d82110b7a53542be814321ba0884304861b23ae087410d83310f4a212c0a49301038e1b8c397825d06d623e2980c1a3087207428ebc5390b7a53540a1857d21a2354436b8c7d23ce4c04a7791d7027253c485187aaa9e31eac36f8c6d101a236aa77c5390dce05220a1c07b2266050c8838ef0a9db05240158146a9d7306c197807d0291298e53185eaa82f434425694dea3af1b9c0a34e9b81fa14e42828e9b0b7a505a86ec0fd003e43748eb90d09fc727ac7f18b1ca9d316e420654e78b3a4636858937c8397463466741c583960712149c605052553961f48feea9c745c48b58140a9c335cc1f19094a9bf000c00680dca9bb15f42bf865a99ff33fc17d8c42a9af1d8c2064c1b888e306a8c6ccf90582343267bcc6719b732041608c88888b1114223850100152c1605294d68e4314046c890410a051c1e3b1834d0e421c1c3854afb8b9a3ae257accc919ee0b046824287850e2c1457d851915e9308e66d82c119c1306e22294d500152fde00b918c977714645fb4bb7976e09a41338bba976f2edc1408c1a98332ee460c826f1845536e2dd913f1e85536600a800701b9535e01580dc85ef0bdc66d54d58a72140aa69c54b1e05070e0e481c2a99b003c001818ca0c7) (ReplayFast.packedGroup 6 0x123a73ad02f26cd39368178b618aa2425c5b0841d02d2154484b8e4d21164b6473a502f8aa2425c21685d1083e10843e08a19140217ac72a887110e621f41de9381103a1f7c705883112ba4ef405a902f04560e4c8558a1ca6ff1e5c50e506f96ca43945d54d9f8f2e2eaa3e0c1690aa2367c0ca83c70f81367e9db8b3496c34ff42e88ab315362d842f547c1a0de1f0219fcd9f067d4dd650e8ed1156d39362a88d43273a28647268ab2a6cf154484b936702d2422c96c828f20de2aca9b3ca1913b211cc4fb52d9878e4ae65a58ed1152937ce2e88eab1be639ea951c16913d5498641a89eaa49f313c64c8553194548b6269814a8f831f045b251eb8ba207dc4ae8169140140be77d8e331619403e6378c8d04de2f2a057cd5122a202ba26cd4bd18e5133626684d90b81399e00781a1205d3836252900e827b191409e4013888e004a165c3350595224670692d28db31b64792476983b63c5c93088908db3399c3ee46bd8866209c8ab88288d57498c63744d78ed216140d2801f1b5e0ac425880cb0b82103417680b3069a1aac35e84d70212187436c8500a2af20743ef90f39c160e4a865c39d05e20fda849c7df1d76382c5a4506b8b7208427b8c13f09d13c460ce87f09cbf10dc7c588289acf1f4c56f4d198fa62a0266fc17321952ea61e392a321252e6e07e93ac892b03f424a418f832a063a5c3d15b252e1faa5b0cd671e991f661e387d921252d2611583929617366c92746a186924ad43508d58942b40cc080801e92132c2c50a8aaf12123b443ce8ba28727511c1c98f5c921328544848b0b155e42d43f988c312a6255c5d38b490cf22d1a585cb0b121228545b08ba3083617d45a24b6196c22d1c991841b16892d8e2a093b8961724243498a1516be2c2c5d18d190f2e2e8c5d2925b08422d12585cb0b16c31e745d34b478f462e92585c7a30eb207845d285d72646337c58589c1062a341c98f86cd016a02f45cc8b910a6a176c35b8f6e9617175c3ac81e11e1e2e643669143161622ec45f8b830fbe3aec705884d1eba21bc782877b1ff22d1a095c51502552d1e0af8f4a96173d849808b90960702d494a4aeb83264802558c0eb29552a8e8f3857d25720f8404281a71c6a4c4c0bb922d003e0ec402bc0f900ad2a660f0931e92bb07840fe49098d262dda3dec5d5017a4bcc0fe46938f7a29a2259c4b30d251ef63de906b12111ef63d287bd172224245b08a991382103c0ed84111e3621c4085879f12ba2ac47378b44953324245c387bd17222d842078411089e1e7c55185930a321fa47b84a6b8b46021c95e495d8d762d1a4adc08b0c9d248e87982e692174b640a4490996be1e945b08b63170e2a643cf81a30f7a2e4472f89c10662242c1f28908921729ac4918ba69213068c72f89c1066229ac2ea8ba7288a242c79c88bb0fbe3aec705890915d625744ad4aeb83c2511c1fe8335054e2baa4adc95b20322e6a575c1e11e0a1dec3868695247524260f08908924b05f4a2a4923a88a242c6fb8b2a9217248c4929019168124265358b0b288a2bac88b89091606242c80c4aeb968e208c5754b0b9752208c5854e5f817a3c6c8f5887327a62ea25b1c41515312d863d48ba296bb397c45d4a998f4a3c4454c8b610f522d725b0cb610f3e4fe45b14f118f523c443c39157174533b61158cec970f1ea45c34b3b821642d2551cb3b15454d3e0ed9336a617000ca4953018952450c41f88ba970f29a43d28b86825302f4094527b9ce217ca5c3ca15174a2e8c2ca8b870f3e2d148238ba6970f2e1c20d8b49a4f62852558cab10d762d2293dcaaf1da22e8a857ce0b0fbe4c342d890ae970f2e1c3d28ba4970f29a45af8ba30f7a28543a981e11722174c74488730fbe382c83f877b097e20fa5c2c6d71d352cee5c38b851eb62cea3dec7a90f7948ee1c882eb02ba4d0a8ccc3fd05ea1e2a3e5c1f70f9604b2842c43b19113216153923a942f1a5484247bd89721ef45d146338b921d4c31947bd815229a2174c6952381062e3e383fa81530ba450b818b24f602a45c887bd08423d4c35981a307ea533c6428b088f7b0ba41cc8a17036a02a41fa8b91006227043de91990f2e392c4138829103a1f7c70580411749472e09085eca33302a43de8b9107ea00c44e085cb1c96209c4178e251cb617aca4c8ba6a2ef145c2f64ff19fe21f7c678cebb19e13fc643988bb279539ce11a90aa95171e5465042e9815249ec0f082e91516337c5bb431b81760c6c98f4a8b815249ec5c882e9168a0fd435b87bd174a1d4c0188a8b138105d63128174951720d459581e10b962a2c7258315064608ac413931f103a472a018c6b70a8a0ca4a6880d100620baa3ded27b16ed05d61fe83fb0cf61ef40ba42e98f2e0fd4212418b972202a450b927b03160ba266fcb0914f62e9231ec3db19be0e5c31e919885d307842e58b7716122abc74293bc8317062c1fa930126160ba44e08b77155e1fde0f085cb1d0a10cc2fb81fd0242044c64145f78fba1f7c08588731ce50ba65bb8aaf01a20ca42a286b703c2172c1fa8e8508660ba4043814505d645447f8924c85d3534419486b701a21ee417483db07ea17dc926808505360a943fb817d22ed49361888ada8bef49342fb8ffaa2770ca4761803122754c2e398930b1382328ca2f8ee3155d4c2e35b85450652)) (q (ReplayFast.packedGroup 6 0x1f6200cc79d0f2e0062357c1730ba215446a18f412361065e72987dd1d6e207486540198032065c5a486af1dc62dfa357c421032e2d2400c8b870d5e0efc719817317561c5c18a8e5e8d5f065c5a480190ba22c2c597465f8e2e3e2a0cbc197003210845bf865f203e30d43b4465f832e00642108b7f0d5e10742e88b2f16622c5c6a1865f10e11abe35e81db203e1abc78b46bd83b60064597915d164d065e5c78019032e107c2a88b870d7a00c466583bd1c664444597817320dd332e2a88cf3192a332c1df8c991646112c58f46bda2ae1af45d54c358e2e2eaa5c7c01916fe076c5c391a720962cba5c3d0bb162a38845a54b7f951a2acc66f8ab6969300644d089c319be271231ecee3153500663ce8018804f32446a14019804e18f42e88019161716346714019883a10b421080188317062c21947c1a122155c3e08b888c7b1e5c31e47c18892168c043853311451ebe36b8ee68ee7456c5ce463da6de065c013841d07b6069c2e887c10c7a2d240ed87730f5e1f742fb8bab1726197c81684a917391ebe0cb8027034e10741ed81db0ee60e640da85d103fa07ec0ae81630c2a2dfc5858bab172a2e2c2c685eb26c250e418886690a3221c46cd87af19052c2e0ed85d10ea62c2c32f8827115610cc3bd84bf107e41143f582f3207d197e085902d0cbe40fa585c75303b6065c0da85d1172616342f59361284e2fa41888b0b10e12dfe0ed85d116fe2e1c5d58c35173d2e1e3a98b870b1a17ac4388873205a382c9674b87970e2e725bfcb9316fe2ed45c747738ba215445b2939916d22d6443987df1082382c0fe81fb02ba18545ab86690a32112c96684bf0ee620fa5a4c5d115662adc54d8aa70b1a17ac3a981e125a11f069b78197004e0f6c20e85d1138627144c789ab0b1a17ac2fb887110e62fa440e8e0b1ca22d24726463d832e009c20e85d10aa24e740ed93ad0c7a1f743e0810b277603844a0463d8a8a0f6c0d385d10aa207f40fd80b502ba4cac0e6807b0c7a1adc89d94d08c7b0f6c31e47c18bee1abe3e08b9c8c7b18f498286af047a466a9d6c1db273221c4085894122b603849dd8b5aa73b065c013841d07b6069c2e8855115662adc54d858d0bd607843a9887110e620743ef8e0b03fa07ec3bd80b502ba1a5430a93050f720e4a9b7c421004d49be54a8ee3134d46b606d8c10a1e7168463a4f4b82c63d2a676c3c51bc531d61f38cec987b1f7c75d90f2804f1e74013432188962a920fcc3e704560c840428c3d0c9e093435482ef05ce02d415981f9256a49ba013c361004e31d48d685d11e224dbc2c685eb10e221f408588310d76392c4c74c758ba215445a5939d152a1634438887302161f7ca1c8e33062231d29b7d1ad004e065c2e885511e2216342f5887110fa042c41886bb1e7a29fc1f3822b19862a9c45c8aa51f2a480c3344f118ba2154455981db0d7637646f18f110fd605741de83c506121f7c56e81fd045602d49aac2ef2156466a8d6c027205f174473a858d0bd621c40858aff061a50e273acb4b15662c340ed830d1e2136865598b0d1386076c18d4c75832e06d42e881db200e1aec818894103fa058c0b8892b124e0f540cd8da098df2a6c55b875312ba0b443bd4aff95da1aec5424aef8a3a02f48d640278f2e2bbc2c685d10bd621f441888730fbe009c0cb8b4d083e2da472a8e531c963cf41de815d138a3fbc5714aef804e367a35ec58d0ba217ac43987df032e10b4a1c8e331c9a0ef435e88571ca605747f7935490af0c3457746bd861a2c3a33dc0bb15fd19764d383c5132d154e32e830d1619017630086712431009e20f8361032e17442a89157057e154c2198827105220ac417881d0fbe382c3fd8e5b1a864e749cc896312be2a640f0875325ca511c1fe8e530ef61c4c19c867b055605c442b8e75017a1af456e83c5004e1a7c142888f00ba1eb235ec3e704561af242bc41f0aa610cc41487df0ba215444178e5b2732394c0ae939d153202d46a19157032e479456e82450652538c6374553883e455c0cb865d1c660ef42a983151ca208ac81745539c6616342e885eb10e2207443987df1c160c441de8309032e1544679885703c21d4c1fe895d1ca6390c1c982f1016a154c11587b929c631d242bc55116ae2b348f2803102ba3e545ac465d861215444b0896506220c5456e89c300620f9c042822b19e640645c982a5039a2e245ce865d02ba11a42868856a2af065c2a891570866209c417881d1cb6350c9cc8b0d25b31d4ca2551578346533c3ca8c8105ea3282817c5d1138626ac2c685eb10e2455c4394e7593861634a1c4e51862a0c444cb4e4d862a0c344cc4dd582fa4dba671c315287131366718e511e2d2d860b485d11e9a07ec0ed8a9a832f1e740cb448f8a523dba0cbc197091e28644f58cdf26fd1f066ea915a891f2d842108551032e0624216941f07da123c4f5817318991ebe179881d07ed123e216819707da507c2a8818902d231320cbc551212e17440cb83090f5e2d840cb83090aa2425c2e88421091e1ebea1c8a18891f107c3e0419786c240bc7268e750732233446789d91432154484b85d10bd621c4439887510fa042c3ef883d1062107450087f71caa382481f8e5312ba10cc4be81970336038404d8171016a1ebc0a081471032016428585390a960f545098a0d04fe) (q (ReplayFast.packedGroup 6 0xd143b48e8b86220c3453f878f15092a8e013818f03b2456479d841b1a8621cc3ef858d0ba224c449a94390612215c1888acd154608ac8f580b5215539ce72589aa8ed31da470f4da195364fe45b4476783b6078454d471183b625844b2894122b603845ce8539120a1874368871083b307644e1802706c2063c1cc876703162d923b3c1d913861d9c7718ab28ecf106c0c741d9804e076455981db0ece2d943ac91bb1e8a3aec1fe82f50f160bcc4608de5207d1d9e0c7802703b22acc9fe8a1907b6069c0ed85d1068a47e43b394a123b210cc72e815d0d861b3441480e10c2a0e445ce866717121c3482d8eb917251d9e4b0896506120c441868add161a08ac95780750e1a47ec6f890ab1755154e8a1878b173a07e63618e9a83b3009c0c7841b16ca1d640f085d103b210cc83c88270d861b344128767173907660138b650eb207842a98a191e9a1f7440e8e252331063e0ec818f1a8621f441881f91c96269a0fcc1d9031e009c6a188730fbe21c4712858d0ba2154470e94391c6616c477f8309077a07f40ae80b51c9a3944115935483b3063c0138d4310e238942c681d91b42475479c81f9153536860ec818f004e350c438858d0ba22a5470f8d5f05f650e20fcc1d9031e009c6a188730fbe21c4712858d0ba247548238e1d1c664d9c47a88f1156e16c477f83c502ba29fc817822b0e0e07e20ecc1d91817006456bc42d084907660c78d4310e6199c2c685d10aa20764a1c8e3306220c341de8ac915da08ac66188b9167e2cf43fcce8b0cd107660c780271a8621cc3ef88711c4a16342e8904718163874a1c8e330b623bfc1de83c503fa057405a81d9034647e482481cd1fde38d400588fd1d810766184842d143a4e0418692951df5063e0c789c3004e2d2c39e81d9205a2d920ecc18f1386009c5a585d103b22eac3fc8f111b411fe60f6873d0ba20c543bb87d7173a02f44458b9283b323fc01341058ff204120c7c02716961cf42e886bd143207640c78b650eb23ce470b88bb077a0f143ef8add265a07ea0c7c02716961af450c818f17561cf456b8f111ce92b5e4b08965209239cc5ce8b0d061a1dda0ecc73d12c225940ec85b103b6078470b8ab316ca0f140d18d5523f22b7471a94b6831f009c35e8a1912c225942e88e991eb6054473688bb15662b741de87df03463fbc9898e352971009e00c8bad031e009c4e3418f80322b5c5b5818f1dca2eb2851c44b17193b960f083990b1a00644b9896f06c217446a1887110e621f408587df10623b940fe81fb143e05c40b190a3157240fc70493610136066ca3c9438a14700644b8897515462b94188843295af3cec0c78019175a106c55c8ad71e973b8c4e34ad78032106c55c81db068a16342e885511a863b444388873143e042c3ef81a707b6401c0ae915b071a18541c88ba128721ee45c6870d06220c34579866915ad3cee00c931a9e330c445724ec78b464b120c7c019031e271c0138bac9ce747e419481ed034638d46aa91fb1ce6007a0c7c019169e2eb40c78b6b00321fe450f85d11a8638cc43983bd078a1f7c572932d1ca5063e00c8b4f175a063c50f8d4323f200644b8897510e221f408588310d762ae40f681a31c6a355400f8f3d26262b920c7c019031e2eb272fc17d046a0e32710c5191e3137ce04292be98f333b455e485f862222da403c2d318211eee0f08ebb2556428a1a0c39903170c543ac81e10ba240b4725818b20f24c7c39c882710521b1436680bd016e20943ef87bb1ca620240b18340833f10cc25f882883331f7c071414f834640cca30801e81c73ce470888bb0e1a3aec785409f848a0f1439e836107ea3cf441388291d6e38943ef887f073a38740cc819f066a16c42d6874d0eaa312c0a788070f6e103407180b7054e027a3ebd31f1cbe10ca3eac73d1f611dde7638fb0887f1c343bb42158a3601b489341518e9e3882082c59118f2065408283c70e7a37cc3ea87d71ce2217c21f862b1d6e3894333941d042a05441d047b39e76394a3d8c3d11dd51d9e29c80fd094e141225fc1e10e9e17443ef8ebb1c1620fc83f8f5d1c861d9c25f8f4a8af71b34683446d8f621ecc0cf846d0af53e1e3668f871f61424e18a94148ab317442ac506f9e2e1f7408582091d2a14a2824c0fd289d40b67258ddd1e5134063ac8d00a00b05cc9d24f87a68a1e2a785c1e10eb23c2c7294f418e7a412202ac0550775192606884ec82a319240a845598866209c4148e250fbe199c77f92290ab1062e0f0875903153c2e0ae90049bfb069403981d498170f1c6054d0199963d32671d2f31e99218e6f8945d19c62212401c3bd212514a60b994a084ab14a4256914904aa11d432a87348f1f08ac4578f0b071919f6294873480ab162432b8054851b096c14683d51a010d0e2e88dfc82a31bf42c885d121421c643ab889d0f1e200c33e834302a2218a745d203212139fe85284330636397e41385b11d15389e1158e0b0fbe3e2c77f81f70e1a1dec05a88af0d2a100c1764dfd8efa3e1c6fe465f82e6197a710c3c51c2937ae7138d429b37450c94b88ba99c747340b18d9a99971f743ef881d1c4a20a473f4c4d843a086c14d4c358ba21c5ca029066971f076c2c88c4c970f37ac8484b499eb21562585c1730fb104162c881048fb30efc974476985f6357a35ec1690b22) (ReplayFast.packedGroup 6 0x37c44e247699eb61e8c4e2419f816e076c01385a10ba245142a687a30f7a067c3b48de902ba52840fd87dd0fab042c97393ec8ed32b2442f8b4c833f378c7ad83c515c5054601382050b420d8405b8769131e068c3ea89ab0f464bac4e289bd0fce265c7288151033d1f9e01385a10ba20f9ca3781d1137605748488d691ca51f5610280270ed2263c0d185a1016e174420d89a70f462714a058e6d1d32394472683bd11763d1c7134769803210b43b48427004e45142d08019085a3c3c0d186bd001615342f885b9042210941ed915519e621e409a8945076e086c4a788fd129614344444769804e45142d080b70ed22a9c2a687a3156e1ef453f815106222a5421983db034e37a44148ec302ba199c8488aa48f7b31d4042832f26264cac44d81488ed347e401385a1016e106ca2780f90d7a1e8c0fc89691252054447e41f9834638d4787800b03f11af61f380851fc9081605b85d1040a076c9fe86bd14021d649298f45239a209c3ee8311061a0cd421881fb13c227941de815d1b111af605b93fd004e15240ed874f28ba37c445b8393077a1c34188830d068a278445789e48a931e8c50e439393ee427c7664205816e009c2e8820513b225f478787a314262874366874f1a0e1e2c1848311061a22ec46189e113ca1f7c75d8e0b106208ac3bc8e9f08621c3434a83bd0726280492e88ae840b02dc102898f0a9226ac0f08d008a9302dc1b081050836269a262ce511c9a08a61ec92ae840b0d8405b8229040a2a6c3b38b610eb2332a102c0270a9a02dc78787a3098a2da41028b9e898b02dc3a784bf105222ec21991430f160bd45ad81e11e9a41c41fe44bf820a17443ef86671c1612fc8f58e7b1d3e02d42248695098a13a45ac4229804e08a42a486af8f462ada2a4c5d10b2208a405b8361020a2a541a286bd0e9e10dc3c485490af21f843ef8e7110b220a475586af08651af645d88c30cce20c421984310d5f0ef4745454982d217440fd81dd03ee164405b8b490e261c34387874f06c2041454a88f311de1e243c585790e761b14433868510a620248de854914fe0f441888f228a930d14013854d0bce0f6419792af150a0c3405f85231a0510de1a286cd2286341c45d83110cce29fc1ec8e8a845302dc1b0810502d2009c2e88f0f0f46106c5a18b4d0d9a1d3c683878b06220c3445d88c315922bb44188431077a389a102c7591e9a3a3c8a14105a646041209bc085065e32bc85686731c1902de00c80b715723d2c00c80b71572076c09b8b331e2e1f7c41487dd0216469c5a793fd143e009c8a2945b172e2b949a883cb171a10dc2a480870f460c240a48bb101c23d5c2b98204826f006405b8ab91e96009c00c80b715724ff450f85a103b617448a28b97026e2d3c8aa8de9010e05745c38b8c826f00642e88dd91bc605741de83c51fde2b9205bc019004e174405b817304522dac72987e7116a32d409b42298032009c05b841b169e510c414865f026f1e8c5d840b7804e006405b8b6b03c204dc4e38229143e168497587bd172d08a600c8137138e02dc6718b6a826f006405b8b6b03c22ccc4b88975004e17447878ba10452287c2d0914510f22e5c1de84a90862209c41488250fbe1d4c77f8bb102ba177448a81370be108a600c85d10b223d3472387df089220a421993bd06222c4457294d1215a428c5cb40b780322ccc01385d107ea1abc4e383150d7a287c0d185a1289e106c0708b4f0866209c414882b105a1ffc75b88490fbe1fec3e6876902ba05c40b1891503a201641de83e7024a2b9405b80bb048a0a141ce822906091da60fd81f70b5e02f45cb92e31ec22e84a478b8c8d7b006435789c7062a05a42c88ba915ed1abe0f6801912e225d4013841b169e1af450f91f90346355471a81f99d82007c0be8914804f1da45c780270d5e2e3c3ea8d43004e1da45bf887d106239cc3b487d5171e009c5bf8d4310e61f7c0b98eff10e238948a1878b03f22d6a013cb8f0faa009c3b49159162d2e3e3ea876916ca009c5978b7f8eb205cc2e88e530fba20740eb87df105238943c484310ae20d9ca0647d5804e1da400c85d1175a2ccc8028b6a8f833e6c0a147698f822e3c6a1887d106221cc3ef88711c4a1f542c680270ba23ae4a1c8e4b06120c441868769151a23d44788b7f14fe2a140b987630d6a38040fb8eff0e1a02d48a183530f0a0bac1778aab0b6a0acc117898f0a7244fc30e4b8f8faa1f0401380191666407c55c47d58f82163401385d1171e38cc6a1943910e221cc18a8e250fbe3b9420d87d520923beea3289a08fab1f540b98b0b1dfe450c5a147d5964e1f5458a4ee58f8238cc013842d083635025c7c01915ee00643e0802716660efc7194af788362d3a3e0c027003217445978bad02e630d45d58ee51566076c5c78f1714321f743f0810b10b2456c8139031173a270c2b987c10aae2bdc5c94ee5804e2cbc00c8bad1616106c5a54eb98b1a3a6c80f8b0b15293a6e58a91d515192a8e2dc85bf22f1076615982b10c3a007c3a4915e831f1c9c7f64075865201d411591fb2155009e01385d1031e07642c68d4310e621f4333883122b22a8c7398345287238cc7288e4d077a1e3a551c02703b245646a188710b1a174455194391d361da454d4e9b804e07645518e33077a17442c694391a8621cc3338871031e)))) (q (q (ReplayFast.packedGroup 6 0x5022444c0bd0a3a363243bcbe70151219643988638b2617aa42fc17f03a5214e2a291b8908b3a546af484383260f346f048378a1a219240dc17f04d508163a981e10b9608142184819a00e317c3ef85731d5d20262eb81db28ba37c433c83731d211f9e1e38de28f7b4d4c95047b38bae38423bec5d703c20c6c18a902d1c964b9483c931f0e761ce441486c5017a221c7c6471999223c6a37dc06907a206fa357c3150fad1a161df93fb0f66209c2d490dc8cff3dfc9ab94428cf73c6c7768be70b5e19de439815d0b62112470593330ef116be05e8f1b17ce21cc2d788411a7518ae386831525c9185e3868e648b6738c478d4559862a2a622a4cd771f5114a60758ef883f3143c0fc90c0897f172c3ac94891ca512d63ac84be828712d40a144c5a6e212da25fc167079a12de70b84310af215c477e444d8d9a45b48a144378d8648da200c9f320922d041eac6cd06ef210c77b434187a24a4a146c1670fb109be0d18e3503da1d8c8248d550b82185c25b42139e023bd2102c82910621f7c70585b3259e41fa0fcc8770bd9077e25d886083bb1d4c7794151862e42bc9af414d9ba246cc73140b7a0d617c2013c5a10a9a07e42db85f0803353447b08f96800302dc00c815100020c542944001816e00640008151004e174448b891b10a6520c45b8113029a250200cc1dd0002054405b80190aa210b439887e703be328ca34842516fe0d020efc00102a202dc20d818b161630d4102418b966223fc58a409f951a0f344ec4001804e1e8c00081df034e0f6c0138151013e02dc0c5831503b616840738fcf0f921f7498e8b95017a3b5c1bb812483bf10b400c809f040610a20c5c0b7013e076c00081b506c205442e8874f1eb6520ca2e8df1116e0c6c05e81130e260c744a083d50fd62064705883f108a4c0c74f409f83be027c013836102a2084c1cc87a3016e062c5b44213813e302a0efc001013e077c15f80b70e9e009c2d081510032174456b8de902ba0c542198d070ab2209c414870f1c4a1f7c7058f8f1ca607dc74f873b126624bc05e8677110d077e01385a102a2043c97584012359027e01381df013e0e643d18204813f009c0ef86af004e1e8c0138001289e038400c85a1034647f40f691f902a202dc5a6896712d625a439e809f15c651bc6ea8b8b142a2e7c3668ca708d216b4a0941df83be0afc0008151016e17443a7821307b60d1420d88ef11e60c542198d07104e20a436486c51c4a1f7c7058f8f1d3e1de439c870d110e2fac1c8425582ba07da109c1df02a202dc10988ff1529084e01380010b42054405b944f01c24bac18a940b0866322459f882d06461bd405e87cd22e22b2464e812504de31ca0efc00102a2043c05b80270ba239340ef8e7f040a17742d085f10dee32220efc151021e393401384331052382c3ef88271c4a0fd400081b506c202dc2e8874f28163e3c74f87791a0e1cdc2b8873b0e7219dc38986c303be0f6c1a2841b034e0eec47788f3086e2a143428aab017642bc40d88090a6a07dc55382130e6a057412a828d1fd5077e0138151021e393405b940b0b422bb485792eb167d06667128f8e80030d840a880b7004e174400081db0332077c500875924a646ec18d87dd107e27948f58f25094e02d450883938bb62d8a0efc361000206640a8810f016e009c2a481db0e9e37c445b83930e1a13120ccc0b703b605442e881691c46064c85a942b21da1fac3f687df0cce39c46258e7b19b218ac226883711321c6437d8739292d00060ee8000820b0c8c918400180020d840a880b7020a06640c58a0083330004082836102a202dc0cc818b016e1d3c0a88027062a10cc68388290d9a12fc29a8b5a8333164405b85d116d2259c4b581e10eb23d343be87dd0fc22074712885907fa0fec3c4878b0cfe1bf439d90a0820b0d8405b85d107321cf408281df1f1e280473688bb077a06620efca1d020a2d32000c00103bb1e8c013400186c2054405b80270ba219ec00081dd13b22adc0b485910e9e0c5421984371a0e20a455586c30fbe476c0fb80bd154d07761b0867b083600060a880b70ba227dc5a6892b124e05a42c883430e9e0c54389870f1a0e10cc36286c9104e20a44158e250fbe39c47c781fb0af2077c0ee8001037519ee0a880b7020a23fc50e4401817a19ea0a8c0b702a210044d08b0b16fe269c4d5841b131e076c837440182a2100401387a3016e1ef40ed802710be2cc47ad88b7162a0c44a2d8ac490bf02dc0138b0b186a3c5c5a687df28b620a47898ae290a71e8c59847bd804e1e8c3de8027228a02dc2e885510e62328ca318f0f10a62dfc9084853962e2c8c59381e10eb24c023dec0270f4602dc3de87e7951a30d455b47bd804e451405b8f0f08361ef45858c3516991ef65918b31164e2c543a78ceb1cda2c7c1de8cf28803054420085510ed30624627440182e64a8a0fcd1f9289e07b407c919503f1081655b841b1699067e19a840082a302dc01382050b4205440cf8769134e0f6c0d387e71ca23d14a5089ab02ba0d143de8ec503a51f9e1028151033e174401380b70ed2269c0d385a1036a096c6ea87bd13561d649298f4510c61f741848e4d138a2c0c4ae47bd840a05440cf8027016e076c3b489a71192231c8fc87bd23b2397436186cd01c226fc29a90da8f7b009c26287a30e1a) (ReplayFast.packedGroup 6 0x2d2c35d87eb0fbe07f405a8e0b033a0604a038ced1bc60c2456e83bd1cea08ac1cb843f05dd0ce60a8806100022e8c5578ba70152172c20e8b450d76042c413828590e212e453185ed1e36162c2c9850f13822e0c5cc808720fa3cf456d415180c210b40a88787020a05441428061000202a414682ab8e322702146c1b5083641242008ea117310a16030800117463cac216930902a30184000842d083e0542111c1a31c6a42e20efc99915f23c6c3134151974e041679587aa80eb0f140a8406183be018403a8a1913b2287c2e581db27f239ac81e8e3926ea28043ab8755020a27aca298433086220644fb83651926100c1d88c8102cb0bc46394105800224242f088cf119a1ca46ac86b50dbe1ba44f284331946328464e83170c421914330407580c201d40ef809f885a109a03ac06100ea0414768809e820b01d40308b2f15660f340ed81931bc1038e35a87631db101d61fa836100ea038c48680611da22a541a28001121204143b887291946324c37e833f0e350416071807500c23b4447788f300024d7455b40e380ea0184000890912c6257c55981db032640c43f587f30fbe230c33c8bab0bc21ca46ac86b30d6a2e4c9868b0c80eb01840ef8ab91da22eb2030c1df00c2286450f85cb00ea28040728759097e038c4f5836503ae208475d8e5b1176521a071c5cb14021d64a4484bf02ba03941de80011212038c2f087290ad2162c2f58871103a3c2a071c5cb14021d64a4480e5077a000450e80e31fe101d620d828500c228640ef8a1f0b9613bc00089090bc21ca420d8d5913ee1acc35a8a1113ca02fc18687d680c3077c1468061067212d472b83cd1d022c5a030c285051a077c00089090e5201840828e81051a0a14000890900c2088c49a89311d1221f441885950b96395ca1c8e730f620ef442b8acd125e05ec03a41059d1221f441888730fbe16542e58b6b1ca639543d893bd02ba0ef4572926d16210186142828d04460e640ef800112122eb45b2875900c20f4456e815f161a1ad411581051db1057e9de87c7289501860ef8bad0eb207844af896306c200044848431098a385c413882b02ba05940af85790ae21ce440e8e711b5606fc1fe83fb171201841559298896b2dac88c8b328673077c5d68b65096a2cba146c41b04450a160ef931a8447077c1118285122e17d47408b4e850b077c5d68b4b16ca1d649024223844610b4142828d1a82395a146c001121217843948d590d6a16542e585f528720c345764285800224242f081df175a2d2c14683c7165e1ca46ac86b30d6a2e4c58685d5017e481421885b11e39088e0ef8223050a2ec44868b4c850b00042fa8b4f1256249c9ae4223975a2d2c9918baa83bf0a140ef83990446172c00089090cfe1d9c19c8a0113b23a14219937f0b9617dc00087fb09860104179914f11550ce63b385cb1d1224cc438887310fa042c3ef8831216a07ec3d88a9b02ba29fc9de83d9150a24bc1158c3d067119fe20e81de813f027c72b433996d2025c55b42858842077a109cedb1661077e11181df0e3a19fc19c832f13ee276467689e083bf088c0ef841f04260c542e5800112120a14a1c81e10b2a164c5f3931f0636283450880b513ca14f435b88fe842725f42fa89a683bf088c2e580011212107c142821303c210cca1c931f105220bc2ca85930fbe396c4fb8a0d1ca617b448d815d1b56374444e8a110ea6077a109c2130f2e2272109c285061a0c4410989f715922bb488c8e891cae2c54401887284271fec178830d06220c242e5925b123627844f2822b04260ef461e88730bd6164c5068089258d084e21882131ca919fe33f871c913b28742fa8b4c8ff707843a983fd09871d4c2e580011212208440e8e5b0fca22ac74485eb0bda25747ae8e430ef6162c261815d0e1a3994508471d867227dc4ec889912f919fe2e5833913ee276467681db0d7627843f5810b0fbe21c40fe85eb0bda164c05a850b25e2283219cced10bea2a52142ca010bea2cd2111c2231566286485a810b104e10cc50c822315660a1485a87eb1c163aec3ef81db10862cbc5b0841d16c90a1650c8b4b04461f9c559422388422d2c50c8195078e0004484822313860c547568435171220a43ef841f16ca078433f8f25165e2e4c6e8894d1cc5088e5a58a19078e107c5b2867f08622cbc4138829103a1f7c7058b611b3e0f1c218882b0ff620a470587df104e207433f8b2f03c2257c4b180010bae29ec3a994471eba390c58683fd0ef60ce419d816506522d0415586250e3a088c115889d15ba1eb402f828496c30c24188830d15ba2c341158d9f168307842eb875320fe0ba61fe82e90ef52c2e4b08965034638d42ce8f2b03022eac0e794471d820cd48fa4b03931e514c4d04af795722d3ca298b3295af2eb45a58ab31eb62eaa54cc9ab097e271a342c001138e3fc44e24197866e0efc0cb86849427068c6a249f38c2e2e4a4b5d453106a2a6a3b9c7731565259e5978ab328a62d2a4a7cc3b0456021498a494b8b262a92499c5cb0ece3a24438887302161f7c0fd8167151a025c58b492f8e5249b248bc9171669246e2fa92611401245e500890d16d519fe0b3867e91ff1144274471b8dfa1c6a463c5cb0bee394a457c315288121de43b89c091531c3445448998b96076c35d87eb0fbe07f408588712396)) (q (ReplayFast.packedGroup 6 0x335c569443f83b6172c21f84c5180a2e5a262c41d020912d66028b22887f0bf402e810529a2114420e8bb517190bf6082841d05fa2c421bbc91912a214fc2898b1e86d30ce42e5818b020a0174030898f083a2ae4366836906ee2a9a1b4c6cd11e214fc55285930a2650e44688309061a13bc0708a85010a034474b433983160414030805d0b3a004c4b1895f12ca258459789c31566076c19c8b9d083a2eb44048bab0ec632b419f8b930baa1ab438887eb02161f7c41381fb1e2605746f98adc869b175405f830d263d0cfe2f085390d664d947b784f9019e505c6d7433983162acc0ed8061020a069c02e859d01e6456c72e87eb0fde1fcc18887df109a230c56e8f8707c202145d681d30f2e057496a8baa851b167440c843102ba0ef430a94b083bf14fc55241d9951a4fe4598418f8a2e1b34468418b88360416082818b031e0174009896724de2c0c0ec83bf28a61f64a2185b302ba20bc5538e5b1ba2440c55241d98b962a3474d8f4127e6169c2c986c30a3a2c9c58f852703b1062e082878700c201742ce81a323fa07b40c7818b169624a44d385cb21260c547258b4d287220bc2f085710b26396c3bb8b3d1e362d0c9c78b3e831704143c3806100ba16740d191fd03da063c009842d0e7a0a342e5818b0bc21d8c19c83bf0fb2510c9f4815d104e20bc2d892910ad23adc7128e5b0e3e1e342f685eb0d86142c2b9859307420cd41b4833f0636077c35a9195081a0acc30e864d0df20c8c16a83eb19910cfe39e89bb1f6221fc4df92c5132d0ce63c391fd03161d8c2f085cb13420c5439e87d70eee02f45938ed51645062e19c818b077e4fac4e289690b6613e45ca418b8316268219cc5cb0672510c9f5882f138a2e7c72d917686732cc44d08b270a863a62146c1050e7a07b40c7806100ba16740098b2f13860efc9b98e6d1c2a10c40ae8bab0b6216a43a688290bc20c6c3ef85c10ace2c3479281fd0d6a2e4c05a84cb194a463c5ce418f820a063c030805d0b3a004c4b385cb051a2a5458a8e6b103210c40ae83bd07962b2404281d31fd606446579031087e2cf2146c18f0026259c2e5810500c201742ce828d1cd60e8c7a094530b262c7c79e86cd010e2b1483e8b26851b0174009828d15190a1654693eb156d063e082878700c201742ce8013085a068c0f68e35142647f46aa913302ba05e400f89290fb22462082c013050a2bdc3cb8285031e018402e859d0026041419f833924dd0cfe93785cb1606226455b8aa7062a392ca1c882f0b26396c55294351fb22aaa19cc5cb160632cc78d8be70b5e3bb433b8ab6850b063c030805d0b3a004c0f6841f12ea25c45d68b33169e271c2e582850bc21d8c2e0831527f620b441787cd1cb6440c5c6935905562e5c28e8529224e211c5d08059089214c445142ab89623744228853d02f244a2142c01316660efc5d6897112ea07b402e8bb11c9616cc4178b971cb613e4a1a8ba0831f018402e8013085a04140c78af700260aac19c81d903b6172c742806100ba167440c843102ba0ef41428627180a02145a181d31fd61b5c29c907d0a0e064459e80e10a32204a142c1db0b963a14219830908620ef46b8806100ba1674009945319da0a1448c8ac50b0a06840d293bd180a02143278ae7164e08b436b85391fee141a19cc7970a8a01742ef82ab03b6172c7428d7100c216740098819086205741de90e904d63744306861b0e8212d435b80d11ede13ac73384b1003e3b049df42ab80ba004c5468a95051b0efc47885cb00c21674a218827105e3adc72d85eb0bda164c77a8aa5048a021c29f8a7f154e41f42878aaa850b514c6f18ced1bb20ef4562815d28ed07665919453167d063e2ce81a303da107c71a8a1323fa355489989711da504160098bad083e259a03ac4a9106d01760008ba301520aac0008ba30b96018402e8b45034e106c557841d174e39ac40c8433086205741de86151706164c9ff884510e101760008ba30b9602a40308075174e01741468aae80eb00040098b2b077e107c6f18aae8027018421680130f0e041403a4151956e13bca0a407582a200045d18aaf0152076c03a8889138101d6030800102a2004c5d18aaf0152172c02e8b4507b60d140d393f9174a076c21687871c721d34735895512b247e46028b99277a2c2472f8345031e14e41a481d91fee45f486d89050b721b44350405d9cd63ef41424013867e018419c81810b3a05440098ab900ba52d4184830d06222c445728085257e100202ecf4b1571004e19f8061067216740a891f9083a13140098e5124c6189ca0485f518e5004e0a8806123f20ce419f841d00ea1314009818107ce08ac19193131d92485c0e6805d071a135c1a684031c820b9487b86799912321c61944c580ea01840c0859d0652100493184c50c4f2a548e28ac8898b131467094090beb091453f44c58b9601842ce84c51ba2021c27781db19da23f456a8d09180a2b62277c31114fd13161888a7f15a610fc35d4401830216741f3894e80eb01840c08f2b096a37448ef8401061a01d4a5a8a9480eb502455b8a7f00ea2a9a200c40115d9130e04381810b3a0f9c7f58cae896b172c25a830d086650e4413859302162a9435d8b3c896b2bfc57c843f8216164c8b4440198f22a1219fc339175a054455981db00c23cac5d585d7083a) (q (ReplayFast.packedGroup 6 0x269c94d89c4832f3744441418b820a172c14693610fee3bea062c013020a031431e89aa818b041400980610ece172c0c5898f062a2f9c062931f19122a9c55580b50dde1bdc652418b8b96231c976936082a31e5c009809e820b172c0098061000207740a88b5f168a04140c58aaf03461e5c17e418b96be40f43cb8ba682a3004c0ee85cb00c210b42ce8151034638d4899818b0f5635c40cb8931166a225c1de8431104e20bc75b8e5b0bd6164c77a8b57048a3cfc56681791b6a32ba0cbc1dd00c205440d1859d032e060461d8ec91e7e0ef42188e55104e15cc2b885931d6e2b4c7748b3c832f10b40ee806102a2062c3d58d710b3a172c509815d02f2394c3ef882910e610c42f583bd0b26471c67989448317004c0ee842d0f2e10920a8c0610b3a07740ef81510316065c0ec41df80c23cac3cb81dd0026077c009876703ba172c57b903b0519077600980610002069c0ee8b5f05222abc21082fd800202a425c81e10b962e9c74380e5097e298c1de91d68523004c00081dd16be0e642e58061036a40f45d38797174a231ca5a8f1502ba4934969858b1be507760ee8421002601840ee8f510b3a479c2e5829116d62c5c56683cb062250e42b8859326e631ec5ab429180c207747a8859d23ce069c2e5829102ba3cfc0e883bd01ca2e342c98e54852307842e581fb097e1f7c5998ae510523c4a0f7cf7d04450776030859d0026077454d94b510320c4419f41dd80c2167419c81ef0e8e004c3b381a7073206d4000829111e22adc78a92d30b262a94917853f155607745534291802601842ce83390ece069c1cc85cb036a000414883db030230ec30a8e8508660c442e58ad315c6164c78a85ea8523004c030859d067207bc3a38767034e172c7429361118e10cc1de815d1be6015419a829106222b12148c3730796408457141ef80261d9c03081a70732172c0da829105fa40f474288c703de10cc0ae8c3b1e310ce6030859d0b96004c7958339162e2a6c3cb8b6b1cd62064789833f82ba37cc56643398f2e0184795859d034e172c19c903d03dd0ce62e58a8d157212fc072815d077a0f2c0e9808514fd0bf60008ab71fe22ae2148cda116d50a3654a88351519077e59a896b162d076600985cb26c20ef40ec8d61078a0f2c58a41d9918e05742e58061010a074c7f58191195e382408588710bd6164c59e8835163d065e0c581510026172c03081b500024d842fb81971ac20f145a68f150bd615cc7048cf10fd5065e2e58151031601840c0859d098630ec0c88e09021621c42f58593167a4a6c5c5418b82a201844788a95156e20d4546818b14fe0f1472a82050b26077c553418b956e004c2e5806109860f9c55285930bd650e443987df1c1630f4637822b1509054600985cb00c22cd454d8b690d7625ac676810b162e1f4c43884c30bd6164c5ab410583c2000405484b9174a20d43a9820516564cdc1de83c516122b6c11588b9187a2e0c43988ca80bb004c03080011746270c02e810502a21e5c04f415f8a8a36620a8c01316ca2eac3a985d702a22cbc0308001174601740828ab303c2257c4b1880902be2eb458683290f761fac414903f0ee610cc07086d7250a0bcc0588cfe82a301840008ba31ea20172082cb650b3a3d448f38421165e2b745d687591e2637742a9405d80262d940f08001174601845a5805d15661aec3f5810b1d76209c79e8add065e04145d58f2b0f2e2cbc1488bac820b2d2c7099449165e1004586405d802610b421287971756175c5a5806100022e8c2ce801316ca10b402e8b2f142605740cb405d80c2068c0098b6500022e8c2ce8181161630ec75d8add10523cf2009c0131dc6062c0098061020a069c02e8ab311ea23c42e58315018a2aac20e8ab91c96424ca1c8827105e2adc2b885931c4a396c2f08aa50f1a3c6c907853108de1b0c55382ab0a01031608784f10a2e03ac0848c370dee30c2009c18b00c204140d3805d0b3a0ce42e58013131e076c40c8e8502ba51ec21840138672172c0c58061020a069c02e859d002603140a8841d03de39ac0ec85e1051907662e58e6b27f2076440c84311e2605741de84c483df076c2e58b331d0a20642188f1302ba0ef4a3b8ae482a303141b483390b96018408281a700ba167400981511cd607bc4a182fd067e4d949de890e85fb2c9c40c84311e2605741de947715b107be19c85cb031603141b481511cd64fe40308105034e01742ce8013235e07645cf8969103210c427c8f1302ba0ef40f881ef1202074a0a8c54500ba177c08282fd01a21adc7b7841d174103161b483390316018408281a700ba167447a88f11556107455c8377154e03143b18cad02a22a1435a86ad069a187421fc6d1056612ca1a6c749271505462e5830d277a0d34a1c8fc1104d03160c58105083a2ae429c8013151a23c447a85cb00c2069c02e859d156e05443a788ad07c202141979489018a074c1b9817f02f207dc7fb8f0c86ef062c082841d157214e447888f500c2069c02e859d09f212b419f81f103de43440a88ec11b5e0f8442f43698672062c278836906ee04240798c3286ef076c2e58061020a069c02e859d002610fc9fc8e6b06ee12d440c8431051a05741de83cb0bc213160e9808515c50dde2e5859d0bbe0ddc40c843102ba0ef41e585671ba2074c2248059010a) (ReplayFast.packedGroup 6 0x38dca6440018002004c02e8b47004e004c045842d0f3a1092013c05d0002004c04580b9172217545a28027138202f46598aaf083e1abc5d3402780ba00040728b2b0026022c4848b450f3a2e9c74c88c11bca1aec0138aae81cb0004045805d168a004c3ce93eb174d02e698e890880bb0174092817501ca02e45ca8b690baa02f42ac40b982ea077c00985d90b3204ac08281a3241e363c2a38f8302ba060405c4105825603940ba812500261ef40828a0081cb05d40ef8125002617642cc80e50346107ca27920f1b1e03842a385351f0605740c080b91762075c5cf40b9824a02e409680bd03ee1f743ef8e2510523a64a218b32825b2e5c9f58b2281cb05d40928013011603945a68b950baa02f418a87d7025903960ba8125050a041450880e5143d041605c85d7024a004c99183c7172e10c405e8315020902e6092808b00262cfc5a780bd0e9e02e47254285883e077a135c72b25b5095607581d683bf09540ef812500261e7477180130bb22adc55c82851a8e1eca0efc0130f3a077a12ac12501163b8c54a412580ba004c2cc808b1b1e04944d389c50256271c97585470a6a1d3c39e89bd13763e644df420586963df20efc08b002608140ef808b152a27649918ab883bf077c5a787e7143d08160458b4d156e1f9c50e4183830609aa05cc0b91051077e2eb81db1be21d3c3868dc302ba374a0eec1792761022e0098001011624242d081dd25d62e420eec1dd01160004557841b16be01745d2895712a6077c4e084210efa2e9a0efc0010116004c4848aaf08362d7c787879d28b62e645d3924d0d9a41e20eec0010116076c0ee86d91381077602e800101162e9448480130f3a516c5d3924d116d075e36683151c961ddc68388270aea16b494541b7922611dc6d7417580261664975412d8f3a2ec2082c105263d04ae3ce8012824b3cc40094105905216c405cc5d7017103963a785d5002602f4725882901731f7c70582551bcd022e00985d90b3217c42a385350dee1b946448ca1076e0be463940618d523d0c76c405d8f46004e00980b916ca05d45d6875900022e8c03080e51e562cbc02e831501162d2c08287c727f5022e0db8061034e02e402e831500262d940ba8bad00022e8c07285e103c2167494885690e3e022c3598dd11712075c41387c9085e0ef40e98059024a02d49d08b9d01d604aa092c96512c204b4092851501c22e7482d834d1f6d075e359875912ca258440e884907fa065c1538b9d0a560d34a6d861d0da24fda045c01301722d940008ba300c203947958b2f0bc207842ce805d172602f42ea93e1077a0f2c0e98add0116229a0dbc0610172017418a801316ca05d45d68001174603947958b2f03c216740ae81d7172602f42ea81b727c22e741de83cb15ba07749628b8883bb02f40d3851b0f9601640ea41d7800202e45d1815d00ba0c540098b6502ea2eb43ac80e50bc21acc97981f7016a4e842bd8b9c832f1b3455841758f2e039605c805d062a039405c8bab0bae004c5b281e100c200045d1859d00ba4c7c97280bd13e5039600980b916ca2eac2eb815d01ca394a082c01301722d947518b4a81cb1f7c41480b91c96017205cc0130002041405c8b5f03c221da05cc1050b96004c03080e501722cd44d581751e562c5c1df81970b66510c5ac882f1ba2396c7468b56832f004c05c806102ea3cac58b8105135603940cb8b35062a4fea0cbc17f02ba24d449885cb105220bc3ef8e5b03ee3a3405e8b5703b22d620bac013017204144d585cb02ea0c547259439105e164c72d8b571e3637445ac4175802602e45b48105135605747768b590b960c5472594391052164c7c590f516ad02e607280b900c23cac0828175032e07845f385cb03ae20d459183151ba250e42c98b1e83af2cfc18a8dd12872164c59e4197820a039403080b91e56075c0bac9a7106a2682062c51f298902e60308105018a068c07281dd03be07845f385cb036a000418a80b92872065c5ca40b983c2172c18d8be7062a392c98f8827105202e440e87df1c16172c72981e10ea60104972877b1d4605d20efc1e10b3a172c4d389c514f620d44cc89a103be26f410283bd0cba4e7c11589bb187a21920efce651ba21c344dd8e430b2648fa0eec0e5020a172c030815d0302394c3ef88291c96269c0ef833713410396082801301ca07745b489ab0522424c5b54291884203120eec0c5084207720efd0e51389077603080e50732167408281b50d0a07740f08be70b96077c5d88b970c5639920eec061036a0e6407281050d0a075e2e5815d25e6394a072c0610b3a04142e580130bc203944d581dd0ace11242d78b591ba2075a0eec01301ca04144d58935126201842e5815d02fe3bb45ac81d903af2d5c746887d106239ca072c0610f2e077479580e503be075a146c8211cb63a320efc1e10b963a1ca42902c83af07845f385cb172e37444578b8c81cb004c08285cb00c2268454c89c70eb203941b283cb03ae265c41092bb1cb6218c4dd41dd8026018408285cb02ba05fc54c8e53097e3bb43ef897112ea2e5c43981d91d1a2e320ecc6b3031714f40a8c2ab28e503160828013018a054454d8b35113226aa0a8c0c5002605443b380610b3a04142e5818b030207644c78ab717ce2a9c7328dd10e1a2a947218d651d1907660c581050fee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab4437415187862a5206dc0bb1369029e06d8b2f02a2181c38e80a701b606e402e82bf0bee0f7c18591e729ca0214195859d02ba10543498f770ba20ad430c9271181a02d45b287670eb2400a30cd0a919ca31b2185c6070e3a17dc1ef80db00ba0afc56e822506161864397cf85047200e40e64619887632fa2fbc0a701b61862053c6070f4a181c20781510c0e036c0dc805d143217dc349874112c21ddc5c9859d057e029c39785b70b721d7471b9037224a36fc302928f0ad51d7615f875d18561a745d5475d8dda4cac88440a78872167415f843b29a61dcca6c80a70b6e16e43ae8403014a0dac92a82b88ebb0afc636875d0819029e15f94df225e42c47c180dd1b5e029c0528af518da4df4a38933d20360dca3b9cc170ee6309a3bbc1b901b6181c0a88a1912c217dc349874100ba0afc2ef91af0e5e10e423e8c27182e10ec3b9c3632152100c612475d86b61d0e3028c7e8bef2d2c2fb8baa8e83036c3038a1900ba02fc5c982bf0bbe1cbc21d80b5057e42a482084088333068444b41518c0e1e9406d89c301b62eac02e81b902a20662397c59d1c6e330406c415182a204b238ec0db143114b629684ad268e3b5238dd19f22b5181e30380db8f52036a38cc157220d1c46356812c81b7017406d857a8ab700042ad40db8f46036c00086fda8be1cc4651455b817602fc4d840db857e004c6c785a11e624bac37686f701b6334a23ec0c9112e06840d28f2683170be40c541b9975a1ea42fa405d8ab611f40dc805d0dfa2cbc38887a716611c462eb8e4f02ba05a43498dc30e1a16cc59d88aa88fb11f42ad87a9217911f60dc847d00b91bf62ad86e58f522eb22adc1b900ba156c303428f8326076c727828f0b523cca2adc55b0f461b660008b7a8ab7000423e8b1c80bb01742ad8b0c8da310e464a455b8db201740dc86d10d261b945978bad0ab62d92368c6d900ba06e43728a190da20f7c30c46d194322cbc30c859d175a1b4438886fd13851c465b2875903b6494c8638c950fba0d940fb8f25016a2e4c35f8d95063e32241758113054e4c944a046d1975a2eac3688b648dfb479c6ca46e58db206e402e840f0f4a15a61018ad681cb167407285688ab7076c2ad46d980ba181a368c88524a6431c455836d0b65197e19480d125f501763d1805c8ab7494c7da405d83721ea431e80010cbe17d42bd805d16f505467e787dc80bb000402e815128be16cc45588b30fca076c0008f1724a62d4a0a8c0010d5e2d5202ec74f0bae00040ed805d02a2517c2d988ab11661f9442d86d116ee05cc2ad882503fe12f625e8b728da300040dbd145136905460008f31136901760ed800100ba0544a2f85b311661f947928f17172105460ed800116e62fcc3f5902680bb000402e945f0b663f3c455405d8a82000457886b7021e237c17c805d1cc64a0c0a8405d85f2150408788df034e000449d8b710da247fc7e6805d1aee06dc6c046d180022dd43a7851512411abe92994288d5b3b3c2d9465f800217d45bd8f5b167106e60dc87a50cbe06e2354c6a9132201bc4d746a980d601a456746a182ce313a34dc001167119fe0008b548cef22f473c887e8ceb02d464241b983721ea433b4107820e474a1d2c74f0ea62daa0dcc199000218545bc8001036a06e41d2890928be0d0c5bd43a58c7a17d41b3c00116f6059c20d8b55123a3d74a1487e11c4a3e3c8728e710af215c41b381bc824f049c5b841b9836a00041f681b912120624a2f873102d2350462d41b980022bc42fa80011e622c740da83ed00022ce40b383c30cfe19d4191873d032a0004342869b1ce239e466c81b9074a2dc402c90608d371f8445e949e8d0b00044da467f800220e473c88bd1d322dea33ac00115a106660cc87a30cea19de55984150822186233ac1990cbf1e8c303465d8a620174917462b8d9a144407590be8c4f1c5c5d845b38bae376a0ccc5b30332181c20a8ab28333189c31581990c7a1054546463d80022c720ccc7a900022dec2fa874f00024c745aa8b7303322ddc31e8d8e8333419c65a8571033222aa31ec5470a6a2dc42268b748c571ea42bd46278f52106c30ac001154116ce2d986150c332d2c5d68b2f1bee2d9230ac6150b66104455946158b66181e0008b788b671ea42bd85b300023cc45be8b1d16722dec5bb85f79d32197c45d45f580022df22d9c5a100024bac4da8b7d163a2ce45bd8b731d3222ec32f8bf316ed15ee0008a06836306c4917455984560c8c14f4553868a1e3a2a1c6c30a720f2a294c3e11fd24aea286c53926564d0421744f98bc61acc579852727423ff43c244ef8d6a356226bc00b01fa306a265c177068e3df2160c2bf05820b0c63390391821131606d85df2219130e79f81791b6912fe81a82ee896b1bcc15142ad8eba0ab41fe44b39cca1f4222bc32901a24c8201dcfab00762452217d30702911006287860683bf18640ef43cb888a436a0afc0c902bd0ede216872e86ef10b49c04373877a0daa1b4c3e512490cfe09787b486730e04923431b8ba239ea17ec69314b90be62ce881a852314c46f642858aa23c7a0fac3e70d35077e299921c83af14340fa417580b2300a096c5d717dd04ae2ec859905de0b9c092c0a508ad04163a4805c81cb1c0c83240b99a72115a045c76b264d01762c187431f75009e33a825c8027) (ReplayFast.packedGroup 6 0x323a30cc4e10c3114a655e832d15e109be6288184818741541374025804a030a09bc529026d1ff61b087fc92ff37a4a4542ab85f20aaa0ecc2f903b125ee1949008850b12e414241f98b8e07e200cd311003125ae5db8c1892cf308c65841d38002074a4b1c74f03c2511c6ed8e9f07fa0cd43868695054e48ea430ca7514d237ac52940838b46020a33ec79716f910de2e582a90eb2078433e88211d762dc472d8861117644f4253878b086e2dd24afc759289525767528f3892b31adc06885450f95255e0008a7492ab000452a4953a7f22a6a4a8d0471669253e2898b7486770784577858d0bf24fd40b1870f06750ab65f38b7284333a7c3128f29055a086439c873b261d24d619480cd1269253652189e5234a2bb24a2c6f504bd24de36d86f8916722ac9f288b2926b152ca104933a13e4aca494c58d125124c654990b513e924be219892b904e39ac0858e250b5616a46f7492982d217e2493ce3509ae3b02449d3f915411cfe0ae85f9a87e4b4a2e7ca55166a3d6c54d446d950a3cdc521419b83463b2204ec1e10ea620649ff93f510e221cc78a810b103a173c0b8816320620ff4a23809d237a066c583433b8b1a07843a985c90bd64fd4438887310ea0cec389881d122e1f7c70585f90e7e0ff404e8c4b0ef611b444948918b1a2dba443c54529bd15662e48890867707843a9887110e620747059447055a390c3bd833b110d12962cd8089195e19cc2528558924b1e5437c44418882245a490c5ab0b5248522e7c5cf107d247e28f851d16d924768578fc69237177c97f43c59c262cf20e9ca53078a28d2041c3db034e05f404181d2922f1d4c0f08824922b2454303806d13a1156e2ad8af0921f174c4874915836a01a430349138e9e1d6452b416f8aa200040b4816e921f112c2c787171eb21552486c90914d11b6636c8a72920b3f547d9490196e62dc457d8b768097012c6be48ff8092024a47ec78b0f1a1d3c3ac873d166d19f63ac83fc891f123c36f867c91e7119c9c448ef8b2205a40dd480581ce30c22b1c563100a124c6d948e5935e00044c248df8b424042468cf2709d10f261e48b38919f2ce458e83c115a123362d08fe4918f2f2c646827b18c506c690f81b0916f377c9e448af91624ada456c00113a9210e01085ab1085229e0008a72914b3e945ba48a38962032c1c9489d82ba4a9244ccebb2631222695b830d2415221639e8fd31d31220e95b8ee125e921be2e78b488243046c0908bb2823f047c6034865a7fa297a17ec90905f9218e7e788271c95018e0c98433105639c4031920090b7216c283485f978e2f041318bbe90b714142be85b50be1215e53a86cd14cd2146530806f13a9211e0008a60906f00045214835800228d2416c1930b2a3e7a242c3650909206e300860b0d81204e40988e4825f04bc7d6480996f2201e0008a6c83e7443c0f944859a5a2ff42428d268227201c08988089027000449b4807900e3022404cc45022a3432401c687100621a2403cc1f023630a2089c12102263122401c763181d1bfe37f921a8ff745c43fbd1730cf11f4e31c87d317e11f9e00194c08fc30afc15c42db814a0b6c83447d98b262eea3ebc06b179d1f4e98b8d0c822f045c64442e185c241a222fc04711490bc6178845e81ab0afc06a47cd8b7241d211dc23b0472180c846416f82de279a3e5c5b91ffd1f1e6778cf905fe34c2243d4af1b8d0dbe02792f886cb0d94694848717f50d96240848317fd0d8e1b18cc706ca314a1b1c36306de315a13bc27719a22f6c1418cc884ef1f1c13b827917fd1f261db83cf140d1f1e68f827b17e91f1612982510c02000c11e47bd84a2094c00691908f7734bc66782d318511ed68fb94368f67166448f47058e0a1d2a3bec7d1194a1ee23bbc777062a0c444bf4777945a0c4c4c147738ede495c9348709072240da3b4c2bf056d0f7628d904285e70f741f18ccc841f02ac107810c85e30bcc62182f118810bde30086da85e70bcc17b475d8e0a162231cc63917fa046c5e24117822e30ca0dcc1b905491d063e98a368e3b048c64d4117822e2f3a356cc67059e327a350c409231118e609181171891186631c8fdc8c2b1f14428460792fe272c0358a2e8bef0224856867321b100860108ddb1dc2500a2fac97b140601b44ef43ef87de039c07989b287df26340758a9e87db039c079898686432a9c1908aae87871a3c3b743738f161d645aa42e983c2175c79c88bb0fbe3aec70582e903fd0d9e0008b7686172d7479c42cd8b42068c0e8428f80261e8c14742b58052327a147c0010f4a2de205dc2cd18cd029e64f880718cd017601594c280270174053801301762cba0dcc02b1fc102ee02e80a700262eac05381b5051e3db40dc80bb00ba004c1988167057e2eb43a78c890616319c9388d37193e0ae4014428f8d42029a05dc0a702ce017400981b5057e02ec4e141b980ba029c00987aa817702ec62782b51821004e3d4801281b7303c163401380022c740da81670ed21ea415f80130b32176406d8167036a17d41b3861503721c348738373051d06e60ed800103722dea06dc167036a036c0c483c30d261cc41f7902b218a31621e1c1b501b606240b3800118b9036e3d48167036a0afc00083ed1a7e31647988f6d1f8a036c613430b8bae0b3c166934d0ef50ad67b68fc48373)) (q (ReplayFast.packedGroup 6 0x746c589ab213221644588f051389007605f81a3039a07542ce8415299a193c01c818d03d200747bb81330d2605742c58d6f0822179c80c82190c9209649b680310caa16cc2fd465597163e545ca46498c02182c30682410ede00c42f290b28c7b25343968c1c897f4c4c09981a31c6a135c00f80f9029252b43798545097d086659a8219169917ee58b83a51c0d16ce2e587e30af72c7c59994a5164d08663f18b14842702fc0d181d50b3a07342be8d6f082a172c0be81770f4a065c2bd8213134e068c4e388c913761cf410c8a151f8626fa109c1cd02fa135c109457b882a10443fd44ed90e2389479c8bb084df000c007826e8433068c10c44bfa352037210cc21123e635d2109c8790afa068c71a81cd00ae3a0a0cbc2210c12086c30d872d071d059e386886e817f02fc07182191a82065c10981670002192210cc0e30002065c109841b0bf5084e00080e3140d065e0718001017e2c72071c79f0f4a104407180bf042612fa071c4bf01c602fc2bd8197037706ec74488731c161f7c2ca85cb163613b475885f920f641fc7828693164a057457480b50e1a177c0a6856d0d6e4e845908449219e2ca20cbce8910e6382c3ef88711092172c10c8167223230e474f8eed03ee2d6438694690d2a02d42ef8e6327422d5c0cb8b5a84332c5c276874f1d1221cc70588711c4a20742e581e108820864782457b8af626b488c89a48af715ec88c89aa8af71d3c74488731c1621c4712881d0b9623144cd81e11e0a24a410c44ed92522c5a25fc79f0f4a287c25f84ed143a038c3a78c770d2625f44fb904711663a642c985b3118228343868e5b1cc63c6c50844bf88361e7c50087a509da15ec25f8a1e8af715ec50f8a1d073215447f8457b8d262804276812782e64eca071c12701c602fc000863d1a8215ec0b386499dde2ce231ec41b024e038c00085fb0af7038c2bd4127817e18f4071c79f0caa038c00081270b2a3a2443a8e710c92417c59c46558836195234dc00116e9195609380e3000217ec324c0bf01c618f22fdd11916a9049e2bd80e381c617ec2088415024d17ee05f80e3082a1e9459985951662411c58a40e389da02fc0a184150822287c3d280e31401050e29c85fb0b0a06a40a145fb81fa38d43e040e38bf61b342e5875915fa23f449989f91176230463b8e0b1cb61a4c721913d0e1a038a2fdc9f11bee27fa276c0bf13d5038e73180e2897f37dc4fb41bba2322daa093ce8910ea39c42ca905f22322cd2071c9e9141e27b46fb89fc817f049c05f84bf083626cc74488751ce21654435800101c624244a381690e1a51443fb8f950d3606547af8eef03762dc456883bd00b208ac19192c6897f279420f8126897b2dd49548b72824f21ac000812716a90d261ca92a70721049e1a487971366049c05f886b097a3a2443a8e7110e6382c2e580010db226d459c8753266217ec05a877b15a21a5495644bd90d6049c4d980bf0db23a244398e0b10e220742ca81e10b961d4c99885f91e0a02d43bd815d0e1a1a5499c83f1239e0e421a4c12710d61092093c86b0cfe049c3cb89bc824f26f405f86b5035e21ac00089b3069212f448487291db22a8c3a6821101c22df4744887d0f9e21c471280010f1227bc49d893f136a1cdc4f0922f024e2dca25ece8910e6199c3ef887103c2172c000894702d2524418d870d016a112427684bd13722e5a1a4c9bd13663a244388e25017e1ad41a481af10d6000426b832913be192448487290bc23b6425f874d0b761d848db821b26ee01841c2837f0e920eec32a923716fa27be8cb878a8c933a2443986670fbe21c40f085cb0002251ca48831b0e1a11243248b7d097b1d6425e882493733b5c4dc49bd90d610847a944bfa9a211444bd43a78fa212fa05fc3a7083e02fa1d3c0bf0f2e21ac0008af113663a24438881d0db2000496c8b54817f26f40f6800110d6106c4d98e8910e23adc7a98763017e242439485e11db24d8c37786e91006535c5be833500021a6c0ca873d074e0e8412183bd07923dec568837f053902fe74488730fbe21c40008af1128e1c349b187f7017e52442d88b7d1c4a387459c473f8b261cfa4f0c5e10d662bcc22c852b29b61e124dec9bd000221ac57889e116a927964358f5293c33a24438881d0002257c5be49bd800221ac57885cb13f628244af8821203a4aca3fbc00116e50bc63fb82f0936715ec435c7a50f3e21ac5d8841510d610444d989bc93bf180c11b89d18d6246da4dec86b143926ce2ca85cb16d225745a6498d8f3e2ec2435c41110d524ce4f8944513dd245e48b89c68ceb19d478246d1877a1b42435c4390f3e26cc500841510d62634499494d8c1a184c90c86e9236d0ba617483351c5524ce50f8933129926363a985cb143e22cca44898c90d71e7c43589b3882a26642ca895192a22daa4ccc59527ea3a242fc870d10e205741c8881d162521ae20a8a1f13c227dc82382450b16498c63947fb90d61fea4cbc8bb13231f7c75d8e0b12c519d69198674931b41fc3a9877b016a285a33ac1e120fe1d4c3bd867507fd250e21e8c88922f26ac79c89a68f93175c48b448f8bb6123a0f9c0a303e51ece12d87c88bef12c49cb4447865e17da155c447055507664a181d887930f441e4476d8bb21eca107c04d041d10fe3b6843e930f505c3f349859e56) (ReplayFast.packedGroup 6 0x129c10b80bd099211242b3817902fe465487d91c8855b000400e8b72842f0074000821716e50aae000801d03f6085c15587f716ee112c2d742ab800200745b8421982e63e5210bc025018a08560fe81ed111501b62e5806d003a1a6a0fdc025017e007400081fb018903c62f0800101e213bc2ad40c5818a00920fec787015104a628e85310252449c07080591dce1b8c70740f18b3a3acca0d815d08923f22005c0bf001600940789049017e03142d1801d083633cc1f58137017e068c679841b03da35542d1801d07d643849bc84468017007405f8001004a002c0fdd0491369002e05f8025003a000400580c5044626d2062c41b003a172c00080c4831f068c28440c596722dd4a528b70804b009400e867e80634f5c01840a9803a3d4a04cc5cb0cf5020e28c90ee80db03ac0c740318b46076429e85df08a2398c15584e725ae532c2624025803a000449d8025043201b40f0801d017e000401881d9055900c6012821900da078400e800117ce1b640a68b72804b0074000893b004a00742e5800100622ddc59c858d12ba19f2018c025043200742e58001127224f45bb86d91672350c43987df20f60cea012c01d0002009458e812716ed009600080bf003a24fc10c806d00620f6c2658083004a02643cb86d8813301b4000801d03c2172c5bb8b7d1a861d644388e25104a129c5be875907ea0dcc16489ee804b07842e5875317ce07ec43b815d02c605c42c68d43275e4fd44388873003e1c34389870f103a21243e484410fbe382c04c839120f607f43bd8751066a1a7c1ff888f112a085c3d685ff0956009423586cb0a2e13ea036c031003a02fc2e5800101521674036868516e2031488188730fbe394c0ae8797042901b605f80a90b3a078400e85cb000208645b8851f2206447c4398be715e21f7c5b986b703fa394c2ef80b502ba4e842b38b750892335c02c806d257e2b42054c03103c221dc000801d0152049c58e40a9803a000449d8031003a02fc054859d1e56060410ac00116e226d436c85930ea63ac42ac861716e502a600e800116ee000400e88910b9617ac43987df043241ec578887d0f9e199c05f80a916e22dcc4808f950e1a05749648ad10626085210cc03101e3007434240a9897202a40788797084200c400e8001127224f44da8b7116721b6428f911f067503c625c80a9003a00c407880c58b9600044da8b7116fa031459c40f18062007405f81a30002132c07884ad206614ac10c817d127e007c50a90de843314ac05f81a3206612b4265803107ea00740008de9127e26d45b8857d0a3e3ee42818735223e0af450a86e71e922bc2078c9b516e22df45ba91970a3e03ac92c40579e7e05e40438cf317ae068c899859d1c6a015a018c0bf034638d400e800101e22f5c2d18f3f19e6021c018913302f224ec02bc4c300ae32bc1d59262806302fc0788bd7003a000449d8b770b1a088c58e87e30db21e5c05f801d01e200040d1821916ea0fd45be91970eb20dcc20088bb16e63aec018895f15e1088e0438cf31e7e168c0d18e3528de05f40bb83db097d03c605f81a31c6a00742e5800101e2088c0a1800b12762dc458e8b75112e44f41de88711d6e20744248e2505962ce419b8ea3073a0fdc2d682ff09e90b2e21094a916f9088e2ce81e1000247a47a88f2b0302066c568893b127e2ce436c8223077a1d4c1658f7c81e3007400080f1086e2dc45bb8f9516e503c618c801d000222440f085cb127224f45b88b77167205c40b1843716e614648808669089621c4439887510923894420883d1e722df45c28b7508d23fe42fe80751ac6122432286c70eb6026c07893c2886f00740008b71017e0fd40d1854500622bc4a67843705522df467c8b85129d0c6600e800111220fd45b88b7706322c740b987e31f2a1b645b98797006213b45be4319803a000405f8b71127e24ec0d18e350842132c5be831902ba05f47ca801f16e635544ac84ed886e2bc225fd26300ad0c660d18e3507b6132c26b81cd242e3b02146c92305dd07ee2e581fb1c0a21da02bc01f1b6a015a10cc0fd249500763cf801c8427172c28f83191d19007621c87a5017e104420a801d042626ac0d185cb16d612fc5b4858b0b1a164c45981d10d262d5c6ed815d0e1a3bb47318b588427084c10c80bf082a084c00e84110346172c27689c717622ccc5a7946d074a3a8c1468b8c84331d640f08415017e068c0da85cb043252244ae91d703f5084e3d280bf082a068c1f28ec90d2616341098411097f25445b442138f4a02fc0d183e51d921a4c00e84150822350c4398e0b0fbe21c4712881d0b1a172c48b907b04262ec45a7896f12e60cea109c5cb12ba2d345768039864e258a00ec6d1017e105420885cb19e6084c0a1801d097e00e200ec213066202fc0878085003912fe05f81b5082210543d28cf30426050c25f84ed83c22ec45998b4f15ca0e948df44bf8b9608646fb857a84332c545a681271fe1084e05f8cf3082a0cc43d284d70822068c2e58ec9032e406410c8213007300e459a4219866202147f78177097d084e05f81a31d921a4c6a18871103a1e9420a84d7032e2814198810f0426249c0e48f7d066a511c2768b4c838701cc2ce889703a2184430d847b0e96070a01ccb5716d652945ad401d8f4a02fc0e681a303aa1674349815d0822))) (q (q (ReplayFast.packedGroup 6 0x16540c987db1c3105ce71d814da7f2287a094c37f096615aa078c37f296502fe272908709cd02a601280a9017e3cdc012898c817f2da4012c0f1017e04a40a68025018616740058a8d154e1d4c0f08be7266e263c542844f06622a942c980830a3217e49fa887110e618cc0ae870d06da20743ef869529ca15ac1ff907f1b4a4702078c0bf03c204a40a6800b0b962a9c5f3898f03f600942278aa50f3e164c0b98ab8804b04a400580bf03c205345538be7004a03c20fdc00b025202fc0f0814d154e2f9c061879f15723d4401240bf817e04a616482ab025205340fd81b50ea6076c0618551042a384c59f933717ce2bb44d380c7042e3c54041421583f61d4c0ed8b23162a4cdc5f3819d15ce26843ec80c7042d07ee1ef8f350ea6076c061879f172e4cdc5f38b11138e031c5c6873f1d9504a60ed814d059204a479a81fb042a2f9c3cf89c6842b3cd43cf8b9683f70f9406181810b3a3aa44bf87d11d7e1c340fd41298f3e08540058128842b0b247a880c283f73c149fa91f1115506ee72d8082829b1e7c0a68b69029a2dac9fc82c2829b1e7c0a682ad058505361618f3503f60854061814d0376167415441bb9e6a1e7c0dd8a1e85971fac9ca42c380162a6c0058ab70596030c2ce800b029a0b0a165c1fb00162a3488c89d883f70b2c5b482ff0596030c0fd81811ba2085489b8b8a85ff02a4165c1fb018616740c08dd105960aac0618f3705530aa42c9879f17190b2e06181810b3a37440058a9b00160b0e4a582a883f70b0c1658b691e6e1e7c0fd42cb81520b0e16182c985920aae3cf82aa85933cdc3cf944d143d0b0e0058a9b0872002c4cc89d8855b3cdc5d842aba7f22daa10ac79f0429085e1e28b1e842b030c10a859d042e271c5d8897116d614fc5c6859305534fd445485f8842f002c6d080c3042a46bc17c85df00163cdc55b88f1131e14fc2a28331154a164c10b8a8d1bee2a541ef81a71d9611f444b8179028e057c7fb86951556144c31942179ea210aa10ac00b042a2ae47688a1e842b00945b4800b12a5009600585cb1e6e2adc4ec898f0b2a3a2488c833102e621c44398a8d103a1f7c70583d7004a257c54241fd8b2625720fdced1144105ce2f5887102e6494c7de8b3482e72a6c4ae8a9481871e94036409d87ca08ac18f93af12b50246007809080db002c349809d00da0d840b980c30f3e05cc2c685cb0bd621ec4388fcf0c4d030ea31887a80db1a4c2c6809d03f6172c2f58871021641dc0368127083a030c5a641278d26163404e80c3024e172c0ec81fb818602a20ecc5eb10e2042c83b8fcf16a1030e3cf80c3013a1a4c2c685cb0bd621c408590770b961a4c04e80c30b1a17ac09388711f9e2d3a093c40f00d9030e093806d813a1a4c2c6800b0b9617ac438810b00da030c58c9395151d030e061806d162d030e349858d0b9602742f5887102164e5403686930b1a172c2f588731c16002c06194631e0904a62e78b6a80db0274349806d03b204a43cf8b6a83b316342e58b00825316342e593ef0bd501b6054806d07ca002c54d86930b1a172c04e85eb10e6382c3ef8871103a002c83d8a85064e0092036c06d03f61a4c2c6809d03b6350c43881d9081e042c09441fb80da1a4c2c6809d1a8607647168a0083b321d473888730fbe21c408581db02d2064c7d1946b292101b603680a90f3e049e0058127157101b634980a9001601b454d417d8bc61a9a078c79f15710276078809c825334f44fb40f18d2604a46a188711c4a042c0ed87a5081e03c43148d3d169904a63cf87a500162ae455b812780161a4c2c69047081e2a52062c17d018a0732078c41320962d3a062c02f005a0e5a054c00b156d02763cf809d0d2602fc3d28b691a8621c4712810b03b618a45b5409d818a0274349879f015103163d2809d0d2616340058a8d0fc62ada04ec7a50f3e027406280f11e6e271a078c3e50d260cc479b8bb11a8621cc70587df10e2207479b81e10b1a1d4c83f802519120ff41618b10813b1e9406286930f3e0d8404e40c58f4a1e7c349800b018a263c005842b00162adc1f2912b06d20cc40cb800b15721d4c0058aa501e211b44bd89df154e0c8422e844d0a32349c29c8aaa81e3002c47a875303c2172ca2488230552208475d8aa7208a396c45d8545094e44f43c58aab0d8614142808ff70afa05dc6f440c5801601b440589da813b07842c6904b1e6e3b4451088d311aa0272061c00b150e337c54e40bf80162a6a054cf37024e2cca036c00b12522762012c5cb0cea17e2005c001003a002c33e8025083e02a2005c787017e068c00e85cb000200940f680c50b46002c036810f03fa1d8c47185e108aa523425380c302523c6c28e80bd10e221cc07887df10821c7c26484490ace057476b85b1232a12f49178531110204148824129817e00940f680c5001607f415680c38ec646540ec406d801602fc0628025003a00040fe80c3097201b44da40c3818601b44d840c392760762036c5e126b2021c7ba80c2801700740008b77017e0314005806d03f63b1c6a1887d0f9e168c00e800102520c4c56841fb803a1fdc01281ed03fa222c036c06d001700940f68787003a179c0058221043e535c3d540c5804a07b405f81a3003a172c00081fb018a0aac2ce8215123e17b4439884103fa1d8c47185e1291a) (ReplayFast.packedGroup 6 0xa04530851914c90f06101835b8f3e1e9451a835b14a60f04525444396662a3458a919d13d507c60f882b129ad10662ef80d8882f199c3ef949126f60c6a1ebc1db1fbe42d21cdc09713221faa19dc1db265d0c7e0548a4a86272cc40a68a8c8617039c0758a2485d3262406189c285c716746d2905d24720362165d05d21620bba161c9890016270a155c01d13a900263d2800883b30b0c55b40179d422ab2004c7a903b20024250840f03b2002400b801d1755005e0048bab002e07640049374802f005c00484a103b300245394017801229cc5d5879f0b9610440048017156e07642c989c51716169c7638b9e831702a4539417386d639641b8415b8f7213941718ff480131ea4004409d82f2056a01cc0390e7a294a01cca751f1e22ec5258a610cce1c5c332400982e6105401c809d0152005c004822b063e10e43cf8b4b074a2eb45b282e9061505ce01c809d0152005c004822b0872270c5598b65187a0b2a04ec411081e1e7c01c809d0132053403489d927222ae204ec79f002e002401c80990186084c0c0809d00d22ae42218aa481332d2c19d8bac801300e404c84ab081e002204cc417001300e43cf84ab0f3e00e41478017063e10e420880090f3e00e4061818b013232540b9815113b1062e2eb8a8d03b64584264409980d216741898099055623d455c8aa7208e1adc0c5894a85573d6c2d382ab1d8e2e82189c9c727f2263a01cc79f0072103c0fec415083100e653683130f3e00e400b81fd083208ac18f8439033608bc31e43138f3e0f3a01cc79f082200e20feca6d03fa10541cd41fd8f3e0e6c00b843908220c4c0d18a750b9251b45298a5503fa2982189ca55062627521e7ca7501af294c4ea80d7208d0e6e3cf8419081e1e7c01c4327872e055c1c74313836a1724259846a842f05dc1a3905280d32a5410b8b4c8073130c5134017802e00e4207831280731ea400b84150736005c01c8327081e02a4034439b8f52005c20a839b0f3e10621cdc40f002d0dfe1e78a4a802f1ea421c8017064e1e7c1bf8ac715be28cc57083d715961fec64a8c7307360c2a1ebc41105fd0dfe3cf801700720dfc00583d70b2a3b445418a81208e29e21ebc00b13ae05344f1437f8f3e005c01c89cb146e11b4515401786fe005c1eb8b4a802f00e41bf879f002e2eb450c83c51755005e0548a5513aa262453a80d7002d0f5e0548a5286ff10443cf837f00720f5c95c89f687af2b5c9ba817315720f144ec437f80721e7c223841107ae294a0cfc3c12902067c1bf4039897e00e4189ca3501521ea456e40398f5200e40d384bf0872105420b84190152270c5d58b651566175c18980e71bae05740e681d1064e168c6188cd524f110665368a7314aa289c8b38a7480731ea401c43ff932e3ce201cc3ff097e00e41648d18807312fc27680a9169612fc27680a907fe2acc5d58b6503c21d4c2eb8439237e2cbc20c8bad1e7222ec3ef8ebb1c1600e2276ca5307fe12fc5138a6d14aa10e4122841914ea3ce445e8e7910c2066c8898a4b07820e721ffc4bf04060ffc27684ef9ace02a43a043ff8f520ffa276c7a108550ffe25f832709da02a45a583ff138513b64c483ff14a512fe20784110f3e1ea419384ed14fe104425f859d0f3e1ea419384ed152a263c12283130d5513b62768a3515922b947ad8ae289db10e43fe84c3099213b45a68b4b05522c52276cf5b07fe2712264cbad17620aa459944c394ea26245298d4d14e512fe2078411097e289c03687a9156512fe34987a90f3e12fc0368568897f29d45298a731c5229b2117c603045e2742259c4b314a512f652a8a5313aa12ce71f8a74895702a414744a181522eaa223c447146508d60028235019a1282244c79f14e911b69c88a3881af1654536401788da3ce2004c0170012086c10f925f01ae1adc173446da4f622f2235ca45139a29342ca895c889f1e7c14743d7931227541eb8a26888f29c45378a51078a274a034c9c3143201a4559428194e6503c52a4273918e09cc5e4828118d5110656189dd14523b4453b440181223dd2034c0690626039c5e58401186110de12983028803470c93c43ff81ce3cb4189917118610ff68238a5287eb1e7c0058a7486ff2aec1bf8b5087af165483b8d4f0be50f1641c90811d310dfe0ed88110d7615c48d0435b86b628d21b9c19d0cee3a621b6ca2714ea27548ce8a5286b7289c5398a750e9e294c70e873d117a39e499f433b9eb62aca190c01314d90c667688a1c85ff2b8453e8ac714663d6c56f41d983b227241d189a885932b740058a3484eb2b740618a3484e7231c13a827317a50b0e9ed8a1c855b002c4ec908b1ced05ce0ed8172842b0d6c1b542138152030c0a6818107ca485c154840f042653943cf82ac84271e7c061814d07ca0aa4054840f042a084a156c1db042e0aac7378031138e2c4448e8b968427060490b859d01e21c340ed82ad1cde271c5728b11042624745c68031172d0ab65768b4f0e22269a154c14d01521e7c20782a90186060404e82150557076c10b819d1cde271c5c680e70b263e7a154c0c30152053420783270f3e08542ce926303b6085c73789c71e5a2b9210bd3f9169d08561f280c30302076c2e58ea91d9206448b09031021621c49698593171903c61cb80f10721053610a879f029908560ed8e3a83f7)) (q (ReplayFast.packedGroup 6 0x3acc4c2859d0efe131416388370a51036e05c80d90c1e1844125898507c219b415080770e92069c1dd8f2b1ef2096c2ce834d0c1a18040b085e102f2499c00f8763080a3d9c2e084b108c2153c37782c70a520a1c0008c131479036605c832f0f4a3cac2f082e3034e02e42ce834d0e92182c0b080d91d663e0c8a280db0efe1e0c8d586530cb204fc2f08329181e0b1c4068a3f148228ec28987c681b704e478340d982f23cac2f082e30172182c300816106521bbc0ac846122f603643bf937d01b5057e23080d882b31d24308860f0dce1bd40af801f049e4a3209fc13f1de102e63a4860d0c1605840d3859d1e5602e44c281590cae0eec7b9864d0b120abc23c817508060aea0bac6110c1e16742f090a918da186406c85670f0205e474e4159834e167432b83e107be02e44c2817502b2334c8bd415982c202e41f0859d034e3dcc32687490b1211e40ac877f02ea058405c859d034e19343a4858908f2194c308860f0bc234e4a73801f02f2159c26a86f882eb058405c83e10b3a069c7b9864d0e92162423c878302b3261430085e11d6603640bc81c71b9620cc55e815909c2200c48341598c22183c6698f2700d902e63a486110c1e183430081a70b3a3cac2f086b50172356475980d902f2499c2c48f730cae11e46e583bb0fea0f8493a82ee817305842ce81a70e92162423c86b50c22183c30580b905de0b9c052801f03ba446a05cc59d034e1d242c484790cae1934308860f0c1a3cac2f082e307c20eec151808502ea05640bc92670fea1d8c05c4159834e16743a4858908f23dcc308860f02c217842b38f8309a21fd40ac90fe82eb16740d3865707c21d241dd86b50c1a182c79582eb08060cf415e416b82ea2f420b0c5e1034e483a0a8c4651b7904a63d2840f025105067c2823922123a4c01a8c0d028235ac807896b05a2327a0a1c717149504a6054879f0bce07f206bc0ab208235ec2e040c78bbe033c96e40998d5a250a041c2d1182101b66698dad18d900e61c08128803b38dc2b24017a2de0eea004c01d0f4a1ea45d580090f52005c00e806d0f3e00e404184150bae0c9421c809914321b94559839b16c90266036879f0012005c20a87a9003a020c192823513be1e9401c8439018e3d440a184630d26065c5d6874f01322b74a7289650ece2e4c0bb8d9b0a1a2e7204cc5d717262e245b2844b0b1e264468d8d0b107622ec13e827f091a3e3a041c40f00db01b401c85d7003a005c3d48009064a10e43cf8b6516960ffc5d6406d807200743d4879f0822026201cc7a914da00763d28039003a29cc01c84110012105400e806d12f60584041406d8072002421c8017082a00740cf806d0106294c1e28a3481070fd401c406d80da0aac01c406d8b9200e400484390f3e0c9400b8415003a1e9426b8cf30336065c80c8a7514a62984a528a66807300e43d2818b0f3e00e43d2840f03b200243d28017087200e40638a7300da3b240c881c3156d00e63d28039015205ac06b879f00121e9401c80a90b92005c21c80c71ea225ec349858d14ea2954530808314ca3e5422588750a32057441e90d5039a15d47c440d780721e7c2154039881e1e7c01c815101ae05344ec93911529035e0a887a901ad067e1158cc3094a22e20a8ca75029a2ae201cc01708720024192879f0f4a031c8fc80390e9e050c0a8806d05520604939921711ea2a9c760944501ee2aaa0a8c009018e05820a1c0d119861514a6886b70cbe1df43dc82eb041e3b2201cc7a5002e29d41548ab8802f1e7c00b87a90f4a0c8200bc039002e1e940a1800b0625050e52580398f4a00e405481bb0f4a00e4054801702d6105400b80390f4a02a43cf84bc8073005c01c87a5082206ec55b87a5063101a62e4874f11661dd201cc0170072103c208814d13b205441564039881e12243d480d7002f1e9401c8017063d00e63d28017015229cc00487a50286005c054879f14ea53940ae874f0072479c2ce93e30d2500e63d2801701521e7c53a88ed00d200240a18439010a1e7c0638325026653940ae8a270072067c349406994ea294c6e48a54802f00243d283250f3e050c0428411081e031c099845729ca01a40dd806d0b3a05e44258191038623dc55d8a971552143400b41c383b6081c085887120a106ee3d28a7280d300243d2879f028602142078411018e115c0e18a27157201a474c88c1154a06ec55341c38012050ca72815d103200240a18085018e115c207879f14ea0586529874f1c3a230472d808394c2020c53241438f3e05840a187a50025067e0d1900c81ef005429c80f7085d05863d281430152103c3d2814308721e7c005816100d22adc571819f1661058621c81430f3e172c00587fd151a468c59941438f5229b40e1841502c21e940a18a7302d72754513944d14a905863cf8143146a00243d2841114e617248bf8a4b13aa289c47388eb14ca29d42ca837f242638640fd874f22c23a9c0b5816100be4f9c0f2873b0e721a5a0e1c7a50f3e050c1e78a728287111c1e0800908721e7c06382810d26167451381430346135c7f28e3503850a06223800922fe031c3d2835b08220a02223c44700120c9421c840f0f3e031c3d286930b3a3b2c808817914ea244c8bf88e911da29845328ec1089a203c5338539085d111e004840f22fe031c3d282819496) (q (ReplayFast.packedGroup 6 0x5407287a50f3e02a414791e90d26174404287a929ca05745d68b6503c2257c411882117261f949a1941881cb005419587a50f3e02143d480e529ca0574099800903861044207826f23d21a4c07881270ba205e45d68b4b15663a640ed88bb0fbe07fc10080b528322e4a0bcc7a501ca0054042832b0266103c13791e90f3e53940ae87a908221a4c0788127175503c65368a730b1a17145138a5314ea40a474c874f0e7a22ec83986670aae112423f90ad14c1039600a80e528b604a43cf831f14d9039600a836106560a1a039d4811cfa227ca3f40158f3e00543d4827500e6088410d82c107ca06041c64073804a05e4039843908f901ce01281790bbe0be42ce85450f521e9400a941900e60f941ef81c71cca039493292d7204a07bc277852d038901ce0bc941900e61514198814705f200240e180f121520094055819900b505e60bc87a904ad05e621c833102f205fc078c59d00121cbc1b4818101e21cac11e417f8012070c8318cd304d23734a2a417988720cc400494d30b3a1e9400a881b02f251540e68ecb206a45d42b5863723021b043438681120e226c181417980121e943a18265030205fc69a817882ff1e943cf8129002505e601284390b3a06041718179238e00240bf87a5103637f43d4801509de36bc10b8025081a35e42db933c842f0cc4107821684d300240e1906301ba334a132c0151469095e00a8274842f002412b92431a6e1cbc176824a832f065c13c88da832f3194658414182723dc204cc02511a1009e1c8840305690056013879f07be1ea43d2833104b600240a0809904fe0da47a880150bca08f48c5863b24d24df41254141881e009a04cc0250a8a009c3cf83df0f4a0cc412d800904fe0da47a88015032e08f431a918b0c02180c302863b0496085c37c8f27130e1b6a013c33104b60024013836907ca1e7c00a823d0c6a1804301863b01320502129ca5314da0e9453a8a6114ce1cf4a5f4141804a086c12d842b056e1f1480c824b04ca1b6c8c94099804a0cc4013825b07ca005410d91f900120da411e86350f8a099476080870c7618fc6c98ebf0f52026405291ed04b60bc204cc3310f4a002412593052082179420440278662096c0048141004e050404c83310012070c16890a912ce096c37486df19f620cc1348263010e47b4129425180120b7a0a0c0990662096c004829a81330cc412d80090386050419880090386094412d80090f7a0cc413f800903860ae418086e901310c066e7936a85731bcc09d883284ff0cc412d80090e5e0052129ccb9187e0c046624027a2e245ac3de81490dda0b4200ac0090386095c00a840f23120b4457a86e919f609e413f8cbe802b095c1298087002a1824308821d004d094e12b8009064a0c6405282b90c160ccc37982528667002415c86910d1a052437c91d123ee1044162922b02190c9637486ed0c3e097212bc009038642a4128ccd30d0e1bb499a4015810e01cc3d280090276095c00a825106320ae434693c084a31ba4128825c84af00940398ec11e4e029416886e91036095c12e4321840e4d2c15c431f86c20a3a18cc009236a070a056c025009a36bc056801e86270edc568425384a60972176cdc129590bae016938685cf000446b42e3858204fe09f893a85bf42a40e142d185ce31b40e142c18f4a246400481c30c36087c10d8221087631b421c90eb06d50af6a2881c28577209c417810b1cb60abea3a820a855b16dc869405b804a087c02d429ba21208e401a824a850f0fa40428c4d04df00241f4832b29ca021413782870536193a155cdc524ce1c243c242a9963a0a860008a4a853748849ee426f804a0034137428785464f7c14d428194a6295479c8a74804b0a1c4b688ed05020aa44b282a100490aa63d4828085430a04476828712da04a4005892d11ea3d6c2098974850f0a1c4b287a705010a1e47682810252002c2e5879b125a23d44ba93f31e82142c3618444850323b4000893e84fb105c3f5424b981a08d617581c2841f0b7c72240298052327c64082c11911081e17682c7038507f6257868309c906ee19b8431104e20bc40e8e5b037617aa0fdce3125a507c608593c88387070c521800115e204a457681f1161e002c54281db1cde2c44000879f15e107c652180010f4a2bc20e1cb0d148600043d48af0837716ac2d483fa833f450c6a59410831f08340c7419b904e20bc4248e5b2299064624984970b11062e2f087250c621164321417592aa2d520afc0011311056637393f6827f000447440db906a2b4206cc8fb0002236205cc21f2105005e0d3859d1ee6005a04ec3a929ad005e3068f2b01b2036c04e801708020d7200bc017013a3cac2f080db05c61d24308860f02c2069c2ce876303ba100c35a82ed0b1234e46d140178172005c06d80d90665027600b80db01b202e419980170e9218443078161034e16743cb858908f202746d78f2f084d02760b081a70b3a1d2400b858908f21e5c308860f013a007c0f884270c22183c0b081a70b3a1d242c48479003e036c35a8f2b0bc20b8c300813f05da34e43fa877f02bd04fe30581a7286e084200bc0db01b21d243068161034e167479583df027e3af400b8ce6827f515c67340db81b60c8c05c40db8f4602e406c83e10e92069c12583bb1e563de412d859d02c2178406d8567202e) (ReplayFast.packedGroup 6 0x7419780fd01ea03e42a2821b016611b41158233046210bc00f824b06f20cfc24086db01e205e40a68797069e038c38544818cda49fa236c5450166007407a821b099e08b427386530da61944178848d0012007424085bb003211b43d587b90aba1e12273c545016603f424244cf81fa151424484e9090e1804242c7950db512062a2857b09121392059c0f501f21a2c34480b2803b0edc1978545003a42542358039805e052a00ec6e90d6603d407c821b0462007c071837903d2007435183b70072138419f8dbd215a095c24082050a5215b43ce85a4890303f42a2817b0b4a1ea43ce86df09022dc48cb83651a611206242884684af05dc8f24039865e1514978801d04361acc07a80f90462007c071863b065e151401c82890295038e1c583391ef900e607a80f9003e07a42bf857d0d461acc01c818f1efa08142b6834f1b5203c43b786d30cb500e62bf857d0a8a3fd42dd86df0cb64b2c15b401d81ea0edc35186b30c760cbc07e80f90a8a086c01c80b3099e42b400e8257005e0a24042824125d6038c0bc83c385e242dc645438580162de2071d097065e03f43d58411082a009c07193d104a7094c539425781f200e407a8545065e095c91680b284af151419784e3029502ce861821b003e0ae41c240398a8a0cbc01c8089215a13840a540398a8a139c2dd832f076e086c01c86dd088e19b491b848104de032407a814480730edc31d854509ce090435e85bb065e086c01c85850b0e09bc06480f5028a35b46d380b30dbe196a059c3b70c7616fc2dd85b70d46086c12b876880730edc31d85bb0d66086c01c84810dbe48da01cc54509ce16fc2dd85b7065e183432b8039019203d405984090f220f0a273c5bb0b6e00d41c2c03d09cd00e62df85bb0b6e086c120801f06f20a8c01c8ff5067e084201cc21b031e00e47be4379870a0de47be4481856e11ec3ae43878c4612043228662866f37ec9d140258bbe3f3429c84ad21a244fc09380e5004a4ca215fc2bf066d007615f801c859f0afc1c341c3859e070a2d4c2bf0e85169e15f912281af0afc06b42cb8596070a07bc0f7038502e605c81c280db0afc036422f845e070a0adc15b0385162e6c381c2864b0c940e1457b90a6070a146c28d0385002600481c286930d240e143a7874e070a2b5c2bf103515a649a81c280bb0afc02e45659146070a11dc2bf0475156e15f8b048ab30afc5f14557857e1f9a2a9c2bf2301153e15f918483e70afc0f94549857e1ef2296c2bf0bed0bce15f82f28a570afc7e24529857e1dca286c2bf0d41142615f918c887f10fc0e144fb8cbe070a22bc457038513d672f81c289df154c0e142c18582070a030c061038504ae09581c2845308a40e140198032070a0e0c2bf03810e4e1c981c289db43cc0e144d7857e226a26ac2bf29b1132615f8bf6898b45fc0e144c3857e537a25fc2bf0e4112f615f912089670afca6444ab857e41a219fc2bf067d12969b281c2894325ec0e14499857e443a24bc2bf2311116e15f845a850f0a1c0e14493857e5002246d4d10385122615f8e36890f0afc81b447f857e410223eccc3038511b69bc81c288d70afc9214465857e21a2100c2010385111e15f9182888b0afc8c34431857e4472217c2bf1b21105e89c81c288030afc80a43ff857e44221fdc2bf23a10fd615f90a687d342ac0e143e5857e3c0a1f0c2bf1b990f3e15f8d92878b0afc69b422d845a070a120c2bf0481034e06981c285bb0b740e142d585aa070a16cc2d903850ace15981c28197032c0e1422b8456070a11ec2bf047908e615f823887831a940e143298652070a191c32303850ede35b81c2874b0afc36040dd857e0372177c2ef03850e6e35881c2846f08dc0e142e585ca070a066c0cd03850ac615881c287031e3c0e14369a752070a1aec6bf0385034606881c286b7168c0438f06867b1444315857528450cde09c8d9c803b252400e4333a49e1a4a02ac57d0b0a160c02a42cf84560f641c640c7993e319c1678c88804b009406340f7804a03da05cc02501710c9601287f482fb00940be431f804a43ea111c025044506c601281b08603009424342f1804a52ba176c0250cb90b7e0128548820b009408242c1804a10ba030c02500c1053e012814e8573009479342b7804a2b0214dc0251b6d0a1e012922280fb009403e427f804a3fda13ac025256909be0128f9084d300949204265804a354a12bc0252561085e0129392840300948fd41ff804a12620fbc0251b5d07be01290e2838b00947a14199804a3b020c7c0251db905fe0128ede82f300943a2414d804a1d92099c02510f1049e0128d7681e3009430e401f804a007a072c0250a8a177c9a4402787c6009a054c129233a053452740278f5229b43d487a517561ea4013841508222eb400481c316ca078488b8b4a804f00240e187a9002a009c2079249024e03c405487dd01ca41fc5b241278bae1dec45580a901e3286c55a8f6516cd02a63b38ab30faa3222013c5d70f5200545d6842b0e9e02a4455877b0012070c2eb874f002a1ea405488ab0ef21c343ee869501ca07dc0ae802681cb002487881c28153042c7128e9912610056012801506561e7c042813329ca002407280a9025210ac13781a306d205dc71a818f003e52b444381488153432407287a50f5202a45d580090386))))) (q (q (q (ReplayFast.packedGroup 6 0x51407d85a100cd051607d80210a6a051405587e10c06363c22e414581f61f44021832905de3cc496040fb8042010c05585350b3e0a446c791dd0b6a0b1437186df11023f9c1904043804200ec29a8dff0086167c23792070a5e00dc05f90f925c24af205fc6e30a4d010e010803b1bfe02ac00085350086176c25680bf006e03ec97782db284a0b5c3718131853e20cc51a40fb81a210bc8ed4043804200ec843879d015610b429a821f1b7e33f407d87a31b1e04c480080430df2454427f842f0402019c2d081a123f216243988643020a10a2021c0430a6a008401d80ab19fa363c6ff8145019a00cc23f84bf1de2019a0a2c0430a6a008401d80ab19fa363c3d180fb1b7e37fc000805b00ce16840d081cf27061c643989089149503de0008a6880cf00045328a6104362432010c7a3114e008429a847f0a0a019c361874f061a341a033c79d12ad0086000879d14ea090c3d1803b046208142378001085a14d410f86d9144e2994530823313120084160929f01ee216c5348d5123f2243c5254021807610b43d186d90002090c53285d3040a11bc5308a2711d6239c118847508ee119c29a821f13aa165c0fb8df51e8a294c52a82b105660084525817f03e203bc076800113aa3d1452a8df514a629842cb819314ca08cc4c485d30e9e23ac47385830b0a05fc0858e2527da3d3c7c786c50d92078c39c8067028a29a2033c5d302da217442c87bf1162019c3db8f6310ce489a0b6c44b0b2e174c848855502da4f120bfc345104e215421a83bd02fe01541c0890c83ef000410f8311146a07dc17d942d27da079c4138855110a2954a018a530562292c1ec812709de063c53441f78e9e000410f93c91f4e1fac08587f314a6199c41388c328061e2c52586c307b2141434880b103ee13bc0458a68828b063c6548563028904460888bc284a70a3436f8d4902ee0f2a119c3150465090e102857d25c508ce073851b188d08c629a823101621b9c2824231840a0c8c19483090f4600ec3ce8231080601541de8957085a1b6400084351312209c0858e251f1e15e47248a26846310b4214422d845a0bba102c5350a0616d42f885350a0e1b9c2cc859f1afa00ec10281491f5600045328a6114d2086e2258c98840b00040578989062a2012057c001144d00ee3d188a7040a4c7429a85a1034602dc08080e11b1e3c3c000879d054e29d44c48a69062a00ec20d8a531d32244445f8a4b100247e4182805b048a375451a403b800214d46c78a6914ca3c3c4c485a10be216d40d180af058a298401d83dc840b229c3ce8f0f000210b429a82a714ea26244ea83150e9e33a452981af040a02c40ba8e4b20f2209c36187ff103a38942828501058a0fdc79480e10b06298419a8579060a3ab412183bd07750816000879d14ea1d3c78789d513120c5467480f98836294a023c04701f1012e0258fe28177322405d8c1083ff334c0368c15006e3d520fec6870c5e0e920f4c47503d107de14380f10ce21be20f4c66d1fad013e050804f003d070e0118386835b07dc2064121824231c45e841a980020efc5294147870a297a090cc710241049e1a281c282470d141ed838c823f00041e689d4811f1bb4249814680970d843d98312808b0114482808e808b0114025411d8016297a08dc10b10e21fbc42692450ade3e0208cc7090edd04564e089af089626c2088c11b022a2ee2023c119008d03e608e8123023d03d61cd8287024e1c2a071c1e7277a209c4908e8481af209c414810b1c4a382c70d86288133002c525404798e204740888c20807b16544ea4039a9ae106c8a0401d8c1612bc0ff4007800e13ec2a2801d065e0f3c01c803d28b235cc3e6403d803a0cbc1e786ef260900e600e832f079e151410d81ad03521bbc04c401d800e151410d91d3028e052401e8545000e00e410d801d04220f3c05987cc807b011c15c401d8a8a051c064801c807300d40178144803b474ca75400781ea00741db800709ba138c351863b0bbe178c2ed85c301fa03e42a2821b00720cbc99590ad029600bc144824101ae0cbc01e40d7865e05e42d283c28073001c00e84e3076e18ec2a285531e1100762a2801d01ae00e41e784e9026211144924039800e177c00e80f901ae00e42ed85b501fa03d410d832f046608c4137801f083e0de412b83fb04961b3c19f84df221642b42d282f1114211ec32682a281af007400385df0a8a035c26f83cf0f720cbc97840d78072151407c80070bc600742ef85db0b8603f410d84e9013204c406b854f088a1804301893681af03f48568257007b1eac84b8415004e10440618252807300742a2848909d2121c09886030c6a133c37c401d81ea086c246803d04de001c2ef87b901a20ca42f185db0496007401c841f286d00e606883290496007424685450d1a1be43c98490803b00243d54007803a00e400380b301ae0024194857b091a03442dd84af1b4a092ca1b8205083e0e2c00c916481af007401c8007016607a407e8545079e08f427481fd0c0218d409884850df102ce31d823d076d00e607a80f90a8a086c00f82b9007a13a43778545043603e415c80f50072007a00ec0f501f2151410d801d0166007c01e809881670074197854501661be431a80d70532001c120845681af03e407a801d045608c410d801f03d2035c15a822a8167) (ReplayFast.packedGroup 6 0xec3eb89d480770114688403780764bac2c0821103d616f42a091c923a63d846c787a9263a043c2ed805d0dde1bd405987cb09ca012c04a883505c24cec01b84631ff60e5413b860506bd017608b811300ba00ac1db84e508c608bc05040b38b7a1bbc19187cb01721392050c10f012a017c31c8bf080bb043c089805d0fa501e636a8d571ed23b5422981050e09017e08780d50002245201dc05f021e00ea03bc84716e100ee2a085db007601e47b7403b807635f42be92ea807702842a080b3095a176c03892090dce1b7c01d840100ee0b42059c5410b3e357423780bf094637fc24740798dbe476a03bcd8f02b5011625685db0089004e1b0801280bf01dc3d1805f0f522dea03bc7a3114e017e3ce805f00020c2c031406587b60c8c11580770491018e53a8857144e299c3a7819e80bf1ea43ce8b7d16ea2a8452f874f03b63e942bc871a803f01e47e5801e805f017c0178835009b1d3c026402f805e1e7400085db1e1e360c04d8a3500020c5c4288bf10dce215c600405f8e9e00040578193016620d41e880c111ce23ac1a0831715d612dc3f8882901ae018c39d815d0b56078c0f28e0b00be01944288dd10ef61edc534869910cd03061db80d10bb64bdc05781930e9e00047d28a66816702bc0c98001146a26247b083d1063a3ab4423402f8a8200bc1db8fcb0f3a000404d809524a228d46ae874f000210b41e8877710ae0e7a026c0010099026e003847c809b2f944c4402f800228d402585db0a820c5c1e8804d005e026c37780f50272470c15f409b862e00042a084b90bce343465f82270166334c8548c1f0dbe344c2498113188a026c27980c10c2a148a059c5411a1a12e406386df0dd213846898d0f027a342a017c0010bb615040178553079e0a5422d80b304d613a427284b1057e3154534404d8bb6150468286f50dde347c690804d079e13a415681411a7212aa026c1111991012e081804d01f6012c4e68a2906fe1ea41f98a47062e341466486f50dde09dc68f8d210223065c1699059184d012e07d804d02061ea402583f31992089451a40fb8bce1e74147404d8f46040c00483f3022203ec22881890e620dc4525873103120004484945f009903ee081847d001203ec08a81210c0e25e403788e481f7040c23e87a30a8200241f980011b1e03ea090c10308fa245408ac10308fa025400483f300962fd2088c10308fa3d8404a800907e6012c2a084b90bce1e741478d1d1992346c5fa862d0a4a181c241949c8207176c2a08da502060edc2b284c509d213946ab82e1006a23e425786f9047e1e7417b41039b4a169c1ff84e881f7012c398809528be03545fc40f589d611fc16340d58d5217d2021d2fd06ee010a05cc03701a901361f9804b18b60dc40b78a4680870f24503403b8f52008452f87a300422dec0108aa1007600843ce8b7d03b612b429a874f136a3f3c81387dd0fe604b446185650f161b0ca12403b8f5200844da8535008616842f885b51b1e1ea43d1803b00421e7436c8b7d16ee2a845b98a5f0e9e076c05e933728fa0a140ba8b710562481c93c8fda80871ea43d180210a6a363c17e86d9136a2a845b98a5f140e423c05e816907ad00ee3d486f50f4600ec021804d24121ba4146404d8dc60132033c3db1639013629a885a808707f40ff403b8f46008429a8fa1007611fc22384bf08ee11bc3e884b31a2e141402386dd136226dc08a869d1a5500ee01d8fa10f46008429a879d0bce087c021804d005e1b8c6ad8091079501367d080210a6a011c4da40438ce60a6411580130085011e0238bd102420442021ca5b14b2260c023943080771e8c01085350f3a087c055810300a23ee401d822b0086040c02892090c6a0c0414d84288087166437e403b8a6a02ac08180511f7250dc904840b24f218d47d087a30042087c01d83a70eda0a4c05c864b111a0c042d082fd030e493a01dc59f1b1e47ba010c13123ba008402180670a6a02ac01d80fb085a03d408180511f721f8490486f5051a18d4a1b804d25de1e8c3ce80e10002051405c866d0c9a1ddc2d088ad106a0f440bf4145885a0a4c14b822b028a0d4c214414586721bfc8b1413181f6008429a803b0156010c03385b50dc6509207dc021015600ec021806724f2481c29a92ef0f3a03ec09882a3077a000453a898918d2289a098c001106a057c423943314c903ee29a8021015600ec021806724f2481c08180511f721f84977800106460b5451a800102d6057c423851b14c903d601080ab0a6a00ec0218067020601447dc87e125de49e400082d905ba1ba409840438086008405585350bb612b41c981c11edd019e0218021015614d410f80fb01ea04d46bf814506521e8c033932b02961ed2033c0fb026a03d46bf8066828b03d437a802101560fec07a80fb026a35fc021821f02d904d629a8d8e81eb14d46c7814501f6010c01080ab000214d407a847f085e1f840e084bf0c061be42be8585026a0cbc0338ef103aa49d453083650f7503d60a280fb00860084055821f065203d416e841722a205b63d1814b800210b429a879d0296019c0cc91f901ee292c36c8a7514ca243c53040f58652051407d8043004202ac29a821f07d2162c177816d029617c42da86df227e1404143858300ce06648fc83550e6203d20bfc00113aa10d445b80ae82db)) (q (ReplayFast.packedGroup 6 0x8ec074854908fe029c8a382a9065a02fc37886e10dd6141412f8c9b157e2b0a002c00301ea02fc08782d7005600cc0e640038552002403680bf061e030400182410c061f8405280e480070aa4004806d017e08ec07a809901d2043c00180052412020401a87e1008e182c12c84b481830704002835880db0aa43cf87a5018202641548009017e03d408780f700da031207bc2a9017702ec004406da10e305417c806c818b03a4154869301862cb42c680c481eb0aa400480e901ea421c05287e10c06121c063832d0a920aa404c8009018e0cb421e86f504be110207ac2a9001202fc18780e50382001423586ef0175039600480a704760cb464440998132039415440e985521ea4154812901cb113c52440d783b609f485a40bf854202fc58e40c5944629341d18a4481830a3c52440bf817e1e7c525828f002a002c0948442817f0a844ce87a9017e262c4cf800b130102fe150899d017e1e944d140bf817e267c15087a9133902fe150899d21fa4fe44c040b98b2a091c9e340b78952143c079811b04164e342bb84f6816711447318cbd08aa1c7c25780f0815f144c9cd91428143164c710401d8c06007204fc36102e5025e191822e80d70bcc004406787be019a032c6b90315018e3b8821280bb14b4004405b85c607ba027c21d009d01561e0843e809b1f84004404ba1520b92022d21705c500ee110870301e100de2d18136805f03cc366819e8043334c177400d805e00340258d8e801b1e8c21686d90f0e00045348045009a027c0008045144e00ec474874f005e168401b87870032016c0d383db068a01744c4888309ea039c03185350042019400685bb0b7e1dac02a834d042e140414382370dce0b42006c1ad081a003498585bd284a1b9c36f824a80cb16dca74405d868a0f6c0d391f9000223a42d0842d0a9a3b0c6fe90111bd217c403b802d033205742db9091035a216445782b080b7000451a8045144e294c0e98372809b00045348045144e00ec474874f005e00dc3d18787003201348fc805b14a63a6445d8e0b256e08ac19184ed03ea26241468fa70dda1b7c07080e90796299a02dc3e70002289c47485a10032069ca2d8dd51312039c441806304560c8c03285350042094c93582e4809b00ec0008a27085a05d4026945b241a2622026c001144e10b40ba81e71cde294a022c03b005e00dc3c38001085a013402d828100ba22ec333804480b700ec00088e90e9e00bc2d0878709960f6c46f8de900b600b445d8f8f0f161cdc0a7885680b70004474802f007616841ed8133131237a40ae88df099610b40268175034600dc2e9874f0f0e00643338e0b256e390c74f870d0d2a03148488a610a8e48ac05b90f7063e016c11a8a6710ae1b9c2888d3080bb000451a828103a6230c4188eea809b00ec0d1802f006e1e1c000842d083647240f68a5301c23a6445d88bd117e199c73c8801008a28d40e9824506220e741828307066a0a9c3618857081a14d4826404583460f9ca3782cd1f3a01da017c037008a1d3c01d85a1000210b401785d90be214d42a38a67089a01da017c0450002292c01780370ba600ec2d087a30e6229a40a18911121e294c53081a70a8e34cc2888a671ed21cdc6fc402f806e01142e9803b000210b452589891e6229a4488890f14a62984a2d835b02ba00ba01dc7a3114e22b401d80010e9e013447388eb1496047c94e884314d202bc0d78f311312385c12a83150e6e15e45338ead245e2982026c03b0002292c9f58a528077000401d89d4809716642ec80190a9a1bb42a386f7139e0b44095812519a500ee01b80450ba61d3c01d8787000210b400c804b00ba3cc40d7806b111223a44c48175062a01349729079146a1c343618857064608bc0f482ed196d01ae02e841b00950176000803b008a02bc0c9874f1f4a04d4533404b80763cc4022874f0002294c4c4831519d1011621687a30db100ee3d1842d0db2000401b803b01ee012c41a89d507b21d3c2e6842d00ba05d402292b71c863a7c191822b0e1a1a54193839726760bba022c00113aa1d3c3c388ab116a042c7128831012e1e2c51380451c96262202ec5910e9e2224093822902ba059a025c00113aa03dc1e885910e9e1e1c00087b1104e20ac0858e251ce23e3c3c585790d8606fc37d88511312011451393c901c23b9c42b40459e1e215a01dc00114d21e8c21686d9006e00043a78a531d3222ec70592b70002294c4ea873d078e065474c88c3102a0e8419a941d117a39c445d86670b222214233874f006e10b467481bd037e057402c8267069228d4386902315f6298201bc00100322992017c74f1c050066017803700321ea44da40198bb61ea4022802f007606d43ce87a30db2297c3a7801900962a846c193111e1e01dc17e8b750b1e11a402e8b5512be207c8a1405d9e1e106c8cb87c31671012e01787a914be1e8c36c80450e9e24ec01d81b50f3a179c0c9886505fa166414786af030605d407288a4808b00bc3ce87a916f900be3ce800114ea012c01d87a3036a10b436c802f065e2a44022404b800200dc4c44045806e00640af403b8f5200ec0008037008a45144c440458f5222b401dc037036e281a01bc7a9263a00dc50380371ec215043d4931d00ee3d84087806b19362f3c28a804516e900de98e8541006e00047b0810f108e) (q (ReplayFast.packedGroup 6 0xb8c10e822100120d74103801b01a61e5c04782bd01060e2468a8428805b0fbc03e82e680371e5c0aa815729ae003c1ae82070196034404781070bc600241ae820701a2055c0aa94d7011e0b44191801b1daa1dfc3738527005a05dc025402d80be2f3a00dc15302aa006c0078091005a474c29e90d700f2149a047c009084d020e4bb818680d707140a687aa805b00b40e4808c80bb21ec518404d86d6028a023c211075a109201dc0a718c100d604c8bdd006a0ee45ec403584f609c2019c18508320632013c60d0c0a07141b440238afe404a00ac71f0e4a03c2002c03b000a421c011803b000a029410f843b0012031c6df84ab0f520054003803307ea013402386030c16184c34786910d1a153c0be80350d264cec8988155099a05241fd840f082604342938a0b002a009c06180c103b100d62ef817b081244b2019c03b000a10ec00480c71b7e00d402e806b00660f3c11c82cf12360cca02ec00900760014052843b018e00d40268603048201741c88403092d0176004803b0876031c00280a5009a1a443478613043e36fc06e85b90a19011e0048047009a0f140634023800a00ec21d800901aa001401d843b0012029402686030a9e0a243468c8a800b00ec21d8009056a001427084db0972322466d8c67190232646b98023179e0a240b2402399361c740b284830046096c1458c9d0c46070c2908a8b194213c46c2403b88760024a5d8009087600ec041800500ba023c3d486ed0812177c02380ab01c9023e004843b08ca020a01dc0090876020c047843b0012020c36f803a811f10ec0474083993e020c64440e582260ba206ec4af0c06170400e85df0e59035684380c681332f7413c80988167166c05984510cd611c2067c36714d10336066822c81932dcc0008a64818b1c9438f801701e102ee23c83b280df3564155405f80be03544be88e5000201bc303405b8e02016c00b873281530f6c1c7402b87d600ac10a8002814f029c66e826117d9029e13d826317c1028e1c78002813309b41418bd4806700d4019409386c64a02040c84d09f901f61f7800107d901a615089e680c729d40058bac805702fc193815706d6000a002c005001200ac34387a5074a18ec21d80ba805700ac01dcca1210a0bd46404033801209041f1823c80571a0400286e10012094431d87a5074900160048033182a0cfc09c86df000a35cc1448302800b002460a8033027200ac2ad84390dd21e942d4856b01ba04ec00a84d50986001420a84111c6a348c90c80990b021614049923521d6452c24d40338066002460a8d73065600d406e86ed121500ce00484c900c61e942b585a9006600ec20a800480671a1c10780f1006618dc05f403b80121e9460a833100c6135400286ed121605241f08411041a02fc8f1803a80c7421c21e94e119ee0022025d089000500a61ca83750005001621d80090632012c00287830f521ba403480290c2215ac81284e309c2028c04080c900fa15840c78389014e018c126829c814f097402994c680fb1ea40348319000a1e0c01490250876012c004856b09c6138405180810f3e032406786e90dbe37442b3857d0afe196c03e806311fe09ca03ec61107c6325c7eb838d00fa0d2c2154063946a2b7453f806315c5028e0c0943c810301a401483190dda10ec02580050f0600242b584d3227e138481286e903961e7c3d48081081e10ec0048557093206cc0538f6b04e6028a053c3e3053a06e42cd86568147454c17f8f6b093e2ef44ca851313250206025856b0c1a182c3b781f31b7901a618c879f0f52001431b87830e1a10ec004804b0e621cb4040870109c601a425e8439233501a600a869300d204a4061836c80d329b45d58343143100a621d800906321ea40028783009600a401d872300d2029c15b406988760c64004804b000a1e0c3d480290076028c00a879f015201a40628a1b14e22ebc55a90af0fd642d2062c00917561d3c536934f156501a618c80050f061e7c004843b009600a401d80a3002a1c34094869503b201a453a8063157102a600a80a88147002460a87230012156415b403b8c6e43ac80d8dbd0b5100a621d80090632001402585b90b7e028c25e80c5005218dc351803b08720e32062c04b182a0022051c43b00120c6437681cb0f3e1ea400286370dbe1e0c386804b0d2a03141d29255002a02a40518bab175a2acc2e9874f0eea22ac7128e1d1696103c9298b648147028c2df85bd0b72002428c850f01ba1424a4a857d0a022e02054cb9517262e5c55380a9142103163d48319000a00243c1843b014e0adc3918028814f0b8c478896911d2018c4b0400588720c64002843b0096002460a86a309c2138c3d2879f014e0e5c1c784bd080e0462053cc150006029c1b884191eee14aa05fc39706e2000a002c005017e10e41cb40bf800a1ea421d800900960c640198439071e1e7c36f87a50dd202fc2b585a909ae031460e83b102520a7412e8adc818b103c90c8436817f032435180bf080e10146de40c187fa29d205fc11902a1001621d8004814f0d841b58dbb06e1027e22f808c8133002404f8003183a184c2d487690012081c1688331182902062d4923480db0a84523400385521ea400140478d0e0132001c2a900060c24842400380060aa4002c0290011000e1548439000a0aa40048003065a) (ReplayFast.packedGroup 6 0x26d49ff8871021600fc0708208807f001425693ab250a1b0c9f68b7c807700144a08a5e807300142858021002a2a8201ac2eb007d0086002801d136a3c3c0a34015800a00744da801500563cc4002801500561e745be87a30db21d3c00c8029003a26d452f80cf01ae281c38a8a6b0ad21bd41f24015800a297c0ed8203052211bc00e89b5027e005471e8fd90f5e16d42dd802901c21e5c36c882d140e168c29d80870e2a2ce424e866f0d7605e43f5904b09221ba437a90af019e108c0d082cb015900560028b7d000a297c9fc8b7b03b60a44237801d136a04fc7688f37140e05d42d18ec7010e1c5424e80090cd609a4224801506a62ce48258eb5033a21fc0678f2b119d0056002813f0e1a005419b80ce803b001452f813f004200ac0a38aa103b600d401c850b0a3a147c01480111fb22df49fc902716f6042c0598871003900e60028021028e2a840738a5f190600aa01ac0050042051c55080e7021e00ac52f802d0212145c61b80350a7a00a408d8940806b00140168a5f0042051c550802b0a2e13045be80110b2644dc3cb87e902ea4b0c59c4021800a0084016801900521e8c3ce86d916fa1d3c19e4021804200ce00c8028804300140878a5f097202f429a8d8f019e0a14008859f23ba11bc2da85010a0643e436f86e30dce220482b8641004100b6002869b14cd00ae002880880530014064400784560c8c1f38085054a037c12b86f30581000e5cd84a5000e10c40014027804e007c002879d16f1009e00f80050239007e00080110f3a29b400f82c319224fc200fc011003e1e740008a6d0b92164ca1c800500020c44004830d0612004400f879d14da164c96988730cce107c0ba84a1012e4e9c9fa81fb14ca1a5438683bd019a11842108a53002e496c03689d504561fe475f8a68803f000400dc79714e5005e0d481ba8023001403b400f800a21c42a5800114da04fc9698d430bd61b6406785c701662992005c86302bd002600280da8007000c35991b48007003c005835d05a2002400c83230dea3fcc0088003002e024c1ab825f0591005e00480030f2e10941d490cc802300243cb800f06ba0b442128ff30dea1b9c191800b040e034c068801b071a00a47be83db075e0eac3bf8011064a023426c80d880234fdc0088016803700243cb800f06ba0b4421286f50dce002c1038221068e0ea41d883b5064a02fc3bf93f7002f4a34132400f801e0af40058009002e0df4a6b81ed0036048c9b4401b86ba1d8c00482d1001e0af400b837d00321b9c9fb94d703da081c06885bd0e4e1ca40058707003615fc2c085a50a4e1e5c19186f5197a240c08494dd032203c406c802d17be30bc01d401b857a003c394801706fa535c0f6835d040e034400485bd0ec6034c06582d127ee007c1f883af07561bdc37a84f90036027c038802d01b232ec42f827b1859007e1ae832305a1006e3b181ad003e09d200bc35d05a2178c10380d100160af400787070e4e0e34022834b064a005c20283450ec613342e082df09a2006c37a800908f2126c191809500be010c5e6401f88f21624029865a80370d74103800f0ec6178c005838d080a17042688707057a1c9c02282df099a0b441a58325002e0d1439480d30012006c00f86e729b9007e2c09059009e127c63e87990b49006e1ae86f505a1005e2028045034a07440e682df00921b9c37a94dc801f1d8c005835d040e034c1718017001e06b41a8801b05a2002419183ea803b350c0674017857a1c34005835d040e03441688009002e009c00e801f28fe00aa00fc009003d00ae0368069054226744848e231511007601382bd06ba081c17183250016034c168803323c23fec015801c8067009c15e835d040e0b8c192800b05a200248a094d700664ebc2d1900b07d500ce15e80d306ba3fec015c6f70f99009e15e800b0012009c8a090cd0551009e1ae82e3057a002c3b182d1004e0564062402780120aa4a3f801f86460fca00ec09d003751fc001401783da00e2005c35d040e034c00d803300160b8c0c68db9002e0af40f6801d29ae031444f401780160d7410382d100360064069818d1b720c8c00f859d00ca0b8c0048369004e00ac00b806a803f00241ae877f0f2e0b8c37393f7018a1092005c0190066006c1ae82d1040e0024005813f06d20d7437b82ad1e420af43cb80d300120c9400f804706f6014421280a91f26157c0c3401f864a01bc1b4835d0dee0ab43af86f51e420af4191804d183a007c22c855f0176018200fd33b059201cca33400b8e520d7438682d1064600cc0ae800900b6002c02e803300120d7410380cb01a6057400d870d0e52012c019835d040e006c192806f01a6020c0d1838307120b4406586f70dce1bd43bf93f704ea01cc01a801f04220fe43e6403588f20d7410380d30036020c3cb8009006a365c12783f90f9a535c212407386de04bc01a406f895a11dc080927c80b7201c0a3404b8022204c005887b11c100ce1ae82070036012c19280d30bc600cc02d806f01060e2491583f880df00243cb82bd084d016e0018db100de4222019c35d05a20c8c0258009040e006c0698079031a36e400180330b3a019403980c500b60562039c3eb00e501e63cb800906ba1bdc15687cd22fa3fca025c04b043a0044004835d040e0344168832301b23dac0e389448097)))) (q (q (ReplayFast.packedGroup 6 0x29d4002802b0022164c00980010f2e1b6496988710216008407080e7003e2622010c0050026000481f935b02ea1074529401f800e00b429c80110dae4eec01485191955006600280130002001c016813f1c3e24ac9f680cf10e200544608de5279e275400c80e71312006c008859311964b4c00ec02914e6129401280e302e9006e0028007005a14e42ce8013000204fc2378715010e0a4483e804504d200240ef8f3d14a5006610582090ae639a200ac78d0f1615c484e4007802600042788007002a00140098001003200ac00380f30f2e1b642e4801b003a05d420e8a5326b6042c438913d003e004200ed03f17d2079c3a988990fd5006e00380f3003200ac00e85c90036004400f88710216082c91e915a803f00140098001003200ac00380b7005204fc6a1801f25a5007642788490fe621c4157401b8a2641b200cc79d0026000400384f1002b215c53a802f0b620082003c4f10026000400a88570f3a13c40098001002a215c00d802b09e2004c0008a27002a215c0138019003a00a42e3850f0bda21f44188007002f0bec219400780260004513801509e2215c00c802b004e0074014850f0842171c2f6887110923e042b780050056171c2f6887d106221cc7058013000204fc5298f3d0012107c0ba8e4b002e489492d89890542001c4ea40238ce6004c943802329460b0a00cc02b0026000400a8a2709e2215c013850b0a960b0c075819b1c9500560098001144e005401880190056152c29e82c3005203ac0fc4031802600045138015006200ac00c801d0052143c3ca8d30803b00140158013000204fc3cb80330db200e47318dd1003a1c340ae89d5278e02e44398a531c16390c20d817480730014067802b1a8621f441880130002392c9de809b131100c600280130002289c00a80190056018c1ea8029006600c47d88037a94e1cf407c8174806700140098001027e17242e28a730166033a018c8c11cb63894009802b0002018c1ea80290062145c4c48033007a17aa019c0050056004c09f801d019e16340074031800a004c000813f209e17a400fc0cf007a007629f8030803300ac0098011003e144c2c98063015e44d42f7401580260004006c00d0f3a29d2009c005003a26d40098015154215340a34015800a005401680f30026142c00e89b514be15342a585450056004401485cb0b264e1403a4013800a00540168a5f00322df48cb8013028e00cc55040138f46004a019c1db004303cc017915b0e3616b43f78575010100663cb8013800a008400c81a70db20054016801d136a297c0198b7d232e1d3c01b85e7228a004c0148d8f00ce033c76181d7002100de0028a5f0056051c4494033800a00640da802107321b6400a802d14be1e740158147154203cc0198175207e1fac08587df1d76382c4388d43008100ce20e8020803300140108a07006e1e7400280370db20054016801d136a297c5be874f003200bc0148aa108363cc40ba8033019d00de0028036806707846cd4021800a1b6459c803300720064014803f004200cc01d403f800a00744da86d9167200cc01c8d8f019e00a40108a070b220054044803f16fa465c3a7902308ce1f0a01fc0330f3a00e201dc005167200e42cf800900860fc49319114807300145038037802a00b452f802b028e191c5504033800a2ce400a802d003a26d452f813f006600ac0a38aa101e61aec08d802908e6033c29f942f002100ce0028b390db200744da813f1b1e451406780290042021c0198aa1119a088c01b83ea8067001400a802d14be076c079833b0fd64a5c3ce874f16f900860028015005a00443ce8cf516f90056002801d136a297c0108aa1006600e400a85370076281c8a2802925be177436c803f00922ce402680e106761fcc4618e9900950136002853725be16d47d785030022119c2c7902900971e745be4049800a2c7429b91450b4215440d3806722aa3b0c7d59043002100fe2a883610e2e1cc4699403b800a00744da80150a6e00e452f80211542076c0c990b502d21fac3f687df0cce39c4a48831b11de02d422480590a5e004484880290bb6398200ac005006600ac01c904f10e6199c438810b00422a8452f858d0fd22ce400e89b5127224f429c8015007e00440148f950432112c0b4817102c62c7450383db00761fe407680ef0fa21eb4692881707a500e60028021154200744da8039002214cc00a40478a6611bc0228747036101162cd807f1f7d00e600280cf00660084550801d136a297c01c929f0056172c2c985e90fd22ce402287970db2107478a8174808b001400e89b50072281c94f802b0b2600cc52f85cb0bd221c4085802115421fa459c81db027e2df49fc820916f603840b0925302ea07742a193ec807300140108aa10066297ca4d8005003a26d494f802a806701143ce8045006600140108aa116fa01142f380390022142c52f81db003a26d409f87a30db2004c58e8047140e168494f85f1019e16d42dc858f00922ce48aa8de9035601ec0ae827f0796424436188551c4a4f52024c74f033a40a439e88f2808f001402280211542142c3d186d90e9e297c2ea81db027e42d4a158f5b266e1fac08580cf167250a42cc85d9107e05d425384bb00aa022c89f83d7113a03c2022c0390022142c01585190b2600a401fc00514be008455081db003a) (ReplayFast.packedGroup 4 0x294c41887cf00460022001c005002600040058a27000e00b407e801700c614e4015800f0022164c00c8467000621c443a887d1c4a20c400e8175294e4ef43618329246e02c433c401d800e00b400980012092106c4ea8a530e7a3f42001c0050b26001c0168013000204fc96988cb14e600a40128002803300142c980130002001c01680fd092a141c01486c30b8e232c28c88712136389401b400f800a004c0008007005a03f400b80630a7200ac09f846f00ae4a2490f859b008a00f436182f10e6e49dc00740178f5e009a005c0050056004c00080190d86007c067800b0f2e1b642e4801d1312008400885930bd621c443e810b1062005a010c0050f2e1b640098001000e00b409f846f0f5e011c2cd80e114a632bc15d80099e7a002200ec02b000e00b40738021021621c49f88f1b0037004429380288017001400f80cf0056004c0008a750016004c4958001003a00bc2c9803d0036004200ec005000e00b40098001027e17242e3801c805f004c2f5802f10e1007e01580130002350c438801f14ea00be422892e803f00ac6a1887d106221c408580190026005e00b80208033001400980010056001c016801914ea1b5c00f87af0a4e038401487970db2008415d810b10e2350c9698f1b019e00f400d8988803f004c000802b0032)) (q (ReplayFast.packedGroup 3 0x5c0318d4310e221cc43a887d1c4a210441e8831001205d40f6841b14a6387474c873d1e7a16b43aa875714e61e3444586c30d9200a47738011089619a428c84c70e1a1a543128d590cc216d49e680a08013350c43e883110ea20f44388e25002600042c68007005a23ac47394a71e521b0c36286c90aea1ce4773905b002200a422586690142146424586210cc20a0c7754003802600040058a2700060b0c004806300562374003802d118621f400a93f11e361b0c00d4009800a04fc00980010016289c00182c30056001c01680270dae005c2378fd910da14c42cd80ff01c200a42da851d1e3600d4210887d0602) (q (ReplayFast.packedGroup 1 0x400680050006033c0158d431c5e004c000800b144e001c016800901fa392c1614009800a00ac00180cf0b8a004c000800b144e001c01688eb11ce) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32567 : (runProg 6 (evenMask 217) (s32567,get4 s32567 0) p32567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h60 h64 h78 h80 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u95 := (R (R (R (R (R Z7362 u16 16) u30 30) u31 31) u80 80) u94 94)
  have good : Claims4 f s32567 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5009 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1492 u31 31),(R (R Z6853 u30 30) u94 94),(R Z1492 u31 31),(R Z1492 u31 31)⟩,(R u113 Z2506 113)⟩,⟨⟨Z181,Z3767,Z181,Z181⟩,⟨Z1008,Z5206,Z1008,Z1008⟩,⟨Z1849,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z1849,Z1849⟩,(R u113 Z2708 113)⟩,⟨⟨Z344,Z4306,Z344,Z344⟩,⟨(R u23 Z1164 23),Z5487,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2043 u111 111),Z7633,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u113 Z2924 113)⟩,⟨⟨Z501,(R Z4755 u78 78),Z501,Z501⟩,⟨Z1342,(R (R Z5799 u60 60) u124 124),Z1342,Z1342⟩,(R u107 Z2230 107),Z3189⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5056,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1617 95),Z6976,(R u95 Z1617 95),(R u95 Z1617 95)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,(R (R Z5274 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1887,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z1887,Z1887⟩,(R u120 Z2762 120)⟩,⟨⟨Z369,Z4466,Z369,Z369⟩,⟨Z1239,Z5624,Z1239,Z1239⟩,⟨(R Z2072 u56 56),(R (R Z7737 u30 30) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2979⟩,⟨⟨(R u107 Z542 107),(R (R Z4835 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1383 u31 31),(R (R Z5851 u60 60) u124 124),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u107 Z2275 107),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R Z5097 u78 78),Z934,Z934⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7086 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2558 113)⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨Z1096,Z5346,Z1096,Z1096⟩,⟨Z1956,Z7428,Z1956,Z1956⟩,Z2785⟩,⟨⟨(R Z400 u80 80),Z4592,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1278,Z5687,Z1278,Z1278⟩,(R u120 Z2089 120),(R u107 Z3037 107)⟩,⟨⟨(R Z591 u16 16),(R (R Z4891 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1415,Z6734,Z1415,Z1415⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3357⟩⟩,⟨⟨⟨Z150,Z3719,Z150,Z150⟩,⟨Z992,(R (R (R Z5162 u60 60) u78 78) u124 124),Z992,Z992⟩,⟨Z1780,(R (R Z7294 u16 16) u80 80),Z1780,Z1780⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z300,(R Z4166 u78 78),Z300,Z300⟩,⟨Z1133,Z5411,Z1133,Z1133⟩,⟨Z1988,(R (R Z7503 u30 30) u94 94),Z1988,Z1988⟩,(R u120 Z2870 120)⟩,⟨⟨Z462,(R (R Z4698 u60 60) u124 124),Z462,Z462⟩,⟨Z1307,Z5741,Z1307,Z1307⟩,Z2197,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z628 45),(R (R Z4949 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1447,Z6793,Z1447,Z1447⟩,(R u109 Z2361 109),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5020,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u95 Z1506 95),(R (R Z6892 u30 30) u94 94),(R u95 Z1506 95),(R u95 Z1506 95)⟩,(R u113 Z2510 113)⟩,⟨⟨Z186,Z3793,Z186,Z186⟩,⟨Z1018,Z5237,Z1018,Z1018⟩,⟨Z1858,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z1858,Z1858⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z350 u87 87),Z4346,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1201,(R (R Z5496 u60 60) u124 124),Z1201,Z1201⟩,⟨(R Z2048 u111 111),Z7647,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1349,(R (R Z5808 u60 60) u124 124),Z1349,Z1349⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z5075 u78 78),Z908,Z908⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R Z7003 u30 30) u94 94),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1044 23),Z5290,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u45 Z1892 45),(R (R Z7384 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2769⟩,⟨⟨(R Z377 u16 16),(R (R Z4502 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 Z1243 120),Z5637,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2077,(R (R Z7777 u30 30) u94 94),Z2077,Z2077⟩,Z2991⟩,⟨⟨(R u107 Z551 107),Z4847,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u95 Z1387 95),Z5862,(R u95 Z1387 95),(R u95 Z1387 95)⟩,(R u45 Z2300 45),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,(R Z5122 u78 78),Z970,Z970⟩,⟨Z1731,(R (R Z7139 u30 30) u94 94),Z1731,Z1731⟩,(R u49 Z2591 49)⟩,⟨⟨Z277,(R (R Z4040 u60 60) u124 124),Z277,Z277⟩,⟨Z1102,(R (R Z5360 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1965,(R (R Z7444 u30 30) u94 94),Z1965,Z1965⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z404 u80 80),Z4624,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1284,Z5697,Z1284,Z1284⟩,Z2093,(R u107 Z3045 107)⟩,⟨⟨Z606,Z4903,Z606,Z606⟩,⟨Z1421,(R (R Z6764 u16 16) u80 80),Z1421,Z1421⟩,(R u45 Z2332 45),Z3392⟩⟩,⟨⟨⟨Z158,Z3737,Z158,Z158⟩,⟨Z996,(R (R (R Z5180 u60 60) u78 78) u124 124),Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R Z7301 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z309,(R (R (R Z4178 u60 60) u78 78) u124 124),Z309,Z309⟩,⟨Z1144,Z5442,Z1144,Z1144⟩,⟨Z1992,(R (R Z7522 u30 30) u94 94),Z1992,Z1992⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z472,(R (R Z4722 u60 60) u124 124),Z472,Z472⟩,⟨Z1315,(R (R Z5750 u60 60) u124 124),Z1315,Z1315⟩,(R Z2204 u105 105),(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),Z4982,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1456,Z6801,Z1456,Z1456⟩,(R (R Z2457 u16 16) u47 47),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z5033 u60 60) u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u95 Z1601 95),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R u113 Z2514 113)⟩,⟨⟨Z190,Z3811,Z190,Z190⟩,⟨Z1027,Z5252,Z1027,Z1027⟩,⟨Z1866,(R (R Z7340 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2726 113)⟩,⟨⟨Z354,(R (R Z4360 u60 60) u124 124),Z354,Z354⟩,⟨(R u23 Z1206 23),(R (R Z5507 u60 60) u124 124),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2053,(R (R Z7656 u30 30) u94 94),Z2053,Z2053⟩,Z2953⟩,⟨⟨Z512,Z4789,Z512,Z512⟩,⟨(R Z1356 u94 94),(R (R Z5825 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2246 43),(R u128 (R u95 Z3241 95) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,(R Z5082 u78 78),Z923,Z923⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z7056 u16 16) u80 80),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨(R u109 Z1925 109),(R (R Z7402 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2773 120)⟩,⟨⟨Z382,(R (R Z4542 u60 60) u124 124),Z382,Z382⟩,⟨(R u120 Z1247 120),(R (R Z5650 u60 60) u124 124),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2081 120),(R (R Z7784 u30 30) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z558 107),Z4860,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1397 95),(R (R Z5872 u60 60) u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u45 Z2311 45),Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u87 87),(R Z5133 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,(R (R Z7182 u16 16) u80 80),Z1768,Z1768⟩,(R u113 Z2612 113)⟩,⟨⟨Z289,(R (R Z4112 u60 60) u124 124),Z289,Z289⟩,⟨Z1111,(R (R Z5379 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1976,(R (R Z7456 u30 30) u94 94),Z1976,Z1976⟩,(R u120 Z2816 120)⟩,⟨⟨(R u1 Z423 1),(R (R Z4664 u60 60) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1292,Z5707,Z1292,Z1292⟩,Z2155,(R u45 Z3113 45)⟩,⟨⟨(R Z614 u80 80),(R Z4912 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,(R (R Z6773 u16 16) u80 80),Z1430,Z1430⟩,(R u45 Z2336 45),Z3418⟩⟩,⟨⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z1000,(R Z5186 u78 78),Z1000,Z1000⟩,⟨(R u107 Z1818 107),(R (R Z7310 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2667 120)⟩,⟨⟨(R u23 Z319 23),(R (R Z4242 u60 60) u124 124),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1149 23),(R (R Z5470 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1996,Z7552,Z1996,Z1996⟩,(R u120 Z2882 120)⟩,⟨⟨Z477,(R (R Z4726 u60 60) u124 124),Z477,Z477⟩,⟨Z1322,(R (R Z5758 u60 60) u124 124),Z1322,Z1322⟩,(R u43 Z2213 43),Z3158⟩,⟨⟨(R u109 Z664 109),Z4995,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1464 u124 124),(R (R Z6820 u30 30) u94 94),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R (R Z2483 u80 80) u111 111),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5048 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1608 95),Z6947,(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R u113 Z2518 113)⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1031,Z5262,Z1031,Z1031⟩,⟨Z1879,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z1879,Z1879⟩,Z2743⟩,⟨⟨Z360,(R (R Z4458 u60 60) u124 124),Z360,Z360⟩,⟨Z1213,Z5606,Z1213,Z1213⟩,⟨Z2060,(R (R Z7703 u30 30) u94 94),Z2060,Z2060⟩,(R Z2968 u60 60)⟩,⟨⟨(R u43 Z528 43),(R (R Z4810 u60 60) u124 124),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1360,(R (R Z5840 u60 60) u124 124),Z1360,Z1360⟩,(R u107 Z2269 107),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R Z5087 u78 78),Z930,Z930⟩,⟨(R u128 (R u95 Z1658 95) 128),(R (R Z7064 u16 16) u80 80),(R u128 (R u95 Z1658 95) 128),(R u128 (R u95 Z1658 95) 128)⟩,(R u113 Z2554 113)⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨(R Z1091 u87 87),(R (R Z5311 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,Z7411,Z1943,Z1943⟩,Z2777⟩,⟨⟨Z391,(R (R Z4577 u60 60) u124 124),Z391,Z391⟩,⟨Z1266,(R (R Z5669 u60 60) u124 124),Z1266,Z1266⟩,(R u120 Z2085 120),(R u43 Z3011 43)⟩,⟨⟨(R Z586 u16 16),Z4867,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u95 Z1404 95),Z6719,(R u95 Z1404 95),(R u95 Z1404 95)⟩,(R u109 Z2317 109),Z3326⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R Z988 u87 87),(R Z5148 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1774,(R (R Z7248 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2617 113)⟩,⟨⟨Z296,(R Z4126 u78 78),Z296,Z296⟩,⟨Z1125,(R (R Z5400 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1984,Z7480,Z1984,Z1984⟩,Z2830⟩,⟨⟨(R u65 Z449 65),(R (R Z4684 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1302,(R (R Z5729 u60 60) u124 124),Z1302,Z1302⟩,(R Z2178 u41 41),(R u45 Z3121 45)⟩,⟨⟨Z618,(R (R Z4934 u60 60) u124 124),Z618,Z618⟩,⟨Z1441,Z6783,Z1441,Z1441⟩,(R u109 Z2356 109),Z3434⟩⟩,⟨⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z1004,Z5196,Z1004,Z1004⟩,⟨(R u107 Z1830 107),(R (R Z7315 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2687 49)⟩,⟨⟨Z331,Z4262,Z331,Z331⟩,⟨(R u23 Z1155 23),(R (R Z5478 u60 60) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2020 u47 47),(R (R Z7599 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u120 Z2889 120)⟩,⟨⟨Z489,(R Z4733 u78 78),Z489,Z489⟩,⟨Z1335,(R (R Z5780 u60 60) u124 124),Z1335,Z1335⟩,(R u43 Z2224 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z693 u16 16),Z5000,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1488 u30 30) u31 31),Z6846,(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,(R u49 Z2495 49),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z5012,Z724,Z724⟩,⟨(R u95 Z1503 95),Z6869,(R u95 Z1503 95),(R u95 Z1503 95)⟩,(R u113 Z2507 113)⟩,⟨⟨Z182,Z3769,Z182,Z182⟩,⟨Z1009,Z5207,Z1009,Z1009⟩,⟨Z1850,(R (R Z7326 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z347 u87 87),Z4308,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),Z5488,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2044 u111 111),Z7637,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u113 Z2928 113)⟩,⟨⟨Z505,(R Z4758 u78 78),Z505,Z505⟩,⟨Z1343,(R (R Z5804 u60 60) u124 124),Z1343,Z1343⟩,(R u107 Z2238 107),(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R Z5060 u78 78),Z883,Z883⟩,⟨(R u95 (R Z1619 u87 87) 95),Z6977,(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1040,Z5279,Z1040,Z1040⟩,⟨Z1888,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z1888,Z1888⟩,(R u120 Z2763 120)⟩,⟨⟨Z372,Z4490,Z372,Z372⟩,⟨(R u120 Z1240 120),(R (R Z5629 u60 60) u124 124),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2073 u56 56),(R (R Z7739 u30 30) u94 94),(R Z2073 u56 56),(R Z2073 u56 56)⟩,Z2982⟩,⟨⟨(R u107 Z545 107),Z4836,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1384,(R (R Z5854 u60 60) u124 124),Z1384,Z1384⟩,(R u107 Z2277 107),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R (R Z5099 u60 60) u78 78) u124 124),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7098 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2574⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1098,Z5347,Z1098,Z1098⟩,⟨Z1959,Z7429,Z1959,Z1959⟩,Z2787⟩,⟨⟨(R Z401 u80 80),Z4596,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1279,(R (R Z5690 u60 60) u124 124),Z1279,Z1279⟩,Z2090,(R u107 Z3041 107)⟩,⟨⟨Z593,(R (R Z4895 u60 60) u124 124),Z593,Z593⟩,⟨Z1416,Z6736,Z1416,Z1416⟩,Z2329,Z3363⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨Z993,(R Z5166 u78 78),Z993,Z993⟩,⟨Z1781,(R (R Z7295 u16 16) u80 80),Z1781,Z1781⟩,(R Z2651 u56 56)⟩,⟨⟨(R u23 Z303 23),(R Z4168 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1140,(R (R Z5415 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1989,Z7506,Z1989,Z1989⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z466,(R (R Z4699 u60 60) u124 124),Z466,Z466⟩,⟨Z1309,Z5742,Z1309,Z1309⟩,Z2201,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z631 45),Z4950,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1450,Z6794,Z1450,Z1450⟩,(R u109 Z2363 109),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z5024,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u95 Z1507 95),Z6895,(R u95 Z1507 95),(R u95 Z1507 95)⟩,(R u113 Z2511 113)⟩,⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z1019,Z5241,Z1019,Z1019⟩,⟨Z1859,(R (R Z7337 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z351 u87 87),Z4348,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1202 23),Z5498,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2049,(R (R Z7653 u30 30) u94 94),Z2049,Z2049⟩,(R Z2942 u105 105)⟩,⟨⟨Z509,Z4771,Z509,Z509⟩,⟨Z1353,(R (R Z5814 u60 60) u124 124),Z1353,Z1353⟩,Z2242,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z5076 u78 78),Z920,Z920⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (R Z7005 u30 30) u94 94),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1056 23),(R (R Z5295 u60 60) u124 124),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1913,(R (R Z7385 u16 16) u80 80),Z1913,Z1913⟩,Z2770⟩,⟨⟨(R Z378 u16 16),(R (R Z4503 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,(R (R Z5640 u60 60) u124 124),Z1244,Z1244⟩,⟨(R u120 Z2078 120),(R (R Z7778 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2992⟩,⟨⟨(R u107 Z554 107),(R (R Z4856 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 Z1391 95),(R (R Z5866 u60 60) u124 124),(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u45 Z2301 45),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z971,(R (R (R Z5124 u60 60) u78 78) u124 124),Z971,Z971⟩,⟨Z1742,(R (R Z7174 u16 16) u80 80),Z1742,Z1742⟩,(R u113 Z2603 113)⟩,⟨⟨Z283,Z4062,Z283,Z283⟩,⟨Z1105,Z5368,Z1105,Z1105⟩,⟨Z1970,Z7447,Z1970,Z1970⟩,(R u23 Z2806 23)⟩,⟨⟨(R Z405 u80 80),(R (R Z4638 u60 60) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1286,(R (R Z5699 u60 60) u124 124),Z1286,Z1286⟩,(R u120 Z2094 120),(R Z3047 u124 124)⟩,⟨⟨Z611,(R Z4905 u78 78),Z611,Z611⟩,⟨Z1424,(R (R Z6767 u16 16) u80 80),Z1424,Z1424⟩,(R u45 Z2333 45),Z3393⟩⟩,⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨Z997,(R Z5181 u78 78),Z997,Z997⟩,⟨(R u43 Z1802 43),(R (R Z7302 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u120 Z2660 120)⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1145 u94 94),Z5448,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1993,Z7525,Z1993,Z1993⟩,(R u120 Z2879 120)⟩,⟨⟨Z473,(R (R Z4723 u60 60) u124 124),Z473,Z473⟩,⟨Z1316,(R (R Z5751 u60 60) u124 124),Z1316,Z1316⟩,(R Z2205 u105 105),(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z4988 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1461 u124 124),Z6803,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5039 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1602 95),(R (R Z6926 u16 16) u80 80),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u113 Z2515 113)⟩,⟨⟨Z191,Z3813,Z191,Z191⟩,⟨Z1028,Z5253,Z1028,Z1028⟩,⟨Z1867,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z1867,Z1867⟩,Z2731⟩,⟨⟨Z356,Z4422,Z356,Z356⟩,⟨(R u23 Z1207 23),Z5592,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2054,(R (R Z7657 u30 30) u94 94),Z2054,Z2054⟩,Z2963⟩,⟨⟨(R u43 Z519 43),Z4790,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1357,(R (R Z5829 u60 60) u124 124),Z1357,Z1357⟩,(R u43 Z2247 43),(R u128 (R u95 Z3244 95) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R Z5083 u78 78),Z924,Z924⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2551 113)⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨Z1077,(R (R Z5304 u60 60) u124 124),Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z7405,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2774 120)⟩,⟨⟨Z383,(R (R Z4543 u60 60) u124 124),Z383,Z383⟩,⟨(R Z1248 u87 87),(R (R Z5651 u60 60) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2082,(R (R Z7785 u30 30) u94 94),Z2082,Z2082⟩,(R Z2996 u124 124)⟩,⟨⟨Z559,Z4861,Z559,Z559⟩,⟨(R u95 Z1398 95),Z6713,(R u95 Z1398 95),(R u95 Z1398 95)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u87 87),(R (R (R Z5135 u60 60) u78 78) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,(R (R Z7193 u30 30) u94 94),Z1769,Z1769⟩,(R u113 Z2613 113)⟩,⟨⟨Z292,Z4117,Z292,Z292⟩,⟨Z1114,(R (R Z5387 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1979,(R (R Z7457 u30 30) u94 94),Z1979,Z1979⟩,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4681 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z5711,Z1293,Z1293⟩,Z2175,(R u45 Z3115 45)⟩,⟨⟨Z615,(R Z4916 u78 78),Z615,Z615⟩,⟨(R Z1436 u60 60),(R (R Z6774 u16 16) u80 80),(R Z1436 u60 60),(R Z1436 u60 60)⟩,(R u45 Z2337 45),Z3420⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,⟨Z1001,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2673 120)⟩,⟨⟨(R u23 Z320 23),(R (R Z4243 u60 60) u124 124),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1151 23),Z5473,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2006,Z7558,Z2006,Z2006⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z478,(R (R Z4727 u60 60) u124 124),Z478,Z478⟩,⟨Z1323,(R (R Z5765 u60 60) u124 124),Z1323,Z1323⟩,(R u43 Z2214 43),Z3163⟩,⟨⟨(R Z665 u78 78),Z4996,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1465 u124 124),Z6824,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2490 49),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3587,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5050,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1610 95),Z6954,(R u95 Z1610 95),(R u95 Z1610 95)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1036,(R (R Z5265 u60 60) u124 124),Z1036,Z1036⟩,⟨Z1884,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z1884,Z1884⟩,Z2751⟩,⟨⟨Z363,(R (R Z4459 u60 60) u124 124),Z363,Z363⟩,⟨Z1215,Z5607,Z1215,Z1215⟩,⟨Z2062,(R (R Z7734 u30 30) u94 94),Z2062,Z2062⟩,(R Z2969 u60 60)⟩,⟨⟨(R u43 Z530 43),Z4827,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1362,Z5841,Z1362,Z1362⟩,(R u107 Z2270 107),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,(R Z5093 u78 78),Z931,Z931⟩,⟨(R u128 (R u95 Z1660 95) 128),(R (R Z7065 u16 16) u80 80),(R u128 (R u95 Z1660 95) 128),(R u128 (R u95 Z1660 95) 128)⟩,(R u113 Z2555 113)⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1093,Z5312,Z1093,Z1093⟩,⟨Z1947,(R (R Z7414 u30 30) u94 94),Z1947,Z1947⟩,Z2778⟩,⟨⟨Z392,(R (R Z4578 u60 60) u124 124),Z392,Z392⟩,⟨Z1267,Z5674,Z1267,Z1267⟩,Z2086,(R u43 Z3016 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z4873 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,Z6726,Z1410,Z1410⟩,(R u109 Z2325 109),Z3327⟩⟩,⟨⟨⟨Z146,Z3713,Z146,Z146⟩,⟨Z989,(R Z5149 u78 78),Z989,Z989⟩,⟨Z1775,Z7255,Z1775,Z1775⟩,Z2626⟩,⟨⟨(R Z297 u78 78),(R Z4130 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1127,(R (R Z5405 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1985,(R (R Z7492 u30 30) u94 94),Z1985,Z1985⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z455 u105 105),Z4686,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1304,(R (R Z5735 u60 60) u124 124),Z1304,Z1304⟩,(R Z2180 u41 41),(R u45 Z3124 45)⟩,⟨⟨(R u45 Z622 45),Z4935,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1442,(R (R Z6784 u30 30) u94 94),Z1442,Z1442⟩,(R u109 Z2357 109),Z3439⟩⟩,⟨⟨⟨Z178,Z3763,Z178,Z178⟩,⟨Z1005,Z5202,Z1005,Z1005⟩,⟨Z1833,(R (R Z7316 u16 16) u80 80),Z1833,Z1833⟩,(R u49 Z2688 49)⟩,⟨⟨Z333,Z4274,Z333,Z333⟩,⟨(R u23 Z1158 23),Z5481,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2021 u47 47),(R (R Z7600 u30 30) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u49 Z2898 49)⟩,⟨⟨Z495,Z4741,Z495,Z495⟩,⟨Z1336,(R (R Z5786 u60 60) u124 124),Z1336,Z1336⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5002,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R Z6849 u30 30) u94 94),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,(R u49 Z2496 49),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z5015,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u95 Z1504 95),Z6875,(R u95 Z1504 95),(R u95 Z1504 95)⟩,(R u113 Z2508 113)⟩,⟨⟨Z184,Z3773,Z184,Z184⟩,⟨Z1010,(R (R Z5219 u60 60) u124 124),Z1010,Z1010⟩,⟨Z1853,(R (R Z7328 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2713 113)⟩,⟨⟨Z348,Z4318,Z348,Z348⟩,⟨(R (R u23 Z1169 23) u31 31),Z5489,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨(R Z2046 u111 111),(R (R Z7643 u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z506 u78 78),(R Z4759 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1347,Z5805,Z1347,Z1347⟩,(R u107 Z2239 107),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,(R Z5066 u78 78),Z894,Z894⟩,⟨(R u95 (R Z1620 u87 87) 95),(R (R Z6983 u30 30) u94 94),(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1041,(R (R Z5282 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1889,(R (R Z7377 u16 16) u80 80),Z1889,Z1889⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z374 u16 16),Z4492,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1241,Z5631,Z1241,Z1241⟩,⟨(R Z2075 u56 56),Z7748,(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z2989⟩,⟨⟨(R u107 Z547 107),Z4837,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1385 u31 31),(R (R Z5860 u60 60) u124 124),(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R Z2294 u124 124),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z941 23),(R Z5115 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7109 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2576 49)⟩,⟨⟨Z272,Z3999,Z272,Z272⟩,⟨Z1099,(R (R Z5349 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1962,Z7431,Z1962,Z1962⟩,(R u23 Z2802 23)⟩,⟨⟨Z402,(R (R Z4610 u60 60) u124 124),Z402,Z402⟩,⟨Z1281,(R (R Z5695 u60 60) u124 124),Z1281,Z1281⟩,(R u120 Z2091 120),(R u107 Z3042 107)⟩,⟨⟨Z599,(R (R Z4901 u60 60) u124 124),Z599,Z599⟩,⟨Z1418,(R (R Z6739 u30 30) u94 94),Z1418,Z1418⟩,(R u45 Z2330 45),Z3373⟩⟩,⟨⟨⟨Z155,Z3733,Z155,Z155⟩,⟨Z994,(R (R (R Z5169 u60 60) u78 78) u124 124),Z994,Z994⟩,⟨Z1782,(R (R Z7297 u16 16) u80 80),Z1782,Z1782⟩,(R Z2652 u60 60)⟩,⟨⟨Z307,(R Z4170 u78 78),Z307,Z307⟩,⟨(R Z1142 u94 94),(R (R Z5416 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1990,Z7507,Z1990,Z1990⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z470,(R (R Z4700 u60 60) u124 124),Z470,Z470⟩,⟨Z1310,(R (R Z5744 u60 60) u124 124),Z1310,Z1310⟩,(R Z2202 u105 105),(R u109 Z3143 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z4963 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1451,Z6796,Z1451,Z1451⟩,(R Z2381 u78 78),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u95 Z764 95),(R (R Z5026 u60 60) u124 124),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R Z1517 u94 94),(R (R Z6919 u16 16) u80 80),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2512 113)⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨Z1021,(R (R Z5244 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1861,(R (R Z7338 u16 16) u80 80),Z1861,Z1861⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z352 u87 87),Z4350,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1203 23),(R (R Z5500 u60 60) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2050,(R (R Z7654 u30 30) u94 94),Z2050,Z2050⟩,Z2946⟩,⟨⟨(R Z510 u78 78),Z4774,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1354 u94 94),(R (R Z5815 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2243 43),(R (R (R Z3236 u31 31) u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,(R Z5078 u78 78),Z921,Z921⟩,⟨Z1625,(R (R Z7053 u16 16) u80 80),Z1625,Z1625⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1057 23),Z5296,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1918 109),Z7399,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z379 u16 16),(R (R Z4504 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1245 120),Z5641,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2079,(R (R Z7782 u30 30) u94 94),Z2079,Z2079⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z556 107),Z4858,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u95 Z1392 95),(R (R Z5867 u60 60) u124 124),(R u95 Z1392 95),(R u95 Z1392 95)⟩,(R u45 Z2309 45),Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z972,(R Z5126 u78 78),Z972,Z972⟩,⟨Z1754,(R (R Z7178 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2604 113)⟩,⟨⟨Z285,(R (R Z4109 u60 60) u124 124),Z285,Z285⟩,⟨Z1107,(R (R Z5370 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1973,Z7448,Z1973,Z1973⟩,(R u23 Z2807 23)⟩,⟨⟨(R u1 Z414 1),(R (R Z4640 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5705 u60 60) u124 124),Z1287,Z1287⟩,(R u120 Z2095 120),Z3105⟩,⟨⟨(R Z612 u80 80),(R Z4908 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1425,(R (R Z6769 u16 16) u80 80),Z1425,Z1425⟩,(R u45 Z2334 45),Z3395⟩⟩,⟨⟨⟨Z160,Z3741,Z160,Z160⟩,⟨Z998,(R (R (R Z5184 u60 60) u78 78) u124 124),Z998,Z998⟩,⟨(R u43 Z1804 43),(R (R Z7303 u16 16) u80 80),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u120 Z2661 120)⟩,⟨⟨(R u23 Z314 23),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1146 u94 94),(R (R Z5451 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1994,Z7526,Z1994,Z1994⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z474,(R (R Z4724 u60 60) u124 124),Z474,Z474⟩,⟨Z1317,Z5753,Z1317,Z1317⟩,(R Z2206 u105 105),(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),Z4993,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1462 u124 124),Z6813,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5044 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1604 95),(R (R Z6928 u16 16) u80 80),(R u95 Z1604 95),(R u95 Z1604 95)⟩,(R u113 Z2516 113)⟩,⟨⟨Z192,Z3816,Z192,Z192⟩,⟨Z1029,(R (R Z5255 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1877,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),Z1877,Z1877⟩,Z2734⟩,⟨⟨Z357,Z4450,Z357,Z357⟩,⟨(R u23 Z1209 23),(R (R Z5595 u60 60) u124 124),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2056,(R (R Z7658 u30 30) u94 94),Z2056,Z2056⟩,Z2964⟩,⟨⟨(R u43 Z522 43),Z4792,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1358 u94 94),(R (R Z5835 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2249 43),(R u128 (R u95 Z3246 95) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R (R Z5085 u60 60) u78 78) u124 124),Z926,Z926⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z7061 u16 16) u80 80),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u113 Z2552 113)⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R Z1089 u87 87),Z5306,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1931 109),Z7406,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2775 120)⟩,⟨⟨Z385,(R (R Z4544 u60 60) u124 124),Z385,Z385⟩,⟨Z1254,(R (R Z5660 u60 60) u124 124),Z1254,Z1254⟩,(R u120 Z2083 120),(R Z2998 u124 124)⟩,⟨⟨Z565,(R (R Z4865 u60 60) u124 124),Z565,Z565⟩,⟨(R u95 Z1399 95),(R (R Z6715 u16 16) u80 80),(R u95 Z1399 95),(R u95 Z1399 95)⟩,(R u109 Z2315 109),Z3324⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u87 87),(R (R (R Z5145 u60 60) u78 78) u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1771,(R (R Z7229 u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z294 u78 78),Z4119,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1122,(R (R Z5394 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1982,(R (R Z7459 u30 30) u94 94),Z1982,Z1982⟩,(R u120 Z2819 120)⟩,⟨⟨(R u65 Z437 65),(R (R Z4682 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,(R (R Z5714 u60 60) u124 124),Z1299,Z1299⟩,(R Z2176 u41 41),(R u45 Z3117 45)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4918 u60 60) u78 78) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1437 u60 60),Z6779,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u45 Z2338 45),Z3432⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z1002,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨(R u107 Z1827 107),(R (R Z7313 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2678 u124 124)⟩,⟨⟨Z328,(R (R Z4244 u60 60) u124 124),Z328,Z328⟩,⟨(R u23 Z1152 23),Z5474,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2017 u47 47),(R (R Z7569 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨Z483,(R (R Z4728 u60 60) u124 124),Z483,Z483⟩,⟨Z1327,(R (R Z5771 u60 60) u124 124),Z1327,Z1327⟩,(R u43 Z2222 43),(R Z3179 u64 64)⟩,⟨⟨Z676,Z4997,Z676,Z676⟩,⟨Z1466,(R (R Z6839 u30 30) u94 94),Z1466,Z1466⟩,(R u49 Z2491 49),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5054 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1611 95),(R (R Z6962 u30 30) u94 94),(R u95 Z1611 95),(R u95 Z1611 95)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u1 Z213 1),Z3842,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1037,Z5266,Z1037,Z1037⟩,⟨Z1885,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z1885,Z1885⟩,Z2754⟩,⟨⟨Z365,(R (R Z4460 u60 60) u124 124),Z365,Z365⟩,⟨Z1218,(R (R Z5614 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2064,(R (R Z7735 u30 30) u94 94),Z2064,Z2064⟩,(R Z2970 u60 60)⟩,⟨⟨(R u43 Z531 43),Z4828,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1381 u31 31),(R (R Z5844 u60 60) u124 124),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u107 Z2272 107),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R Z5094 u78 78),Z932,Z932⟩,⟨(R u128 Z1669 128),(R (R Z7066 u16 16) u80 80),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2556 113)⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨(R Z1094 u87 87),(R (R Z5324 u60 60) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1950,Z7424,Z1950,Z1950⟩,Z2779⟩,⟨⟨Z395,(R (R Z4579 u60 60) u124 124),Z395,Z395⟩,⟨Z1275,(R (R Z5677 u60 60) u124 124),Z1275,Z1275⟩,(R u120 Z2087 120),(R u43 Z3018 43)⟩,⟨⟨(R Z588 u16 16),(R (R Z4880 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,(R (R Z6732 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2326 109),Z3328⟩⟩,⟨⟨⟨Z147,Z3715,Z147,Z147⟩,⟨Z990,(R Z5151 u78 78),Z990,Z990⟩,⟨Z1778,(R (R Z7263 u30 30) u94 94),Z1778,Z1778⟩,Z2628⟩,⟨⟨(R Z298 u78 78),(R Z4132 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1128,(R (R Z5409 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1986,Z7496,Z1986,Z1986⟩,(R u120 Z2867 120)⟩,⟨⟨Z459,Z4688,Z459,Z459⟩,⟨Z1305,Z5738,Z1305,Z1305⟩,Z2195,(R u45 Z3125 45)⟩,⟨⟨(R u45 Z625 45),Z4939,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1444,Z6788,Z1444,Z1444⟩,(R u109 Z2358 109),Z3451⟩⟩,⟨⟨⟨Z179,Z3764,Z179,Z179⟩,⟨Z1006,Z5203,Z1006,Z1006⟩,⟨Z1837,(R (R Z7317 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2693 49)⟩,⟨⟨Z335,(R (R Z4302 u60 60) u124 124),Z335,Z335⟩,⟨(R u23 Z1160 23),Z5483,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2022 u47 47),(R (R Z7601 u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u49 Z2902 49)⟩,⟨⟨Z499,(R (R Z4748 u60 60) u124 124),Z499,Z499⟩,⟨Z1337,(R (R Z5787 u60 60) u124 124),Z1337,Z1337⟩,(R u107 Z2228 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5003,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R Z6850 u30 30) u94 94),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,(R u49 Z2499 49),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z5018 u60 60) u124 124),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u95 Z1505 95),Z6889,(R u95 Z1505 95),(R u95 Z1505 95)⟩,(R u113 Z2509 113)⟩,⟨⟨Z185,Z3774,Z185,Z185⟩,⟨Z1016,Z5236,Z1016,Z1016⟩,⟨Z1856,(R (R Z7329 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z349 u87 87),Z4326,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R u23 Z1173 23) u31 31),(R (R Z5491 u60 60) u124 124),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R Z2047 u111 111),Z7646,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z507 u78 78),(R Z4761 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1348,Z5806,Z1348,Z1348⟩,(R u107 Z2240 107),Z3211⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R (R (R Z5070 u60 60) u78 78) u124 124),Z895,Z895⟩,⟨(R u95 (R Z1622 u87 87) 95),(R (R Z6992 u30 30) u94 94),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R (R Z5289 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1890,(R (R Z7383 u16 16) u80 80),Z1890,Z1890⟩,Z2768⟩,⟨⟨(R Z375 u16 16),(R (R Z4501 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u120 Z1242 120),(R (R Z5635 u60 60) u124 124),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2076,(R (R Z7776 u30 30) u94 94),Z2076,Z2076⟩,Z2990⟩,⟨⟨(R u107 Z548 107),(R (R Z4846 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1386 u31 31),(R (R Z5861 u60 60) u124 124),(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R u45 Z2299 45),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R Z5117 u78 78),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7112,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2579 49)⟩,⟨⟨Z276,(R (R Z4038 u60 60) u124 124),Z276,Z276⟩,⟨Z1101,Z5358,Z1101,Z1101⟩,⟨Z1964,(R (R Z7435 u30 30) u94 94),Z1964,Z1964⟩,(R u23 Z2803 23)⟩,⟨⟨(R Z403 u80 80),(R (R Z4612 u60 60) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1283,Z5696,Z1283,Z1283⟩,(R u120 Z2092 120),(R u107 Z3044 107)⟩,⟨⟨Z605,(R (R Z4902 u60 60) u124 124),Z605,Z605⟩,⟨Z1419,Z6743,Z1419,Z1419⟩,(R u45 Z2331 45),Z3378⟩⟩,⟨⟨⟨Z156,Z3735,Z156,Z156⟩,⟨Z995,(R (R (R Z5175 u60 60) u78 78) u124 124),Z995,Z995⟩,⟨Z1784,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z1784,Z1784⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1143 u94 94),(R (R Z5440 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1991,Z7516,Z1991,Z1991⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z471,(R (R Z4721 u60 60) u124 124),Z471,Z471⟩,⟨Z1311,Z5746,Z1311,Z1311⟩,(R Z2203 u105 105),(R u109 Z3145 109)⟩,⟨⟨(R u45 Z634 45),Z4981,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1453,Z6800,Z1453,Z1453⟩,Z2435,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u95 Z767 95),Z5028,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1599 95),(R (R Z6920 u16 16) u80 80),(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u113 Z2513 113)⟩,⟨⟨Z189,Z3810,Z189,Z189⟩,⟨Z1026,Z5245,Z1026,Z1026⟩,⟨Z1862,(R (R Z7339 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2725 113)⟩,⟨⟨Z353,(R (R Z4358 u60 60) u124 124),Z353,Z353⟩,⟨(R u23 Z1204 23),(R (R Z5506 u60 60) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2051,(R (R Z7655 u30 30) u94 94),Z2051,Z2051⟩,Z2952⟩,⟨⟨(R Z511 u78 78),(R (R Z4781 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1355 u94 94),(R (R Z5820 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2244 43),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z5079 u78 78),Z922,Z922⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z7054 u16 16) u80 80),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1067,(R (R Z5300 u60 60) u124 124),Z1067,Z1067⟩,⟨(R u109 Z1924 109),Z7401,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2772 120)⟩,⟨⟨Z380,(R (R Z4541 u60 60) u124 124),Z380,Z380⟩,⟨(R u120 Z1246 120),(R (R Z5644 u60 60) u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2080,(R (R Z7783 u30 30) u94 94),Z2080,Z2080⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z557 107),Z4859,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u95 Z1393 95),Z5868,(R u95 Z1393 95),(R u95 Z1393 95)⟩,(R u45 Z2310 45),Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,(R Z5130 u78 78),Z982,Z982⟩,⟨Z1755,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z1755,Z1755⟩,(R u113 Z2605 113)⟩,⟨⟨Z286,(R (R Z4111 u60 60) u124 124),Z286,Z286⟩,⟨Z1108,Z5373,Z1108,Z1108⟩,⟨Z1975,(R (R Z7455 u30 30) u94 94),Z1975,Z1975⟩,(R u120 Z2815 120)⟩,⟨⟨(R u1 Z420 1),(R (R Z4662 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1290,(R (R Z5706 u60 60) u124 124),Z1290,Z1290⟩,Z2097,(R u45 Z3108 45)⟩,⟨⟨(R Z613 u80 80),(R Z4911 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1427,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z1427,Z1427⟩,(R u45 Z2335 45),Z3399⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨Z999,(R Z5185 u78 78),Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z7308 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2666 120)⟩,⟨⟨(R u23 Z317 23),(R (R Z4241 u60 60) u124 124),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1147 u94 94),(R (R Z5461 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1995,(R (R Z7533 u30 30) u94 94),Z1995,Z1995⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z475,(R (R Z4725 u60 60) u124 124),Z475,Z475⟩,⟨Z1321,Z5755,Z1321,Z1321⟩,(R u43 Z2212 43),Z3153⟩,⟨⟨(R u109 Z663 109),Z4994,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1463 u124 124),Z6819,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3581,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5045,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1605 95),(R (R Z6937 u30 30) u94 94),(R u95 Z1605 95),(R u95 Z1605 95)⟩,(R u113 Z2517 113)⟩,⟨⟨Z193,Z3817,Z193,Z193⟩,⟨Z1030,Z5256,Z1030,Z1030⟩,⟨Z1878,(R (R Z7357 u16 16) u80 80),Z1878,Z1878⟩,Z2742⟩,⟨⟨Z359,(R (R Z4457 u60 60) u124 124),Z359,Z359⟩,⟨Z1212,(R (R Z5605 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2058,(R (R Z7688 u30 30) u94 94),Z2058,Z2058⟩,Z2965⟩,⟨⟨(R u43 Z525 43),(R (R Z4796 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1359 u94 94),(R (R Z5836 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2251 43),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,(R Z5086 u78 78),Z927,Z927⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7062 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2553 113)⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨(R Z1090 u87 87),(R (R Z5310 u60 60) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,Z7408,Z1939,Z1939⟩,(R u120 Z2776 120)⟩,⟨⟨Z386,Z4570,Z386,Z386⟩,⟨Z1255,Z5661,Z1255,Z1255⟩,Z2084,Z2999⟩,⟨⟨Z579,Z4866,Z579,Z579⟩,⟨(R u95 Z1403 95),Z6717,(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u109 Z2316 109),Z3325⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z986,(R Z5146 u78 78),Z986,Z986⟩,⟨Z1772,(R (R Z7239 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z295 u78 78),(R Z4122 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1124,Z5396,Z1124,Z1124⟩,⟨Z1983,Z7474,Z1983,Z1983⟩,(R u120 Z2821 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4683 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,(R (R Z5722 u60 60) u124 124),Z1301,Z1301⟩,(R Z2177 u41 41),(R u45 Z3119 45)⟩,⟨⟨(R Z617 u80 80),Z4921,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1440,Z6781,Z1440,Z1440⟩,(R u45 Z2339 45),Z3433⟩⟩,⟨⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z1003,Z5195,Z1003,Z1003⟩,⟨(R u107 Z1828 107),(R (R Z7314 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z330,Z4248,Z330,Z330⟩,⟨(R u23 Z1154 23),Z5476,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2018 u47 47),(R (R Z7588 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨Z488,Z4732,Z488,Z488⟩,⟨(R Z1330 u30 30),(R (R Z5776 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u43 Z2223 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4999 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1487 u30 30) u31 31),Z6843,(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,(R u49 Z2492 49),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5055 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1614 95),(R (R Z6973 u30 30) u94 94),(R u95 Z1614 95),(R u95 Z1614 95)⟩,(R u49 Z2523 49)⟩,⟨⟨Z218,Z3843,Z218,Z218⟩,⟨Z1038,Z5270,Z1038,Z1038⟩,⟨Z1886,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z1886,Z1886⟩,(R Z2757 u56 56)⟩,⟨⟨Z366,Z4462,Z366,Z366⟩,⟨Z1238,(R (R Z5622 u60 60) u124 124),Z1238,Z1238⟩,⟨Z2067,(R (R Z7736 u30 30) u94 94),Z2067,Z2067⟩,Z2978⟩,⟨⟨(R u43 Z532 43),Z4833,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1382 u31 31),(R (R Z5850 u60 60) u124 124),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u107 Z2273 107),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,⟨Z933,(R Z5095 u78 78),Z933,Z933⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7070,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2557 113)⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨Z1095,Z5345,Z1095,Z1095⟩,⟨Z1953,(R (R Z7425 u30 30) u94 94),Z1953,Z1953⟩,Z2780⟩,⟨⟨Z398,(R (R Z4580 u60 60) u124 124),Z398,Z398⟩,⟨Z1276,(R (R Z5684 u60 60) u124 124),Z1276,Z1276⟩,Z2088,(R u43 Z3019 43)⟩,⟨⟨(R Z590 u16 16),(R (R Z4886 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,Z6733,Z1414,Z1414⟩,(R u109 Z2327 109),Z3339⟩⟩,⟨⟨⟨Z149,Z3716,Z149,Z149⟩,⟨Z991,(R (R (R Z5154 u60 60) u78 78) u124 124),Z991,Z991⟩,⟨Z1779,(R (R Z7293 u16 16) u80 80),Z1779,Z1779⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R Z299 u78 78),(R Z4160 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1131,Z5410,Z1131,Z1131⟩,⟨Z1987,Z7502,Z1987,Z1987⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z460,(R (R Z4697 u60 60) u124 124),Z460,Z460⟩,⟨Z1306,(R (R Z5740 u60 60) u124 124),Z1306,Z1306⟩,Z2196,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z627 45),Z4942,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1445,Z6790,Z1445,Z1445⟩,(R u109 Z2360 109),Z3452⟩⟩,⟨⟨⟨Z180,Z3765,Z180,Z180⟩,⟨Z1007,(R (R Z5205 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1838,(R (R Z7320 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2694 49)⟩,⟨⟨Z341,(R (R Z4304 u60 60) u124 124),Z341,Z341⟩,⟨(R u23 Z1161 23),(R (R Z5485 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2041,(R (R Z7602 u30 30) u94 94),Z2041,Z2041⟩,(R u113 Z2921 113)⟩,⟨⟨Z500,(R Z4752 u78 78),Z500,Z500⟩,⟨Z1341,(R (R Z5793 u60 60) u124 124),Z1341,Z1341⟩,(R u107 Z2229 107),(R u128 Z3185 128)⟩,⟨⟨(R Z696 u30 30),Z5005,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1491 u30 30),(R (R Z6851 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u49 Z2505 49),Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32567 ok32567)
