import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s32276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072801) (lf 57349) (lf 57349)) (node (lf 8191075032088930599054) (lf 86871082516496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956087) (lf 1071979316391034894) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 8781442890692871716878) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143287027277830) (lf 3522871) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 116009885696042) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1071954578587369522) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955787) (lf 3277173) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449403407) (lf 15033417824) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929465414) (lf 1099008066416705644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 7231979457584931782704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 1004380791356112904) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 801728703997820940) (lf 134704470204565) (lf 134704470204565)) (lf 16846348531))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079192) (lf 7084324422609508073488) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 122606687879206) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 6272631656766815633428) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490135177) (lf 3522881) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416811) (lf 105565330604086) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 1004400585250062384) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 1098992669026058320) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686353) (lf 7600923336363444011038) (lf 16174686353) (lf 16174686353)) (node (lf 44535523156041) (lf 87970057486344) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 8560226103384309628990) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558581) (lf 1071979315988381704) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777863) (lf 7010528436916257636364) (lf 1777863) (lf 1777863)) (lf 134706483601589))) (node (node (node (lf 4630814725) (lf 3375385) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 16107372568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575585) (lf 129757338665068) (lf 12953575585) (lf 12953575585)) (node (lf 15101304993) (lf 90170691354660) (lf 15101304993) (lf 15101304993))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 138550948364346) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1062965522482430002) (lf 1679437) (lf 1679437)) (node (lf 197919140249672) (lf 7674728330355460833316) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 97317584773261) (lf 13087473688) (lf 97317584773261) (lf 97317584773261)) (node (lf 133603213631667) (lf 7527136367765052981292) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573265) (lf 7674611221371986198536) (lf 123709085573265) (lf 123709085573265)) (lf 132507192058063)) (node (node (lf 119307817394325) (lf 1135006073083625524) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276699) (lf 1004407179904008204) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 8707908114877520871436) (lf 6510288969) (lf 6510288969)) (lf 2023607))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (node (lf 11879637157) (lf 109961766567966) (lf 11879637157) (lf 11879637157)) (node (lf 125908377215173) (lf 1071972720797663268) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1044928582776586282) (lf 1990887) (lf 1990887))) (node (node (lf 918813498284261508) (lf 3211625) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686607) (lf 13422805064) (lf 3288686607) (lf 3288686607)) (node (lf 114912724033677) (lf 1044957721847988286) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 936842186350592042) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 864793391492759610) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 8707800026287440527368) (lf 1745107) (lf 1745107)) (lf 132507191877809)) (node (node (lf 12550627475) (lf 107215269642304) (lf 12550627475) (lf 12550627475)) (node (lf 8389091373) (lf 1004393985898496014) (lf 8389091373) (lf 8389091373)) (node (lf 1007699) (lf 6493992582353198022670) (lf 1007699) (lf 1007699)) (lf 16980598971)))) (node (node (node (node (lf 155655) (lf 1974497) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 102264245534736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341815) (lf 950352989795991572) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956932425629850) (lf 7674728318260832927758) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499207) (lf 3277113) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 1004410480452206634) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 114359947362360) (lf 15906709733) (lf 15906709733))) (node (node (lf 927820697673220230) (lf 3187075) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288702993) (lf 6715389548831227346974) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644899552838074382) (lf 6493884492663606050824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824868412175078228012) (lf 7674728336952530599984) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954862087250813074) (lf 1966243) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730988573316399126) (lf 1004393985495842824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 1044923083876270092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007157))) (node (node (node (lf 1597587) (lf 3293449) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 1080973871395962896) (lf 319523) (lf 319523)) (node (lf 864796144299327646) (lf 122607358967856) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1040479) (lf 9002749779680795328532) (lf 1040479) (lf 1040479))) (node (node (lf 2885787659) (lf 3227973) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 116560447045686) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 950367285326413872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 765702100364902436) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750792) (lf 878288798419763216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 32439284441139) (lf 9298023791147809767454) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523123217) (lf 1062937482117349384) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167116) (lf 8707908152260916215888) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282159239) (lf 131954482855966) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616408) (lf 116009215295500) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2023635) (lf 8707628891700623392780) (lf 2023635) (lf 2023635)) (lf 16443547829))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 7084387477402337886232) (lf 12148056197) (lf 12148056197)) (node (lf 1614019) (lf 1004393987374891044) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1062939682751217700) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 113262583201856) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 122608700391480) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 8707800041680603316260) (lf 15638257865) (lf 15638257865))) (node (node (lf 114909770817673) (lf 1135014318682636312) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061900174174208146) (lf 7600977387255553949740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724066449) (lf 7231916385199915925512) (lf 114912724066449) (lf 114912724066449)) (lf 131957436268750)) (node (node (lf 7969714099905612644488) (lf 918841538581725238) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 1044957718492545036) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 765699907113009166) (lf 14564368585) (lf 14564368585)) (lf 2023657))) (node (node (node (lf 10134610055) (lf 3244331) (lf 10134610055) (lf 10134610055)) (node (lf 15637815463) (lf 123155906297886) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 950356289538883622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 801737501433020464) (lf 1925315) (lf 1925315))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485351) (lf 16107798604) (lf 7449485351) (lf 7449485351)) (node (lf 130306960629957) (lf 1071979319612260414) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 8781505956480817807402) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 900825487046672448) (lf 7852171285) (lf 7852171285)) (node (lf 1744981) (lf 720654015100207116) (lf 1744981) (lf 1744981)) (lf 16175177905)) (node (node (lf 10551960965571011592206) (lf 109964250038344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389042221) (lf 1004399483456716814) (lf 8389042221) (lf 8389042221)) (node (lf 1007643) (lf 8560027918612425900046) (lf 1007643) (lf 1007643)) (lf 2072701)))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 1138821) (lf 1138821)) (node (lf 106113677910161) (lf 113259361976336) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341883) (lf 950367283447365652) (lf 8523341883) (lf 8523341883)) (node (lf 8389402717) (lf 8707908115977032499214) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432581) (lf 3195197) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578930204834) (lf 112162266251316) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135164195684672269221896) (lf 1044957720505810986) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 134151156957240) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 6863008537417445982238) (lf 12953460909) (lf 12953460909)) (node (lf 131405532717199) (lf 6493893499862860808200) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 8707800048277673082928) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1004399483054063624) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 6493992581253686394892) (lf 729111) (lf 729111)) (lf 13724936101522781798452))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 122608298491966) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 9002803822876323872788) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 3288702989) (lf 12214845494) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 1044957720908464176) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7231916400593078714404) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015053) (lf 878307490117713936) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031319405306755432466) (lf 7527082324569524437036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395921) (lf 7231862342004387381256) (lf 53331750395921) (lf 53331750395921)) (lf 9298226494919463764140)) (node (node (lf 10330428896601853558792) (lf 810742501865848876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405158271937314840) (lf 1004393985764278284) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826967) (lf 8707655913298387664908) (lf 1826967) (lf 1826967)) (lf 134705544077493))) (node (node (node (lf 11074183301) (lf 3522847) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8265042148516679974936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1004399484933111844) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 936839992696242214) (lf 942147) (lf 942147))) (node (node (lf 95117487743115) (lf 3490145) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 129756532932664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 8781442903887011250214) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638247921714299016) (lf 11543085091) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638579237) (lf 7379562419573154644020) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 7674647250169005228040) (lf 123709085524113) (lf 123709085524113)) (lf 16175194349)) (node (node (lf 972865490711117960) (lf 900827140340645946) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126004372998078618) (lf 1071979316256817164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843417) (lf 855771899660582926) (lf 1843417) (lf 1843417)) (lf 2056315))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 15637717129) (lf 98967589650476) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 1004407181648838694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 936845490254381104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301739535) (lf 3309933) (lf 5301739535) (lf 5301739535)) (node (lf 4228210727) (lf 16107814990) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132676) (lf 1062972120760156228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 8707800044979138199594) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840614172431630340) (lf 13423108168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 9298086860234290741312) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 7674485122781442850828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16174948529)) (node (node (lf 86441664369572064459407374) (lf 112163273293900) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205655862738988) (lf 122605076414478) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1810635) (lf 8781397854696597929998) (lf 1810635) (lf 1810635)) (lf 16980549853)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 123708011454617) (lf 138548129792016) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216672799) (lf 1071972719723921428) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 87970862792724) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 16107601972) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1071979318270083114) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1062957274937262148) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854089) (lf 3408255) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607917) (lf 7084387480700872769566) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297806) (lf 747685508200841224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 1098976173398360114) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893331) (lf 1597566) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 936823495659749384) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 8707601870102859120652) (lf 974871) (lf 974871)) (lf 16443662549))) (node (node (node (lf 2483134469) (lf 3178773) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 112160387203096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362543153) (lf 122609506451536) (lf 4362543153) (lf 4362543153)) (node (lf 1585320401457348696) (lf 1098959680723943444) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 113262180548666) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 1071979318672736304) (lf 13758980235) (lf 13758980235)) (node (lf 197919140266084) (lf 801730897383931940) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114909770817679) (lf 131954482741264) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816485367955) (lf 7527091331768779194412) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178595533) (lf 7674593206973476683784) (lf 132505178595533) (lf 132505178595533)) (lf 8523735143)) (node (node (lf 10330573028832560971784) (lf 837768497676632116) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3959840811) (lf 1004399483322499084) (lf 3959840811) (lf 3959840811)) (node (lf 9076798002143725928598) (lf 8707745985290935238668) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800679))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 98966650126366) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 1004407181514620964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 801734202898137130) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787525) (lf 3195235) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 116561655005256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 950367286265937982) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 7674638261661448142890) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 9297996782744185028662) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855446076609906966672) (lf 8560145008904202862600) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192074449)) (node (node (lf 3959676955) (lf 1135014320964337722) (lf 3959676955) (lf 3959676955)) (node (lf 4362559533) (lf 122606285078542) (lf 4362559533) (lf 4362559533)) (node (lf 1777817) (lf 1062937482520002574) (lf 1777817) (lf 1777817)) (lf 8523833451))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881714614408) (lf 109962706092076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503794375) (lf 1071972720931880998) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1098975076840013872) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600043) (lf 16107864148) (lf 7449600043) (lf 7449600043)) (node (lf 8707854107422429315212) (lf 1098994321514725456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 936845484885475376) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 13825064995) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 1008911878103760960) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771093) (lf 738678309214519308) (lf 134704738771093) (lf 134704738771093)) (lf 7986896947)) (node (node (lf 88521357582479) (lf 138554572824700) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244511) (lf 1044957718626762766) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 6567833601843698991118) (lf 2056415) (lf 2056415)) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 90117) (lf 2072769) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 94567664025616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 116009215361044) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 8781451897892126474254) (lf 2056395) (lf 2056395))) (node (node (lf 9740205143287027277828) (lf 3178809) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3959791659) (lf 16107536428) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 950363986388828202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1098976176351641650) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955783) (lf 3342709) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600015) (lf 16913399932) (lf 7449600015) (lf 7449600015)) (node (lf 100948774286038799349235726) (lf 5239505895649074839560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590604) (lf 7674701315354766327856) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 116009215262728) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 87970325921804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577880243))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079184) (lf 6715425569931664982032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309471) (lf 116009886548010) (lf 105015911309471) (lf 105015911309471)) (node (lf 1135030266232471756) (lf 6567779561946705330196) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (node (lf 128106595131529) (lf 116010288349232) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1062977066146562152) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398541) (lf 878285499884830736) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607889) (lf 7822284265248361283614) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 882793497022201864) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 8707800055974254477374) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282159251) (lf 918841536971112478) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 1004380791624548364) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023641) (lf 7231889365801174908940) (lf 2023641) (lf 2023641)) (lf 16980549845))) (node (node (node (lf 9463472261) (lf 3408153) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 138548666662936) (lf 12148121765) (lf 12148121765)) (node (lf 12953460897) (lf 130856850292846) (lf 12953460897) (lf 12953460897)) (node (lf 15101206689) (lf 882795697656070180) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217707533) (lf 3424599) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577771) (lf 12483280954) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 1071972721737187378) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145191) (lf 8560172045895129923620) (lf 16175145191) (lf 16175145191))) (node (node (lf 114909770817677) (lf 878301993096364056) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213598867) (lf 1080969475228434476) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595473) (lf 8560054936911655288840) (lf 132505178595473) (lf 132505178595473)) (lf 1080995317913796814)) (node (node (lf 119307280490633) (lf 878304194132918326) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610995) (lf 950367282910494732) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288921) (lf 666610813934665742) (lf 6510288921) (lf 6510288921)) (lf 16577880247))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 11208532105) (lf 112160789856286) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853765) (lf 1071979317867429924) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1062942981286101034) (lf 1892547) (lf 1892547))) (node (node (lf 7527046280383705464964) (lf 3260777) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485355) (lf 113263388508236) (lf 7449485355) (lf 7449485355)) (node (lf 130306960662733) (lf 1062965523287736382) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 1062942977796014122) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 131953878614074) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 8781587002582412951560) (lf 1728707) (lf 1728707)) (lf 16175177961)) (node (node (lf 12550627467) (lf 918844288233209928) (lf 12550627467) (lf 12550627467)) (node (lf 4362510381) (lf 950352989393338382) (lf 4362510381) (lf 4362510381)) (node (lf 679963) (lf 7010501416418004992014) (lf 679963) (lf 679963)) (lf 16846315707)))) (node (node (node (node (lf 155659) (lf 1974465) (lf 155659) (lf 155659)) (node (lf 88521357598865) (lf 105562780467216) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148511) (lf 1004396185324437524) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 8560172033800502018062) (lf 1810525) (lf 1810525))) (node (node (lf 10268778631) (lf 3309881) (lf 10268778631) (lf 10268778631)) (node (lf 129204227498123) (lf 102266661453876) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729259970569) (lf 950373881993625642) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 127554087092280) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394321764490) (lf 3219847) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477585) (lf 6862963501421172195358) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300615) (lf 7674476113383164837896) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944442740780) (lf 8560172052492199690288) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7822230218758660702340) (lf 1966147) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 950352988990685192) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1062937482385784844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329415253))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 105565935583390) (lf 122607493185586) (lf 105565935583390) (lf 105565935583390)) (node (lf 778271) (lf 765693304271880212) (lf 778271) (lf 778271))) (node (node (lf 2885804043) (lf 3260741) (lf 2885804043) (lf 2885804043)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (node (lf 8560262138234951729288) (lf 1004410480854859824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 7674611236765148987428) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605734408) (lf 810737552788455440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92484965266054652776169490) (lf 864777998329970718) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412305) (lf 1071944681372106760) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 8781695128555888640080) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6715326495144419672198) (lf 1134996726899245086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405158271937331252) (lf 122606285062156) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728663) (lf 7231916387398939181068) (lf 1728663) (lf 1728663)) (lf 16443416757))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 7379562404179991855128) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 950352990869733412) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1098968479770247204) (lf 876647) (lf 876647))) (node (node (lf 9887797121270329483274) (lf 3408225) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318390243469) (lf 116561118134336) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 122609505796152) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908967) (lf 8781587017975575740452) (lf 1908967) (lf 1908967))) (node (node (lf 114910844690577) (lf 107212585287704) (lf 114910844690577) (lf 114910844690577)) (node (lf 8929061901273685835922) (lf 1080976072298299436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085556881) (lf 7674638242969750470664) (lf 123709085556881) (lf 123709085556881)) (lf 131957436235982)) (node (node (lf 972865490711134356) (lf 1135014320695902262) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001260109995) (lf 1062965519932293132) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777877) (lf 792721504877281294) (lf 1777877) (lf 1777877)) (lf 2007273))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 16107421726) (lf 15637733513) (lf 15637733513)) (node (lf 7822338331541218279556) (lf 1004399485067329574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 96767761121328) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 4228259855) (lf 138552156323916) (lf 4228259855) (lf 4228259855)) (node (lf 121509793800333) (lf 1099000917376532542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 7674728333653995716650) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9298077853035035983936) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 6051171644292049518604) (lf 64327135043605) (lf 64327135043605)) (lf 132507057660081)) (node (node (lf 10551960982613777399830) (lf 927853686511222860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423172670513905708) (lf 950357387439915022) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 104576584825608356753915930) (lf 8707601871202370748430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389566573)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 123705863954577) (lf 116557896908816) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705567) (lf 950373880517230612) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 8781713106670514438158) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907717) (lf 3244349) (lf 9731907717) (lf 9731907717)) (node (lf 1053936882281627786) (lf 113261777895476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1062965521945559082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 936853186835775550) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 7084369466302363254814) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 7231763262812585050120) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 9002947953457562779696) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080579607) (lf 16912449603) (lf 2080579607) (lf 2080579607)) (node (lf 105015642742935) (lf 1004407179635572744) (lf 105015642742935) (lf 105015642742935)) (node (lf 778263) (lf 7231862344203410636812) (lf 778263) (lf 778263)) (lf 112434676543674628493180980))) (node (node (node (lf 2483101701) (lf 3293453) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 102264782405656) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 116011631378500) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 801722101290909716) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 7315267629) (lf 105565599039546) (lf 7315267629) (lf 7315267629)) (node (lf 5302231115) (lf 1062965522348212272) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 7674638258362913259556) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 900827137522073616) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 9297969755648862617644) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750363153) (lf 7674584199774221926408) (lf 53331750363153) (lf 53331750363153)) (lf 9298240007367613317292)) (node (node (lf 10330573011789929414664) (lf 878307491996762156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 950352989259120652) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 8781442889593360089100) (lf 2023623) (lf 2023623)) (lf 9298262528114529304756))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1080980469002698776) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 116009483042852) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 1062940782262845478) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787531) (lf 3514795) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 12885934144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 130856044576824) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 8781505954281794551846) (lf 16175145189) (lf 16175145189))) (node (node (lf 7674638256168252850316) (lf 11544059948) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557187621) (lf 1080969475765305396) (lf 3557187621) (lf 3557187621)) (node (lf 132505178546321) (lf 936823494652919816) (lf 132505178546321) (lf 132505178546321)) (lf 132507192107217)) (node (node (lf 1269787) (lf 918841538850160698) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 1098994316951322636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272217) (lf 882793497424855054) (lf 15101272217) (lf 15101272217)) (lf 8523849851))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815433) (lf 100067101294636) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 1044957720237375526) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044931881311469616) (lf 1876069) (lf 1876069))) (node (node (lf 2080497671) (lf 3342701) (lf 2080497671) (lf 2080497671)) (node (lf 2886000655) (lf 138552290541646) (lf 2886000655) (lf 2886000655)) (node (lf 8117504253868195217548) (lf 1044951125986181200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 8707908131370195288106) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645083369476) (lf 13423370312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 99517749035156) (lf 927847084810944576) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726246480931749908) (lf 8559928838321111941132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8892402629997261095088)) (node (node (lf 88521357615255) (lf 113262784921678) (lf 88521357615255) (lf 88521357615255)) (node (lf 1423205656265392172) (lf 950363984509779982) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 2056413) (lf 6494019603950962294798) (lf 2056413) (lf 2056413)) (lf 1139548161054703836)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 9664708624) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341855) (lf 116009483894820) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 936836693356052500) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268844169) (lf 3375425) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131685) (lf 138550545711156) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 1098994318964588586) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1044949473497514064) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833297) (lf 837756400565698590) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125265038) (lf 765699906710355976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 936853181466918968) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671562903) (lf 878296495940796446) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161174) (lf 1004417075240370184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 6494001588452941152268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662517))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 113259898847256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047669808) (lf 127557510103144) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 765702107344224292) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476885643) (lf 3539279) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 116560715481146) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 1098994319367241776) (lf 15772278987) (lf 15772278987)) (node (lf 1621353597059760200) (lf 9002812838871671652388) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 88520417976457) (lf 1135014318145765392) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213615283) (lf 819749698637578284) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 6494019600652427411464) (lf 114912858316945) (lf 114912858316945)) (lf 8523735119)) (node (node (lf 88520954929301) (lf 878307492533633076) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959775259) (lf 116007872430092) (lf 3959775259) (lf 3959775259)) (node (lf 6510288981) (lf 8781532961585907662860) (lf 6510288981) (lf 6510288981)) (lf 8523800631))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 100066161770526) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943859833552900) (lf 950373881590972452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 93469226237994) (lf 1876163) (lf 1876163))) (node (node (lf 112711552868493) (lf 3260771) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 123158724870216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 950373883335802942) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974505) (lf 8560081977201117233194) (lf 1974505) (lf 1974505))) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (node (lf 3825639461) (lf 9298023804341949300790) (lf 3825639461) (lf 3825639461)) (node (lf 8855446076609906933904) (lf 7674728314962298044424) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074417)) (node (node (lf 10671579283) (lf 918841539252813888) (lf 10671579283) (lf 10671579283)) (node (lf 8389140539) (lf 950349690858405902) (lf 8389140539) (lf 8389140539)) (node (lf 761931) (lf 1071944681774759950) (lf 761931) (lf 761931)) (lf 8523833403))) (node (node (node (lf 9739988966106397196292) (lf 3359031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 112161729380396) (lf 127554490237064) (lf 127554490237064)) (node (lf 13490512007) (lf 950356289807319082) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 97867272749106) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 3178869) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449436175) (lf 138552693194836) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898083468) (lf 1062977069569114216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 1044931877552980016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 13825065027) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 1135012667670364224) (lf 134152566636692) (lf 134152566636692)) (node (lf 134705007206597) (lf 747685508469276684) (lf 134705007206597) (lf 134705007206597)) (lf 8255332403)) (node (node (lf 105014166282391) (lf 16107724926) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956091) (lf 1062965520066510862) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 792711603501269006) (lf 1826971) (lf 1826971)) (lf 14093884494345342271550))))) (node (node (node (node (node (lf 155653) (lf 16980517089) (lf 155653) (lf 155653)) (node (lf 8191210140627843104910) (lf 98965710602256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 950349691261059092) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 1071934784022183950) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3211577) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 138550008840236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 1004407181917274154) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 104464342564920) (lf 7852564517) (lf 7852564517))) (node (node (lf 711647915559436422) (lf 3252619) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 1966206) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 720652915320127496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 8707718983484380266544) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 122606285029384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 882793497290637324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315699))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1008911880453030032) (lf 7084360451406527102992) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864796144299327646) (lf 122606956314666) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 738671706507608084) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3178821) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 112162400469046) (lf 3020251149) (lf 3020251149)) (node (lf 8560262142083443769540) (lf 122607358115888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1071986464424575084) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 10939924496) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564863632) (lf 8265006123018195828766) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523155985) (lf 936836692550746120) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307497500845) (lf 8707800059272789360708) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 950340894631034892) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 7674611223571009454092) (lf 1777815) (lf 1777815)) (lf 16980549813))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 10201579544) (lf 11611185285) (lf 11611185285)) (node (lf 106115624206496) (lf 134154579869812) (lf 106115624206496) (lf 106115624206496)) (node (lf 8302034753247350751392) (lf 936838893184614436) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 116011227922488) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 8707745998485074772004) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114910844559501) (lf 900827138058944536) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061901273753084066) (lf 864785694911365164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085556937) (lf 8707628889501600137224) (lf 123709085556937) (lf 123709085556937)) (lf 131957436268774)) (node (node (lf 119307817394313) (lf 878307492667850806) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 1004410478438940684) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 9002677718788222386190) (lf 5973286937) (lf 5973286937)) (lf 16577781943))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 113260301500446) (lf 15637733541) (lf 15637733541)) (node (lf 125908377247941) (lf 950352991003951142) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1071950180540858410) (lf 1892515) (lf 1892515))) (node (node (lf 918828891648401546) (lf 3309929) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259879) (lf 116561923440716) (lf 4228259879) (lf 4228259879)) (node (lf 121510062301325) (lf 1062972120357503038) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 1098971775351849002) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 12483584058) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 7822320312737077985344) (lf 3557072917) (lf 3557072917)) (node (lf 1990867) (lf 9002947931467330224136) (lf 1990867) (lf 1990867)) (lf 132507057856721)) (node (node (lf 837756402512576650) (lf 927851487487967304) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389140533) (lf 1004396184921784334) (lf 8389140533) (lf 8389140533)) (node (lf 1007691) (lf 7231862345302922264590) (lf 1007691) (lf 1007691)) (lf 16846250171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1843393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 109960827043856) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216705591) (lf 950356288330924052) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 8560226076996030562318) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370119) (lf 3326265) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167022219) (lf 105565196386356) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729796874249) (lf 1004417077522071594) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 129753110380600) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764486) (lf 3375485) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605713) (lf 7084324430306089467934) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967695) (lf 8707493781512778776584) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873101) (lf 8707746005082144538672) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087049461892) (lf 1966275) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 1004396184519131144) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 1071944681640542220) (lf 729159) (lf 729159)) (lf 68727329300565))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 94568200896536) (lf 417827) (lf 417827)) (node (lf 105565935550622) (lf 14161281080) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843423) (lf 9002776801278559600660) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 16107618358) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 950373882396278832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8560054952304818077732) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 878300893047848976) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319406406334308386) (lf 6862999537914772619308) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395977) (lf 6272631650169745866760) (lf 53331750395977) (lf 53331750395977)) (lf 8855504637150434525356)) (node (node (lf 1253401) (lf 1135014319085289502) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617616408) (lf 950349690724188172) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827015) (lf 7674638245168773726220) (lf 1827015) (lf 1827015)) (lf 139104664461525))) (node (node (node (lf 11074117765) (lf 3473695) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1004396186398179364) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 765703206855852070) (lf 942183) (lf 942183))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468941) (lf 127557509644344) (lf 59929625468941) (lf 59929625468941)) (node (lf 15638257865) (lf 8707908128071660404772) (lf 15638257865) (lf 15638257865))) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 918828890439909420) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 8560081958509419560968) (lf 132505178579089) (lf 132505178579089)) (lf 131407344877774)) (node (node (lf 972861642219094152) (lf 107214598553654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855786745484361882) (lf 1062972117002059788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 801728704132038670) (lf 14564368537) (lf 14564368537)) (lf 2007257))) (node (node (node (lf 13355835527) (lf 3244337) (lf 13355835527) (lf 13355835527)) (node (lf 11879620745) (lf 138549069316126) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 950357389050527782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 855780696961564720) (lf 1990851) (lf 1990851))) (node (node (lf 2080514063) (lf 3244397) (lf 2080514063) (lf 2080514063)) (node (lf 7449600049) (lf 13691240524) (lf 7449600049) (lf 7449600049)) (node (lf 130305886822541) (lf 950373883738456132) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 8560172049193664806954) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 12885450816) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 918839885556187200) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 6124958620587021942796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175145169)) (node (node (lf 10551960982613777399822) (lf 131955087138892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11658900736126495391788) (lf 1004400582968360974) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1827037) (lf 6272640660667535507470) (lf 1827037) (lf 1827037)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 123154966773776) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228309023) (lf 1062965520469164052) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 738678309751390228) (lf 8389369941) (lf 8389369941))) (node (node (lf 110510650499205) (lf 3277117) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913990596238000266) (lf 116560312827956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 1062972119015325738) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1071961175657136190) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 3359103) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686381) (lf 7600878300367170224158) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 7674485120582419595272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900154029) (lf 8707908134668730171440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691192343) (lf 16913031292) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 936823494854443016) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 7674584201973245181964) (lf 974919) (lf 974919)) (lf 13724936101521842143284))) (node (node (node (lf 4630585349) (lf 3375377) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 4362592305) (lf 122608701145156) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 9002812830075578630164) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3359055) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416781) (lf 109963645616186) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 1062972119417978928) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 8560081973902582349860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992841) (lf 918841536031588368) (lf 88520417992841) (lf 88520417992841)) (node (lf 100617462112403) (lf 6863008545114027376684) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858317001) (lf 8560027915313891016712) (lf 114912858317001) (lf 114912858317001)) (lf 1957999)) (node (node (lf 10330573028832560988180) (lf 918828892922937388) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341811) (lf 1004396184787566604) (lf 4228341811) (lf 4228341811)) (node (lf 1630359) (lf 936825693676175372) (lf 1630359) (lf 1630359)) (lf 2023543))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 9298113859841822457880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 122606552809508) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1071947981517602854) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835723) (lf 3539297) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 112163608428616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 130856849883192) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 8781713119864653971494) (lf 1908965) (lf 1908965))) (node (node (lf 7674638256168252850312) (lf 11543273516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3557187605) (lf 9298059832039456702516) (lf 3557187605) (lf 3557187605)) (node (lf 132506252353681) (lf 7231979435594699227144) (lf 132506252353681) (lf 132506252353681)) (lf 132507192107185)) (node (node (lf 2080595987) (lf 131954483085370) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 1099000914021089292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777865) (lf 936836692953399310) (lf 1777865) (lf 1777865)) (lf 8389615675))) (node (node (node (lf 1122313) (lf 3195187) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 102266124582956) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302198343) (lf 1062965521677123622) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1062946279820984368) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301854223) (lf 3162479) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 13825458254) (lf 7449436199) (lf 7449436199)) (node (lf 8707800064226900869260) (lf 1062965524495695952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 8781451916583824146480) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645284720644) (lf 13691543628) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134152566751396) (lf 9298113881832055013440) (lf 134152566751396) (lf 134152566751396)) (node (lf 134705007239381) (lf 8781289767206029213708) (lf 134705007239381) (lf 134705007239381)) (lf 1990771)) (node (node (lf 88521357615247) (lf 131956429316192) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 1004407180038225934) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 8707628892800135020558) (lf 1810587) (lf 1810587)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 864779649745617040) (lf 7084261372214724771856) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405495) (lf 122606553661476) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 1062937482922655764) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187435657) (lf 3440961) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703019) (lf 12080627764) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 1099000916034355242) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1062963872007028816) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398543) (lf 3473791) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 7379562407478526738462) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092016033906830) (lf 792721504474628104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 7674728344649111994430) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 810737553727979550) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 1062972116733624328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 8781397853597086302220) (lf 1777875) (lf 1777875)) (lf 139104664576213))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 116558433779736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691323553) (lf 127558315409512) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 792723705108496420) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 7315234829) (lf 123157785346106) (lf 7315234829) (lf 7315234829)) (node (lf 13893197963) (lf 1099000916437008432) (lf 13893197963) (lf 13893197963)) (node (lf 1621353597059760200) (lf 1062939679261130788) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 97316510998665) (lf 107212048416784) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602810945683) (lf 7084387488397454164012) (lf 133602810945683) (lf 133602810945683)) (node (lf 132505178595529) (lf 765686707202113544) (lf 132505178595529) (lf 132505178595529)) (lf 13503584176538450182222)) (node (node (lf 88520954929289) (lf 900827139937992756) (lf 88520954929289) (lf 88520954929289)) (node (lf 8254873643) (lf 122604942196748) (lf 8254873643) (lf 8254873643)) (node (lf 5973385289) (lf 8707800028486463782924) (lf 5973385289) (lf 5973385289)) (lf 2023667))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 102265185058846) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747322053) (lf 1062965521542905892) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 882798996190953514) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288686631) (lf 16107765832) (lf 3288686631) (lf 3288686631)) (node (lf 121510062301381) (lf 1004417078864248894) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145161) (lf 8707655929791062081578) (lf 16175145161) (lf 16175145161))) (node (node (lf 3422740499) (lf 12214255651) (lf 3422740499) (lf 3422740499)) (node (lf 3825639445) (lf 864791192469504054) (lf 3825639445) (lf 3825639445)) (node (lf 8855446076609772716176) (lf 8707745983091911983112) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175194321)) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 3959857197) (lf 1004392886386851854) (lf 3959857197) (lf 3959857197)) (node (lf 1007709) (lf 6125057700878335901710) (lf 1007709) (lf 1007709)) (lf 16980599027))) (node (node (node (lf 9740205138888510980100) (lf 3424567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555161342088) (lf 113261241024556) (lf 127555161342088) (lf 127555161342088)) (node (lf 15503843527) (lf 1004399485335765034) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 936846589766008882) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431687) (lf 3195253) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228177935) (lf 16107962464) (lf 4228177935) (lf 4228177935)) (node (lf 1695823) (lf 1062977070374420584) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1062946276330897456) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 13826023502) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 1080976074177347656) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 765699906978791436) (lf 121510330671253) (lf 121510330671253)) (lf 16846332147)) (node (node (lf 105014166282383) (lf 138551552360572) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592311) (lf 1062972117136277518) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 7674638246268285353998) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 90119) (lf 16980517057) (lf 90119) (lf 90119)) (node (lf 8191210140627843072142) (lf 100065222246416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 950350790772703252) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 8781505941087655018510) (lf 2056347) (lf 2056347))) (node (node (lf 9731907719) (lf 3227961) (lf 9731907719) (lf 9731907719)) (node (lf 102815948431499) (lf 11543756844) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 950367284923760682) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 107762877497400) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477613) (lf 16912466044) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 6272523563778688778248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 8781505959779352690736) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954846693886673028) (lf 1966115) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 950350789967396872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 936836692819181580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9224480056519836713138))) (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7600923328666862616592) (lf 303139) (lf 303139)) (node (lf 105565935583414) (lf 116010289201200) (lf 105565935583414) (lf 105565935583414)) (node (lf 778319) (lf 8707601874500905631764) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 7315234859) (lf 113261912113206) (lf 7315234859) (lf 7315234859)) (node (lf 7969930299079227113608) (lf 1004407182319927344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 6494019616045590200356) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750796) (lf 13087408144) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 1080969474288910366) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1044923083607834632) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 8707908145663846449220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282224791) (lf 1008913529518686238) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 1004384090159480844) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728711) (lf 8560054939110678544396) (lf 1728711) (lf 1728711)) (lf 16443547861))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 7822194189957278826520) (lf 15369347237) (lf 15369347237)) (node (lf 565315) (lf 950350791846445092) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1044925284241702948) (lf 843877) (lf 843877))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739125925) (lf 112163071557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 122608297689144) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 8560226089090658467876) (lf 16175145191) (lf 16175145191))) (node (node (lf 97317584773257) (lf 131954482806808) (lf 97317584773257) (lf 97317584773257)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178579145) (lf 792708304966385672) (lf 132505178579145) (lf 132505178579145)) (lf 1080995317913796814)) (node (node (lf 720660063086346376) (lf 900827140072210486) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001528610987) (lf 1004417075508805644) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 747685508603494414) (lf 15101272277) (lf 15101272277)) (lf 2023669))) (node (node (node (lf 13355786375) (lf 3162411) (lf 13355786375) (lf 13355786375)) (node (lf 11879637129) (lf 116558836432926) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 1004396186532397094) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1098971778305130538) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288653839) (lf 123158993305676) (lf 3288653839) (lf 3288653839)) (node (lf 130306155323533) (lf 1071972722542493758) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 8707718980185845383210) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (node (lf 7852171301) (lf 1080973874617188416) (lf 7852171301) (lf 7852171301)) (node (lf 1728659) (lf 8707908112678497615880) (lf 1728659) (lf 1728659)) (lf 16175177937)) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 8389140525) (lf 950356287928270862) (lf 8389140525) (lf 8389140525)) (node (lf 614427) (lf 7674584203072756809742) (lf 614427) (lf 614427)) (lf 1135045111048913082)))) (node (node (node (node (lf 1106053) (lf 138554573062336) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 112159850332176) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 1004399483859370004) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 8781587005880947834894) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004103) (lf 3178813) (lf 13490004103) (lf 13490004103)) (node (lf 837764100167843978) (lf 109963242962996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877828) (lf 1044951123436044330) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 130852622024760) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394254614662) (lf 3391869) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1369129474381414416) (lf 774706005782396958) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 113813078204559) (lf 720654014831771656) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 8560226095687728234544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087250813060) (lf 16912449571) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505322675) (lf 950356287525617672) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 6272631652368769122316) (lf 974937) (lf 974937)) (lf 68727329169461))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 105015844192414) (lf 14966587448) (lf 105015844192414) (lf 105015844192414)) (node (lf 1827023) (lf 792714902036152340) (lf 1827023) (lf 1827023))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 138550679928886) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1004417077924724784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8707628904894762926116) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417992845) (lf 878301992559493136) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031301390908245950482) (lf 7084360466799689891884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 6493992579054663139336) (lf 44535388905489) (lf 44535388905489)) (lf 9298240007368015970476)) (node (node (lf 31337759285257) (lf 107212987940894) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 1004392886252634124) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2023647) (lf 8560081960708442816524) (lf 2023647) (lf 2023647)) (lf 139104664330421))) (node (node (node (lf 13221601413) (lf 3490079) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 9298023787849274884120) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 950356289404665892) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 792724804620124198) (lf 942187) (lf 942187))) (node (node (lf 9887797121270329483268) (lf 3473761) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304007577741) (lf 16107700288) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 127558314950712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145189) (lf 8707655927592038826022) (lf 16175145189) (lf 16175145189))) (node (node (lf 7674566190327676371080) (lf 13087522846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639475) (lf 7084387492795500675124) (lf 3825639475) (lf 3825639475)) (node (lf 132506252353737) (lf 8707655911099364409352) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 972865490711134344) (lf 878307492936286266) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004372998078634) (lf 1071972719187050508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 87970460139534) (lf 15101272265) (lf 15101272265)) (lf 135256306680024))) (node (node (node (lf 11208417415) (lf 3260721) (lf 11208417415) (lf 11208417415)) (node (lf 15637815461) (lf 10604232734) (lf 15637815461) (lf 15637815461)) (node (lf 8412670170696942895236) (lf 116009617260582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 882802294725836848) (lf 1990819) (lf 1990819))) (node (node (lf 43432789811215) (lf 3260781) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485327) (lf 123159127523406) (lf 7449485327) (lf 7449485327)) (node (lf 130306960629901) (lf 1062965523690389572) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 8560226092389193351210) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836929063844724740) (lf 13087801408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 8265069192104676802624) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 6493893502061884063756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175145137)) (node (node (lf 10551960982613777367054) (lf 1135019269370642508) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423205656265441332) (lf 116008006647822) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 1810643) (lf 8707610878401625505806) (lf 1810643) (lf 1810643)) (lf 16980549869)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 16107307024) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341879) (lf 1062972117538930708) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 765699907515662356) (lf 8389369933) (lf 8389369933))) (node (node (lf 10268778629) (lf 3309885) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 123157382692916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 1071972721200316458) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 936856485370658884) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3383707) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751766673) (lf 819742002056183838) (lf 106114751766673) (lf 106114751766673)) (node (lf 8191291231262545068174) (lf 7674512142180183867400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 8781713125362212110384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 1335422) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 950373879711924232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 581655) (lf 8560027917512914272268) (lf 581655) (lf 581655)) (lf 16980549875))) (node (node (node (lf 1409392645) (lf 3522833) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 116012436684880) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 855765297222058004) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3408207) (lf 11476787339) (lf 11476787339)) (node (lf 3020201997) (lf 112162668904506) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 1071972721602969648) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 8707655926492527198244) (lf 1908841) (lf 1908841))) (node (node (lf 97317584773263) (lf 1008913528579162128) (lf 97317584773263) (lf 97317584773263)) (node (lf 133602945179827) (lf 7084369473998944649260) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573325) (lf 8707601867903835865096) (lf 123709085573325) (lf 123709085573325)) (lf 8523735147)) (node (node (lf 10330573028832560988168) (lf 819754099167117364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228341803) (lf 950356287794053132) (lf 4228341803) (lf 4228341803)) (node (lf 2023575) (lf 8707718963693170966540) (lf 2023575) (lf 2023575)) (lf 8523800691))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 94568603549726) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 950363985986175012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 792727003643379754) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 113263120072776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871749) (lf 134155384815672) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 7231916403891613597738) (lf 15638241481) (lf 15638241481))) (node (node (lf 7674638256168252833928) (lf 13087637548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852171315) (lf 7084387493895012302902) (lf 7852171315) (lf 7852171315)) (node (lf 8265082710607389065360) (lf 7674701293364533772296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16175194345)) (node (node (lf 2080595979) (lf 1135009371618508858) (lf 2080595979) (lf 2080595979)) (node (lf 4362559541) (lf 116009215311886) (lf 4362559541) (lf 4362559541)) (node (lf 14564270233) (lf 1044923084010487822) (lf 14564270233) (lf 14564270233)) (lf 8523833459))) (node (node (node (lf 40133852209157) (lf 3227955) (lf 40133852209157) (lf 40133852209157)) (node (lf 127555161342116) (lf 105564659515436) (lf 127555161342116) (lf 127555161342116)) (node (lf 13893181639) (lf 1062972118746890278) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 1071953479075741744) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3285391) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 123159530176596) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898132620) (lf 1071979320820219984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 882802288551723056) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566751380) (lf 954868682575216704) (lf 134152566751380) (lf 134152566751380)) (node (lf 134704738771141) (lf 720657313635139596) (lf 134704738771141) (lf 134704738771141)) (lf 7852679219)) (node (node (lf 105014166282395) (lf 123158389571680) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 1004417075643023374) (lf 4362592315) (lf 4362592315)) (node (lf 1827019) (lf 8781415869095107444750) (lf 1827019) (lf 1827019)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1008894837821472912) (lf 6862963493724590800912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691405471) (lf 116009618112550) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 1098966279941685268) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490069641) (lf 3506497) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 102266795671606) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 950357389721616432) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1071971071261786192) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174817457) (lf 7527136360068471586846) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 801728703729385480) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 8560172060188781084734) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282175639) (lf 878307491057238046) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 1071972718918615048) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827033) (lf 6494019602851450667020) (lf 1827033) (lf 1827033)) (lf 139104664576181))) (node (node (node (lf 4630683653) (lf 3293461) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 123155503644696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575601) (lf 129756533358700) (lf 12953575601) (lf 12953575601)) (node (lf 15101305049) (lf 801730904363253796) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 16107651130) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 950373882530496562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 197919140266056) (lf 1098968476816965668) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 114908697043081) (lf 10939990040) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619585683) (lf 837764097147093036) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858284177) (lf 7231889363602151653384) (lf 114912858284177) (lf 114912858284177)) (lf 132507192090831)) (node (node (lf 88520954912905) (lf 918841538447507508) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276715) (lf 950363984375562252) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 8781587004781436207116) (lf 5973385241) (lf 5973385241)) (lf 2023655))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 105563719991326) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1062972118612672548) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 936842191719497770) (lf 1925351) (lf 1925351))) (node (node (lf 774698310208405636) (lf 3178857) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259883) (lf 138551887888456) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323589) (lf 1044951124778221630) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908937) (lf 882798990016839722) (lf 1908937) (lf 1908937))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 7852204085) (lf 927841587252805686) (lf 7852204085) (lf 7852204085)) (node (lf 696403) (lf 8560226073697495678984) (lf 696403) (lf 696403)) (lf 16175194289)) (node (node (lf 12550660251) (lf 1135014321366990912) (lf 12550660251) (lf 12550660251)) (node (lf 8389091381) (lf 950350790370050062) (lf 8389091381) (lf 8389091381)) (node (lf 761883) (lf 6272631653468280750094) (lf 761883) (lf 761883)) (lf 16980599019))) (node (node (node (lf 9740205143286557491204) (lf 3506487) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555161325704) (lf 116559775957036) (lf 127555161325704) (lf 127555161325704)) (node (lf 13893165191) (lf 950357389318963242) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1062947379332612146) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124972175) (lf 3228021) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600039) (lf 138553498501216) (lf 7449600039) (lf 7449600039)) (node (lf 61028331806735) (lf 1071986467847127148) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792429645) (lf 1098975073886732336) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930803) (lf 1004379691844468744) (lf 34638441930803) (lf 34638441930803)) (node (lf 134705007206549) (lf 792721504743063564) (lf 134705007206549) (lf 134705007206549)) (lf 16443662515)) (node (node (lf 105014031999119) (lf 83572547584016) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 1071972719321268238) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 8707655914397899292686) (lf 2056403) (lf 2056403)) (lf 2072817))))))
set_option maxRecDepth 524288 in
private def p32276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15434d846c8e07112402a869b08dd031e15f8677169a35441dd8d17045e238440b882f1076224447588fd0f2a1e442b4856b0c9e1dd46ad844900aa1a6c23884c1018e1c0c6b043ef877e1d2a063c4c106fa13b468580c707de0fcc1d982a50696350401086ef0529031e01b8d5308620e940b787690016031c08883248a2334e411483bb1a2e0afc1378d5f0cee1a8441f85690ad6356c22480550d3611c423784c1090a1af446f88e111c6204c40b881b10be23ac44484af00be345428887690ebe35846b187eb0dc61c0a41fcd3904de357c35086770f120eec68b8b971732356c22480550d3620fc35e848508de11b430e85cb0b0d20fe11488df11c2204c40b885f107612bc000883e973309bc6af86a10cee08a41dd8d17007e1ae446f88e11026205c42f883b095e20fe00481728a23354c1d584310a22349240fc81f107d2e564848866969b354c1c082290eee0eec68b815b065e21cc40988df04de357c33b88ff8d421ae2288c13706490eee15f822f00a20eec6b0869504a20984137834d06d60dc469c8d5f1aa2359433b85110fd223163b488338e561ba43778d6305ea35021ddc833077514463bb822d0a22354a1ddc3bb1a16014415f82611a7223146a088ff01be2cce0a08d2491ff02b47c248c5857e08bc79883bb1a1602c414943bb90660af41dd48339aa60d341b583711aa235943f5822d0eee19f4288c26104de34e46af83810f2223ec409885f10e612bc004832e89f7006414943bb8182014415f8d53045e094434d86991ab6359426583ba89eb16941cf43bd89f617c427a43bb8dfa1fac1af8b331662188427d42bf85320b3416582bf1ac2342c6a086e501522d342888d5b0d360eec130826f06260c4469c8d531abe1a841de8d171066063433a84490ad216046b287eb06be1e5447e88ff102e206447088ed0d7a1c2424284c108d920ce115815902c635441dc8381050a21a4482834f10ee0caa412c4b909ed17ae2eb84ac877b357c33a8d530892342c14c816b006e0d741de84c108da11c42e484ad0b6a3d5c17982f11a4a34546ab84c383fa08721dec0a90dca08ac066882d1066204c40f886711e20a1438483db15190eee2888d5b0d360b346b082cb1a160afc6a08b4d01521b9414c834d1f06345c7c58d5106da359433e8d650fd6345c01b80a90dca08ac14c8b99172a2e5c7c7881310ce0a141de83bb09861c2406688f1099b231c41944c38892130426684c308da11c42f585c9118a161c412861f0c32232431d8afe9f1f00dc224882d11f6033426084711f1b15a43ca4f8b806e1124054822b0772056c1428867102620b441c80cd02e613042b484709f070d34372822b06d60dc46a88d65077219f43f58777050a219c40988fb0f2114461658d0b057e350405482cd1ac21b9411582990cfe132c01d85111f1235441dc82851f06219a7c4c03b088e0dac1b68d171aca15ac066845b115320c448288a88a230b2c685803b059a358426582bf1a8202a414c822f04c209bc1898d391aa6357c35085111f07204c41680cc8a23358468584cb0cfe113c22380a90dca08ac43388d705e60a143298d1505ea0ecc1dc87751ac635441a4801b0042058c0848d170a220d7427a8a90969b02a4372822b053208bc009802d00aa09340288d5b1a2e111c33f84cb019a20b441888131032219c454828508b60ecc1dc856b1aa235945a4c77f06912ce617a8d630ebe0bc46ab80a91a160b2c0558d15026226d6192873d887a349227ec9b505ea0c046a08d1509fa02dc14744fd8dea358c37c8b9b051a3e2427e8d391f060bfc6a58d57077e35447c58b390e7a2d34036873b0a2a2d227c5c3811aa52d0647688f5920a215a39ec4231f16041227ec6f50df23e241468d630dde3584370865f136a01ac12f8f8d1aae0bb46a5826104d234cc6af86810d3e1c1c5a588e906420c7c4098109168223d427e84050e793e36035841d0846354c5a081050872352c7c5c1371a493e266b18b9b0a322d2439d8b4c9f0f0d7c6b24f8585e634527c1cd39136a0c147bb82e705d23e0668a8d63016e3dfe37a82928e671a7c35c472f8e5e195c3994f7d922e2122086c59b1096241c461410b821600640864f7b816e1bbc14b4f798d621ba43a64f779a72352c16e8d409eeb18b42b085c70b713dce070861b04453d1e3178f469ee302c416080de893f127c24a85b89edf1bd43a34f6d995632a42dc4bbf977e2f042dc4f6b877e0d2c33382969ed308d41df83490cce0a427b3c6f705253d962168c589ec70f547b0c7e50fc619c27afc72104123d760ee802a895f1a8412a44a9895e16842544f5b8892160434b84709eb31bcc37886089eaf175c0e64f558bae073a7a9c8cb0d83244445f46bf8d82191c35f4f5183ba02fa7a7c4b3099d3d36117823104f53d2e0c081cc8b2716642c987f69e9318bc23b84b50a6a145a7a3c4770a353d163f087f29e8712d4278474b8dea0a5a3a4c74b0cbe1d227a0c849122e210279fc5d9039d0f3e3fb81d1909e234c48f41c783a216940e343cd879e181c1e647218342076c10447118e221c843384f3d8e261c8c3384f3b83be080a79cc5b30b4602842554f378c4a16ec30686389e6b065c0f54f338c1e14c426746358b8618d2059c0af01661822798c66b0cae01441284f2f82c60d1a796c2270479) (ReplayFast.packedGroup 6 0x356c26587090dc20a5a7d6c16305320b0c6b082c11a163eac0638d33044e1a0401c8d5306b6090442c88f7120208d41a48b490cce1dd46b287eb0f2615a40c58011052d3eae0638d33044e1a0401c8d5306b6090442b890511263ea61d983bf1aae10cc1f54fa7816e0a4a7d2c2f11aad3e8e0078f819f020412456c8c711593e8606382b71a653e7e3f487291f3b19543a24f9b902e214a7ccc4db09de18227cbc47909590afe15f8d389f2b012c0c24f938d421af27c1c2b705460ae46858d411ac202c43778f829f2302c41474f8f89d618227c5c6e50e113e0e16082949ed311ec0154b4f8fd62d3a7adc4470ad61162798c2350cbe199c12f801b0695354611a80190042097c330834a87df352c11a8d3905ce3ddc17482e51a2a358c6ab80b707dd21ce34880c71a6600b4020803d0072356c68b8d0b089216044394b53844e1a141b3823a969f1b8c3824a21814e045406249038b9216e22bcc0530b020632289c6e50d021c1227ec6b30b710eee0298f5a818f144c6a080c716a620646a883b91206144c6a080c71a960b7c6ab83bb048613f45108579169d28865a985131a82031c6a582df1aae107448183bb048613f45464903818e352c21c8d529043208448143bb94420eec7b48f311aad2d4e51085131a82031c6a5822f16a53da62898d41018e0b7c6a543bb8776031c6a58d530872144c6a08d5107720b7c6ab824b049228842898d411ed2031c6a5822f05c60b846b18d150d6201ac12f8f830af22cf27c1c41d13663d8c596c1e303c200aa1ddc0c71a9628846a984390a2635047b484fd045e2cbc1dd8d5107722cb41e6841d16a50eee0638d4b0a2635041dd8a211e63144c6a080c71a9608bc1c58b5385c60b846b18b439a2a1ac4512c06b04bd288628980c71eed20fe3338744902320440064513818e352c6a984390a263da40638d4b045e20fc6ab8f831a72289400c80b1016e342c0a88d15022a28841778d630dea1ac4148841d04bd289641f8d571f0634e413285131ed2031c6a5822f051e0a4c37786f51ac61dcc5a1841d05de26ec68a49bf895e35824ddc06b0526197c12f483f9376031c6a580b7107d26ee0638d4b13761bd41768d6293773cc4289cd5309fa031c6a582c50486342c21c8513016e26ea289c0c71a96354c21c82c51a16090c27e8513137734540a88115144a0bac6ab857988823492289c0c71a960b1c7c18d3904ca13f416282431376354c21c8245048e08bc5cb8b9b00d6144c6b1877316a60bb46ab89bf0cbe097c2108578937f08bc7c18d3900d613f412180c71a96354c21c82c704ca2e6c5cb8247048a0b144dd85130ee62d4c6b182ed1aae0a5c20f8579820a11040ab451380d61ac437a874b04be144c33883410af126ee6858d610892356c1de84cb137d15e633687e3005607841e8451380d61ac412f874b0dea0efc1e383c5083a0e4c1ca84231376041408786710056055c289878702d216e42bc81c1031d3e0e063825304fa3e0c37a8f898d4a1d5c3a24f8784520e041964f83818e352c1748d629f0307f46924f698532031c6a5822f05620a741598d0b1a82358405884ae9e6308bc1494b998dee18225a6c44910e713b4238445b888e1a0c2b5845a89d313a426b8608908f24244394823836e208c4234b398c0613da598c4c1166123a6371869f0e0a194c474890911ad2cc62b4856b11e711c46ad48eb889211c2471c0710b71231645588f71201224626080e090f3242c43548779ac6345405b874a90eb144c2dc4869904223ca40bc90910bd13f627e8d51069e354a2bcc5790b0216e4254844b00da144c357848289fb0d340638d4b045e13f468b805102c6205c79882510cb23cbc40c82931ed202dc6ab883f85d6345240bcd5309fa345c1a6822f102e3cbc3bf8f86902f205c063881890671ca4416c6eb0dda182240dc6e90e8920666a08d4b1eee0b7c1c58d56902f13f468b8163069a08bc40b8b491031205e12383bf07960f241438289102e1dfc40c4817869a205c40ccd6506be354a40bc22f1e5e058c0288b971736097422686090afe063212ec67100560974338802b0f8a20560d4839e9027008414383488a2308bc34c877f04a2004c1a344fd86ba354a1ddc2df1aad031e6a983bb1a2e0d7413080c6895f1bbc14942bf85e213f46a040c7857e34e406384af0a223502328c81b10f114461178d5709fb0bfc17e8f80895f031c6ab82f11a71031e69c82290776345c15f8d530a2235842578d41054e031c016804d00aa342c6ad83bd015219fc2658b311f1203346a8882d02b60e041dc881310e60caa063c0c71aca14446b084af1a820a9c37286991a7208a41dd8d17057e354c117825106da35440ad838107720cac43b881910d22ce414244af818e359428886991a7208a41dd8d17057e354c11784fd04a209bc1b68d5f1aa2056c1c08833014a02dc0588d151a16017c01b84af10c2205c40a8875001a194419748339a2e35440ad8229172e2e6c149828f0cd21be437a83b3078a358c1958875102e2184257830100b2345401581690b6a07fc28a810e89fb35841178011009a01541498d0b1ab60ef437a84cb057a13f46b145119a72031c6b28699057e1da43f78832818f34e428880c704de357a063c2bf018e1fa43f58d610d2a2312063c6770d42031c35c482f8892)) (q (ReplayFast.packedGroup 6 0x5cc09888731ac60bd469c838b00d60bc2439c13101d2001c3aa89b482e7130c6b082bf02e61cf4429890910ce03a400382351736345405582f31a720e2c59882fb1ac61ac43aa825f0e8e006c038834b0a2e196426d872c898703a411a84c3003202b443944c3800e130c074890109860afc0748007046a0bcc69c82fb0716358c358825f001e038c18e842689871b940638d330d020afc0b9873d10ae241447689b2857f03a40038d53018e34cc11383b3077e35041ad82a30e7a214c42b8909120a219c47682bf1ac21a043728285014a02ac68a84c31367130438349018986345215fcb9b172e03a41e183c11f32001c15f48739a2a0bec1798d631a721ac41c5825e898704c47d180e2857f2ccc07240e9857e031c69982a31a820afc7d08d0b000e08d40638d3301620ae44df40e581ca004407442bf89860afa409c187035a0ec227dc75f06490afe15f8d57000e354c0638d3306b610cc5978333166e105c5a243918d621bd427d825e857f355c0038d53046a031c5cd82bf04f610cc1b184c3167a26cc1db8d4105220a3c7988019002202dc20783911ebe2c32327c6ef05210afe003823504d20afa261c4431a490d8e0638f831a6505ce6a980c71a660d841b18d1710be3592003c0c71a66130c6a082c31ac21a043278d63044e0a646a9835b0582342c01c824110ae24144768007169e3592003c77f018e34cc11382991aa60d6c2618d410586358434082c11a1600e4120885911ee20f40b981ad046a21cc40984331aae0efc00348738efe031c69982270532354c1ad84c31a820b0c6b086810582342c01c824110b223dc41e8173035a08d41d9800790be345c003816f02b20d2a42fc23510bd204e6a984c31a82031c699822705320d6c1618d610d020b04685803904821c1642b890511260faa327cd53098635040638d33044e0a641ad82c31ac21a041608d0b0072090442b890511261bd432787051aca3ea440943ad86fa0eb2382c0c71a66089c6a9835b0d0200e41208857120a23b43f587048c9f130c6a086f51aa6031c699822705320d6c1618d610d020b0468580390482216447b89011736193c3af88731aae10cc7b98d650fd61e427b9c299098635041618d610582342c6a980c71a66089c1ad86810072090442b89051126204c1d983ea90271dfc2618d41046a0a5c010881306960dbc00348738dea08d41df82970e8a1d2405b80bd0d5e145a261c4c31a720bd46b183130622031c2618d391f4a0bcc68a8281172e2e6c7d686e905b202b469281fd085604141e0800f1ee63d62261c2990626130c35888731ac60bec68a44c382e606b414c8d53018e34cc1ad873d10aa242c44284c310a624244338315062208d4113825f00d6345405582f71aae0bec6b1842707660a1437087448987354c0638d3306b60df41c583a90866355a178c87304bd05ce11a84c31a720bc403581731a820a646a980c71a660d6c39e8855121622141898f8d10e701ac6a980c71a660d6c39e88531212219c33082590d62358c37382f91aae21cc0108f8090e708d40638d33044e0d2c1d98285014a3e02178c4c31a720bc40b98d411a2a0bec6b186b1062a1d1239ec0c71a66089c39e44c382e635047d284c31f091cf611d8b5304721a046b288731ac1130e39e84c31a493eb67c4827a8a1f02e4287810500d216e27d5c85907da225647b889490bf058c1b78b4885e305cc6a0885f1a163eac69c82f11aae3eb41798d1502621cf47d88423043a34927d8cd251f5f07f42154fad82e635047d58d3905e2355c1888d2505e634540fe842c9f57354c0638d3310be342c1ad82cf1ac21a040b98d410532089c11d86e10532031c699822710a624244338fab050a0ecc5984fab90aa242c4428d53018e34cc1ad865f046a02ac68a806b1f1b097c1be838b1f592cc637080c71a66089c14283b71f1a355a42fc6e102e6350414c8d53018e34cc11380390152217c6b086e91ac60d6c59888531212219c14282f907660bd46ab8d391f1b0e2c7984b318532031c69988f3844e08e242fc173018e030437e82d8898704dc2614793907a23dc42c47758c32161a2bbc7c108e3175436f87ce82e70a646a98235018e34cc11382c305823584685835b0d0200e4120885710b2241447b88ed107a3eac7c68d1708e2001c1a58021002600a40ac829702e6195c37085690e0e130426588f288e3031c69982270d0200e46a9835b0482216447b890110ae241441882350cb2199c33687750efe0a5c6b28011014a1fac3c98b310199001e1608d0b018e34cc11382990586358434080391aa60d6c1208857120a20c411a8b971736001c0088025014a0a2c40980cd06f613042658d5b0d2e11c423686710aee1f1423c84ad0b721aac352838d1a72358c17f8d56800f0df41608d0b1aa6031c699822705320b0c6b0868100720d6c12088531212217c42b8905106221544858885046a1d2c6b180071f5b355c21983ab1aa5001e1be80c71a6600e4113838b1a721a8c12a830100b2001c68a80c502223e027c6cd53018e34cc11382990586358434082c11a1600e41ad82411f56215c48288ed046a3eb41b78d650fd63ebc7c64f6b846a0e2c1a58f6b0cc2006412f4f8d8fd6058c0638d33044e1a0401c8d5306b6090442c88f712023e340c34faf818e34cc340801100a6) (ReplayFast.packedGroup 6 0x3fee0cd82028ff718a43fd4f858c5a3e12261c6310985116e01f845a82e708c40b94fa784663e9a1f7c23307dd3dee1198f7a969308d45a4451186da14427b3c2331ecd1d2e119874a84a308bc1284469889211a2237c44908dd1e1e2b2878682d3159c0b4425f8462097a147c233051d191631686448b1715842c545858ac216122c4c5610b1112fe22684be88d71124235446d889211b228bc62f0a2d120e2258482852f08cc14b429184660a4214ac23305290a4e11982928a3318bc28c45158c5e145228dc62f0a351476317851c9a67031c6994349846a0d221a5c23506950d1e11a8346868b08d41a24f2f846a3cba7fcc19f1e7d081e3188206840318c41004f3b8c623cea101c6310405081631882049fc7173c7f14fc188463f0214dc23305351c8631887209fef175436c87ce841318c41044ff588a212427f9c1e90bce140a7f8c4770a7e12b231ac5c30c4a06dc7c086349fdf12d427b4823904623527f6c62f08ee16e27f5c41707313fa60e581cf02f23eca598c63116613f9e21181a707353f962b58cba9fc718b430d85450c8918e631286389fc318b410784c2922f06047dd47df8c56064c0f544fd89fa10ea3eec7df0fba19c2458c9071161245648b8629122a1fda7efc7db0c5210343dd87f6903320647eec5910b1e0f3a2c3c5cd0b0d3f6e06084d09f7f1f6c3148fbe9fb30364015456f8abe15ba7ebc5fd0b71234623a849290ef172c468481d845e0dd2247c451091d003600688c710391ebe31588768b0f1ebc2c34f7f84663dfa7eac6890ce13f4e0c981b49e6b18ac20c8f349fa3157c0b58570914716d40e44837914620da45ac91711693f3e3f08b42895f010c06f41b9846612ba0d8c1b90b2206c2468c56111a1160e2b08582886f158421b48d18f4623427e6c89b0875161e2b0861f0b0d3f2e0cd8631041608040e781cb01ee05dc7d94fc98a7a3d1a7e3c6210fe53f162b08586879f18a41e74fc3830605ec0154fc18c62069c0ef82089f7f10443fb4fbd896a18227d2c60509f10e6631286110fa63e921cbc3970b6e0e621e7c3cf03d53eee0cf85cd03953ee62f985f507a121e631888789f6f17347a04fb5813a3d527d9c091010a00aa7d8c55f08a215b243dc91710f5230648b88c10b353eb62f488be9143228c45048f9923a22e647c88b89f5301e40db4fa58fee2c3431c45878302161a7d1c3a51cd53e8619983769f3f0ccc1ce4f9d8aca18227ccc5430a353e4603c81b29f0718a43dd8f8291a718c44694b9b8b8214cc31b48d3883e3cea468c61f0b0d212644d889f122e234c42488d1173607aa7c6c5d10eeb15843ba487790ee064c46a81eb10a3228c4284f858c36152c3224f83882e1fda43ec90710f93e064668845920e21127bbc7bf0f7a19c27b9c89b113e245c469884911a207ac2ef863889fb13f448a4b33966621223a3c50d0e8d3d062b0861d0b0d3a162b085868b0711742c14d658d121caa6b1ce85087239b26afc5610b05354e46988d09a733d040da4d17874a10ea685c62b01da07ba5cdc5910c712d3e3cd87a90ce12d1619983cc96870ccc1e84b3d8bb2072a59bc3a30709206631488189667245c46448198c72232448b8849122a2062373c5d90dcd2cc60ee80f70401213e2df855f109d22064518880965f1f4c79b88bf161b2324512c917122926fe3e081a7136b0ccc1cd49b38c521eec20087f6921f232479b4901836e0d740d948bf8c521eec20c87f690f3108c0d38f3a90ef170c31c487388ee12b2433c911121d1cf62ec873c90af157c2dd85711ea63cda427c571036a210e45f8911108520660f585990fed1cf6106819b03951b9e0cf81ca8dcb15843d38f590ce1144e469884e89fb245c44d44c383363cea11ec041047910de30e845d0b090fbe0588f7e86c71bd43a242f18f7e13f20b3c6670cd6059c1a442bf8096039a074c0b101bd02ae09880de800f001c1f780ab000e08d406380e91aae0e2c7988d51057e0a5c68a8d4105f6358c7c4827e857f05cc13f429b8dde02c4164829481d3001c6a580e905be350211cc87910a903a605580071a9608d417682eb10ed02ae6a980c71a66001c6a582350156355c21b835b055603a442a890b110a0b9417682eb1a72358c68a86b100d6097c1be83aa82e71aac51240e99aa6031c699835b0e7902ae1d980071a960efc1e183c11a8202ac1718d628157354c0638d3306b6001c6a58d41053610e439e8857120a224c1f687e910aa242c47088531212219c5cb8b9b01561b843728d610ea23e7c0748f9905a502ae0038d4b018e34cc6a0829b046a089c14280ab1eee20645a140e98dc2192432586e51ac21cac34486b91abd001e6a980c71a660d6c0638d3302e6342c01c80e9000e089c15f83b3077e3e846a082390152214c42b8909120a219c41882850dc21b943738d611ac61d5417884c1019204444da42f19f3a1cb215fc2f1057e3502178c0e9000e08d41478291004202dc37a8f6b1a2a358c1808d38857f03a421f823506c61cf442b890511da214c484886702e6342c00380c71a66089c05482f10ebe0afc6b186e7050a0f6c53b42f181d210fc00383251a4a04dc68a82f305f634e46b1838b1e621ac43a242bf818e34cc3b485131ac102ee05d860882e708d415f8363046a001c15f8f911a82130c6b080e9046a))) (q (q (ReplayFast.packedGroup 6 0x5528a6c6bb2297226442e514984be09e28a3c60309e145160ef8204a28716942da84aaa28311fc07e8516a27f027c894513d8f760e62101c1db0342080a89dc7bb070944e61ab8384a023076c80851379052239289ac1db0c1144ce291913189661412816c1a520591e3e0b6878ea25f12fc304512d91ea20c2895c2d31ef60b6a894c6dd0aa612a238ec71d05b5449e89382ab05460adc6cf5127a24e36441528ea6a24f0a741588d8ea24b0144891c69904a12c46741841b08222c42741c4150812105c58d4d39832634e43ef407780a623aa006c07700192c362ee86388d531fec58686368d4f1aa435385b894a316ec2df85bd14a138fe71f8e82a2431eec48ac9150c6d38fe1ab8e3ea23f1a541688250a23b03fc1005117832a06d2741d1171d05446e228856e8f071e0c797511987a23d9c1e6478f8c2a1e3a88bc3531c9538fe1b38e3ea22b0b240dc511381ea2f62888c31105b5443e144867091032204490510d9ad2343c08f8dcaa21711dc29e84aca21302840cf8f54a20f1c6c7a14915922a23220c7c6210e3613c20c4c18f00260622427c5d50db212923c7c1950f1e213a882c6ab04bd440e2a68150a203013406f50ff816e00aa46dc0b711b543f62109064a1f709941ba484f8746213a87cc0b1052543de79b90f59f5a2322879c5390a3143c602488eaa1df113430450ed94ee43ae4058a829a17106c68550e98c1a18da873c0ed02513fae3dd8fea9f071f4c7c150e58d4a1a2c33850e38df202f41494f35881e07b243fc87f10fa144c48d8f349f9f077c7e750e183b2104c3ed8818a1bf013412850dd8d22436e3748670a1b322a422b508d81de423428250d78d2611b286ac1dd02020802869c4830b7140660cb90188daf129c36b84aca1a31eec2cd891aa19f16043e750cd9aa618e2865c0ad01bd432623b8514a18f022c0ce81c8a18b179426850c39aa618ea860c08b033a426285fc7bd0f0d42f6027846aa17716dc0e550b98c0a13da85bc04f0d2e11ba85ac475200d42ce30685bb0a5a114481750b181fa00aa857c46f0d2613da856c06b04bd3d0e29c8f42a157026c0e350a98136073a853c3410f0d429632a86570e89428e0cd9098a14316842da81cca13f1eec815509d8daa19c284dc4b50a3942662ec81cca12f1a6c47550958b6e073a467c8b9119d424e0cd81cea123148c8034ffd881607647fe508f8f7a0d12846c5e703d1422e23b8558a1131ba439644cf889e133a843c04f08d9418e831891ca10b3d7c13f504d8a7a4132841c8b10921420626885e50fd915c630a816d0f1e15c283fc597036d41f612c87c50d6941ee36f900ca033076480c50798036061283bc8b910993f463c48fd08daf1b5c47550758096037a421c843036141ce25b8670a0df22d4512906ea0e31f0c19b8786a0df1404836c5e50fe941ae2f487f69f5b3df45128f359f5a3cd2834c67120cf12ec39f8514a0cb077c1998fc107a20f343f28fa6a0c722e428250618796182282fc0ed083607bc0e887f6a0bb077c104505b808a028a82cc0210309407e0d1901ea0af02dc7bf5055883240ec45f50538b2e1242828c04301c60064051504f8e761fea826c4770a2d412e0ca83a3036d412625c84f2a08f11d428148c38d72230c4705045809211aa821c6d50d221f3a820c6910e5540fe25b8608a07b02b4073490b8352242a81dc91f2073144c0f74f539ea615b281ac09f206940de5868638a06b175436f8ff0a06715bc36088cb0c7140c628388f90ff140be2b786c1119618da816c1a1005540ae3e987f6a053081c813c20103be109a812c5c30c79408e0b18e7ca0431b6c407501f866a05a280ec69708d9406e25a8514a0331f6c20583ce84733cb411c830ea02f12cc28150158bce140a809c6371ea615c2808c1a102d1403e358825e91b320bc1bd400d801a2362806c68d08d9205612b8814a017015434d8250a013232431e500789661402802c36b04ca0e72801c333072d4006319880e9fff357c742818308d93fce029846c9f3311747cc4fe98baa1b7c25585b30f9d3e6636f84a89ee71f043e74f6b88ee12927b2c06100ce145a7afc045009216127a5c0670b712e6e2328d5e93771e24488c6fd0fd9242e0d1802a8dcb1e6437249098c4e3fca483c5cd1fd118963128f729093189442449058c623d7a42bc60d10ad23f63188f6491ef18bc7cc48e78c4a2e6a11ec687047923761df8f6a91b708cc4dd464f8466193a1c8c233072118ae2e68f4a83db18ac0f6463d8c4a18f2197c22d065d0cb6116832c866308b4198432b845a0caa142c22b0509115e223845688b3111c22c423b844e08ea120c2270481140e31385028ae3157c2b8456d8abe15b22b9c55f0ae518ee312863a8fef18a43fb41f18c5607c20f4c62b03d107be31581ee8ff318a43fc47f58c521fd23fec6290ff9142631385088a0f189c28345018c4e1402282c6270a0908fe113823e910f241444348c39216230a463c90b11f9229e48588a69077242c41d4855921621522cdc9070b3522ce48888b29133226447348af913222ba414c8c71051222647b8888907b23dc41e48d79212235a408c9091021194e46d865291af235c32948d991ba194a461c8d90ca5166e461859a84ab1a84114c22904a93ff60cb81eb8c5607aa31bc6250c6d160e2e4861d0b05) (ReplayFast.packedGroup 6 0x203a5afcbcd0bee17b43b88707178e13dc26283bb17890c66160862f0c622d7c5d1805f06022f448f1874917920c6412a837d08592d7e160862f0c6202dc085810f062e0c6c02c842d0e920df45e886a3045127ce0028b150c5e18c43bd8bc1190a47b467482fb18922fd23bdc43f0ef318c48ea842c800b23f41218299069a18bc3188bb9000a0b5463e8bd510ba22643bc8cb905f62fa4056810f00d60bd463547798c5e18c48f786e90e923de43a68cb10ea631ac34e867b0d7632bc179848d17d22e440aec12d0215001658a8bb911fa090c14c82c9069a32d4340823b10b620a44298847194e18c40ae8005182e2ed43188b19133e32442164005869a18b43188431085a10ac1be83b3077e32841958005001230a41118221022204ec0d6807b172105761a68cb50d0208ec4298847102e329c3178631192a10c4216842b06fa0ecc1df8ca1065a0cac32687790ef600240ae81d5045231ac8e38be9079e03d44f98b5e992b0d3465a86810476216444a8ca70c62325460bc3b3182d32561a683ea99230df45af4c1788562ed62208c2896bf02c4119834d0b5e16c41d983bf19420e741b9832b04ae012c0ac802a962b090c2fd85f907ea2ed41e983d10666305c5dc8b15194a0e0c63591c723ca2fa41818cb8962b18bc3188b5f162a2c5c39d8cb923c6318e8f2827696bf18bc318841b16be03d45f491d91851305e16182c1182e318c20d840322222d72631cc170c622c5c88884051625305e3188417082a0ff46314bb584862ed460b82c30582324464a8cbd080644445b04cbd883632566488631163610148888b1899231044207863107ee318e8888b2a982f2ed45dc80b10e9632e4607c2ff18d6471c1818be8976b090c3178bb505aa31f417c91cb19712f5611385ad0b5e16c42cf823d11e62d4c7b6803d197a13b41dd8c0e976b23f41a68c63174e217444c8bb505f21a045ea873319212f5617f826918cd2ed617c8bb5059e32525d3c227053208f4479823b006600f433d86850d0247c45ce82cf178a2dfc5d391f517a92e765ce8c171a0233c48fac5810945318e31791e718c547ce31787550e9147c667e82cf179147b631791e78ebe1d22631c62f0c622f4464c82f718023126098810a91fb090c62491e7189a23f462891ed0c5e1d5c3a448fd98c60c4c47e4c63989a18bc31891f1062e0c64085874917ba0bec63151f1989a314416a91ed23df18bc3a78748a3db0b8c63148fd989a18bc318810b17ba0bdc62c88fd23ab475421551e7848631246268baf0c5e18c48f391ef23da042c5ee8c1d08860b8462851ed8b62167c10a8317039e314409691eca3df31343168631183a088c0a0812f18a247b61708bdca3cf18b431891ed23cd2c463188b10a3db30743168631043e0c448f5c13b04fd47a638a8670a3cf088460e4c4984862ebc1608c511892471c5ee91e505de318a8f2c62f23a13126160862f0c6231245ee810b025e3072624cc4905ce31428e8c6f523a1478e31786f50d4a1d328f0c75d0e91477e05b874aa3bb17e431685b10c6217b42cf87f306e2110c8edc1cd04414766097810aa3ab17ec2fc91d4a3af042c5fb51a18f564682874c5bb21d1475619983d4a3a71e943f951d18d621d328dec4c52379473e1738c6690cb1aec44c8864a39b018408351cb8ea21d228e4c03911e5471e3178631016e01ac08751c588361cec6744389832e106443f83889617104420d8b0aa3831bbc1618fa696831a048e08b410e0d470e34f867b229a47023a3c6e90d621d4c3a351c180723cb28dfc49d105d192e323864b0e0d46f6018848908b601f4457882a9c6746f471983651d7146f61aa83531c4946ee2e982171f0946e639d87f8a36f11d42938502a36b1dfc1a35179808604b48bc51b38b96187c3d18d5ea3631d0423e851488cb187425a85390e2e119427844a389461a34024846ea34317640c08f41234216228d7c5c10a4e18da8d6c161016a00aa8d5c5c10c7923a633a88e8a0df170423a85270e7618f483788c8a353233c28051a7923a247c45c8d530a02163431b51a58b9a02440bf81c8a3470a4414b80b105b51b5636a87cea3431f040cf919f8f9e07348cec0490d1a128c236472d8dde1a54163872ca3370b1402680e6a33304ec0a484f2a32f0a5c1695195802a008c06f4b7d890e2df28c9d193053a0aac75651939d6a0a8c76d4d97a32636bc1558d96a3270adc1588eb4a3230dec0b1834aa31f463c15282b71d5d463e6d482a31b3146360088021030d3b9e007801b030d36de0fa80b5020936866d08ee7054a36da6d0c2a7057a3682809c5bb2025462e41b88d4a31335f41518d78a30f1bd4148518580960632856c6b12159460e28291818bb618da8bfc6dd221545f63078636a2f7040c080802aa2f302b40705177846208bc13c517580a201542c250f5a1ea18e28b9c3cd07a2078c1495171846a08cc1e689b8a2db357c8b68e84a2df3a146af816322db014c0c2516b8be617d41e951698aa6459e36e84aca2cb0bc412f51638e42458410489050c0a11fc28b51618b6a069428b915f897a00aa21bc5c9086d45762e484aca2b734742458e6ea2b30b841778e64a2af0b9c72a51558096013c2c24f5d8406081c10281a51eb9454e04980870055447e026911ea18b1fb406190c4a2a3170c31c514f813e)) (q (ReplayFast.packedGroup 6 0x1da41924b6b806e28825b0cbd104812d7609a8bc4965747bc3ab8b14962303bc5ec415d8c623a0c588815d16b92c8e2d785b1073e0e7458d8778963b0564423832a86070c0c5ec4b198c620574339815d0c622c6420d8b60962f1b8c3834b138c622c5c20284110836105c58c889116252c5e3188b1d165605741fe8891162d2c76317840301ea2dca448c5fb0bf22d0a161c77302920732002cb1d05860014060824322220c441698b2311222dac2208bd896d72ed41778b8096d3016c03e4891a38e02dc4488274963b0b0c00280c10486444418882d3088a2c8c58e8b27816e2c9a17cc11300b601ea17bc2f717ca0c0c64c42f785f20bdc6004b6585f633a2594c7bb20312c9e3178631238e09d409a91cc964b10d42198ca4963718c41df842a91bb10cc61743f398821b8c5d88b14858718bc31883f306260c545e2810b0e922f6462182fb184a0b0c58a43f387e6090c00280c10c5e18b431882db05a62c6c5e28221164a2c8c04d801f004a00a413a810f11ba2c7258dcc29164e0ccc1df8c3116360b941758c43184242b45ec4b278c6210ac7bd8c3105d62f62592c6ef046a18b43188bc50442026c13a827f0d121aac33883370676354414b4b1d96362c72591d1ef18c52c6e58d82ed181d2c6e58d8ca6963b300467482eb19711c768d387f887e72efc121800501820fcc5e2831305b60b4c37782330e3a2c74317862d16de2de44ee8375169e1b2c13b82590d622e9c8e24b1f8f4a0dd258ec0050182090c1f98bc506260b4c11982db0dde2efc3178b1d16e62c8c5bd872716da183c58f4b23977e18bc58e8b73000a030412183f3178a0c4c169823305b61bbc3088b1f93c20dcc1ba816b0f121eac5a78b770d96404c13f8527013e2da258ec0050182090c1f98bc506260b6c37e8bbf0c5a2c743f487d30c22203c3b1837504fe1e243d5809f0fda244c6a986391e6e17045b24b1d800a030412183f3178a0c4c16d8bbf0c5e2c7c58e8b710fde0dd258fcbbf048618341ba87a50f562dd258ec0050182090c1f98bc506260b6c5df837306ea05ac3c487a517921eac5ba871f2026148c5b5471d800a030412183f3178a0c4c16d86fd177e18bc316863116562c945908b1d16521c745934b1d8fa6184458e88cb10ce1fb43c48374963b18ec8d78f370a3e148c58e8b23163e027c7cc43f3977e18c452f8bbf069a0a640028243183a472442c88950c5a2b4c56683f307d618448704bbf8bf617e45df8bc5178e2e9c1e8831317c12fb63bb879097c305745eacca70872331a5e8d12d01892f1e2d785b107361de45df82430b5e16c41b98375073a47945e28243000a030414c8bc705b62d4c5e487670e3e1d8c1dd8bd5087231546658ccf17a233225eacc51195e32c46558bd1890e470a5e4c62d0fde203a5e3c2c306362c525e2c62d0c62088a5dfc243000a0a642d785b1183a30bc2198439186230a45d3839d0ef20b0c8f28c41162a310c3718bb18ee22d042648c38974f18c42164ba3985210e46174ba18bf617e42d785b10c620f441ce842c96a72d4c65c4b8d8fa620625c4c17704412dfe215839a96370bbc1748bf5238e31c2435c657052d19ce207841116550c66318842a82bb18c4202840307ee2c6a002c0050632057431786310ce6044408c8ba7021647846004673800a0c640ae82430ce601d4182886b23ca478c13c48fd80ba08a2435c299000a0c640ae834d11fa00cc479885510d62d4c1874b158bf218b42f691d3101d19ce18282d505a618bc3188b15015a043c085806b025e308416e8c2482bb0c640028305048618bc318867305aa0b4c58a80ad02ba043c5c6806b05ba2e2258ac62f162a3de45bf8be505ba2f825bfc2e1239d2c5664c82e118010576317863102b927ce088810a8ce70c6400289f305922f445bf862f0c623de45d882e7174602dc33949f38632001418288fd04860a641a682db016227cc429885d10aa205c423889910d62c545d0889118022d4c1758ce90c5e18c418780ed01e22c845c0c44118852d4e21c8cd4962b02c4317863123ca2c545c482e71702042c0978b84962b1d2c37a862f0e9a1a748f291e311222c5463b8c730d021ae258ac3b3069a0b9c1728bf5077e2fb458a822900120caa58ac38117e1224631786310ce701840874319800a23f414c834d063219cc58a82c9178a22424f9c227047a23cc11d8b53007a19ec34089f2912302c41a682e905de2efc5e38b8117fa010c34086e3061e08ec088885d10d222443834bc78c5e18c408591c7025a2e225e2c2c9069a19cc14c862f0c620ba41778bbf178a042c088830e978b00cc479885d10d218bc3168bfd0d021b8c187870702222e9c26085570ab212143b68b9d17f12efe5df843917e12efe3178631021604bc8e38c20974f18bc3188111024a475a58ac005162a0c625cec67b0d3e453411d4b5f8d3e1aea58ac62f0c620b8c17482ef18ce2f9403580ad021d21b608880e08ce7089c14c886d11ea08f4479823b006600f4339867b0d0a1a044f982c905c632246058c9d09da160403b49f3973a33f218cc005060a090c16982e905de2ec48e38ba2800b23f41218299069a16b42d7862d0b6218c42cf8b15000a2e9c429885d102e21a44f982c305822f345df868106322ec48f28bd10dc610fc216838b06e60dd45af8b918f4a) (q (ReplayFast.packedGroup 6 0xc7c3a482f68ef718bc318879e89f713ec181877b0ef210f4317863117b21e7e18e810a8ef718bc3188bf5021604dc61844fb860613ec64291ed16c913ee3bd830380b600141a685f90f3e0c0c58491c10dde47cc148917305260ecc448833b003200940588b0b09f631645fa8ce917820adc1808c7104be195418f872b23921fa47d544fb86062c243cf88dd000a47cc37782910bf245cc19d8293004a2c2c058844309f52c2e1378b1a96130c0c221879f1862310446e8b53057a2eac026831d1ee12376002863116122c3c46e889116152c26002841b081e105459f8891167523763188b0f082e2c22181c79f000a237458a83ef163e30c41818c4296371bbc11985ad0b5e098434a86b50ce12c5646e879f0bf217ec58d83d1164a47cc00286ef0526009419d82330b5a16bc58a869504de19c413086b4964b001402d8a7716460db45b74b1b800a016c58d8a7691bb001402d8a770f3e2f140a088dd16372c641488bc10dde0af467248dd800a2f140a3814100b629dc3cf82330bf617e41e8833b05860dac1b78b230dde0a4c01288dd04f61a24365867091bb16bc2cf82690f9d1e7e31888dd087a10ac58d8ba111ba10f458d8631085a001402d8a77046609841ba8bc502822c8c3778293004a1a4412c83210ce21e7c3954b2396e62ebc15c8bcc963f18bc3188c4891bb237421f8b1e91bb10fc58d88dd06e92c56002805b09f629da46ec00500b629dc58a876916a5016e318843100b62c945918ba3164e23745ae8b15064210b43bc833306e6012c7b84b5d96462c9c5d18b2500b610c45b78375066617ec2fc8631085a2e4c1e94b2796462e8c218826f16ba2dbc5938b7096bb2c8c5d18261164a10c41b68ba096a7310415c8c1c96472e245a98669164a00142fd85f916460a4c1ea4b2396ba2c8c59284310c622e125c4cb5d1646016c21880b10ef12d4e5c48b5d16462c945da805b086218b42d886310b3e2d4c09d812f177200ac02591da977316b42d8863100e6095c2164b89964a10c42fd862d0b6218c419c8b8902d12ed62fd85f9176308d411983d4972702c488a43898f760e225aec05b02822d4a592c4310c6210ac5924b1597922c525a9c43117892c9e2d7859f0fde1f3a592cb2511bb2374618429b85660a7414d4b2580b610c43168631164605041114b23964a2f5214dcce50536321258fc63104c22c8a02dc05b17262c7c5ec8c31086216bc2d88631063210b4199839d238e1de258fcb9300b610c458f8b5316ba0b0c5ea85fb0bf218c4593836b06320f548e38b23964610b2593cb270ef12d4e5f8843917d12c7e2188bc51726016c316813717ea2d4c190877916362c7c4074b9380b610c446e8b25178a04dc2198bf089f713ec5d54b7b826e042a198c77706612dde5bb8bb905562eba5bbc2b7056231425bac03916c12d4e5e2814705860dac18c826117412cae0ec87de885318b43188b6d04450fce316902080b70fcc5bd843100b610a45ba8b2b16a609941808c6a96eb2f14316863116e910a62188bc50c5a18c42148b7596da16bc2cf82c306e21f3a214cb7b08622cac1778b52858718b42d886310b3e476a02dc0eb07e6016c5bd82c3085210c45e2862d0c622dd45bb8c55007232941588431069a1d8c5e48cd70d0a090442d84cd14412dd6075805b16f60b0c2188bc5086218b4318843916ea2ddc318876317920dd41c5842c96eb10c4635827716560c045a942c388620b0c5c94429977a10e45dc42c3962a2f145ba82c30eda09c40a842c3962a2f142d7862d0b6218c42cf8bbf06da0dc41ce842904422ed41614b75962a2f1431685b10c62167c5d3838b04ca2ec43b9814916ea2efe2d7859f0f9d2ec63188bb508552e4e2188631172610c45e28b1517620524318842b08622c545da877304d62e825dac5f90bf60f548f28ba0976305443b6827e96f7016c2188b7a96e70adc5b94b9386322e16199842c96f718b45bd880f06422f125c0c6b9229608fa5bdc631178a2dec190842d162a2f24591838b06e92dee5e281470b5e167c8ee87ef16f309bc3e7405b80b62f042198bbc80b7016c592805b17a92dde13f8b6d81360882589cb1310b52d1e2648a7a8f2705bc3c991c880b710c402d8bc4962720a403d405b96da052c0a38111069a2d1c01c8b77162633745c98ce100b612348e4807d1052216a589c43116252dde05387cb007204441a68b770d0a2d825bbcceb0866335a5a3c4310b5e167c5a3832116292db60a384310c5a16c4318859f056e2db45b78b7316eb0dc48ed4b73857a317a5b7c5f90bda1fcc5b84b6d886216bc2cf8b478ed22f243e78b47086609bc62c4b4784de31521f9c43117562e8c1f98c2f168e10cc6184b47800a0adc15e82a5183a310461282610c9e0efc5d044fb856e30721f9c4fb174603ac5d584310c6230bc5a3843318621de458d842b174209848f28c1d06ea310c3f783f2968f00142fb862d0bda203c5b78b6d16e22d1c0a784f70f521eac8784b718b5e18b42cf880f0ede1f3a5b7c62d0ee2203a5b6c62d0ed2203a27dcb6d18862e8c218800509f52db65d58b6d056e0ac460e8c2904c20c046104b6d975600145d18b6f16d92d1e61a8bab0bee16b42f6859f0ede1da43b88c3d094a310427c8c39090e132c5a34b6f84da2e140898a0296db10c40028c1d07e6) (ReplayFast.packedGroup 6 0x1440c651d98d0208ea3bcc0530ef134e644f8d532355310669c8fd30bbe3102848c4752356232445a9090a19b433444f51d787f2101c5614711a0e21c443f94c0182ee300202bc5d702fe015a8eac2ab17391e763ce90a6a3a709341694bcd86422f328e7c23504660f32878c54921e1473638f831b05b5472e31784b508ca46c47b0860922822cb28e3c41b03d91b5e36b8fb4a38b1a4c3488d5e9177012c0c341e9917621440f451b784860c4c16d51a98b66168c36e8f78899f12cc26746d78b6a1b5a8cdc66b0e55464623384f28f5f18443d7517f80c200aa8b9cac116522aba8afcf3715f5455657d8adf08a22baa857c2e90ff530060f08c009f3742bc2794bbf977e3e6c12a514f81360c4c0e7827f04ea0674882514d812e05f40e350bd89c242f2898c54d077944b61858128a24b15340a9511b850e0f5288ac24314593d7e04f815688c701ac082405788c63d7c8aa917500ad42d629090b4a223169c30450f181b6055a873c30b21cd43165968608a107420c46650bb8c2218e2858c5e508ea149c8d44b6f81ea2dba80bc523202d4276050917ea12f1a4c234508b833e07327edc2d505a61bf47ed50818df212fa82ac30b024d40be7b08608a03b0ccc44850198b2a401a7b4c44b1ed1404e45988672101403641a81289f9f1a4c34484a4913b227421d4fab8dba1dca672c24306263392039c07300552e161ea8b8507a51eb624086b48e471eb439187f29f3314fc7a340739216095c04380fd08fe01ca7bcc09f09593db61b28ebe9ea717f428e4cc78caa331a59dc663089619a42268b3a9d1b14743ae85169d0702b46f54df5858a0f526f5c0610209358e24e849b04fe340602a909699fb11ac234882f00921a3413f4cf184860dea675d19106e91dee056810480df01bc17847758b8e1dd480e877a99d302f414b4ce5810e338612b827499bb08bc11982d284bb08d419f825c99af090c8884cd589364032667c16307a1332e1df82d299931bbc3944cc78cbe1ca265ec6ef052d32e63be87e6996b11ec04784aa996303bc2814caf9d1a38740d78d2899570e2c1a54c55859a1cba5b1c27718aa09fa3eac697009e23aa1c7c7d50fa62d8a1c6c38f071a16e22cfc59f0c11329e32c86670e51329625985230e76469c3fd4ca18e7603c48984c9d88f612b264cc52322f9325634a825081f303e48584c91850e0f4a644c5430a31321623f851c920718bc23b890298fb0e2c13b4c778e1e19c227ac5a309e931ce32a825e98e312ac84584a898d71f4c48a4c678d2601da631c70116b9317e29684511ea618da62cc5190a3a11dc2ae4c5580ca097a628c8671166185c38090c4989b08bc1b94c4988521fda621c60f22a131067c09150987b17a40f64c39801e00440824c3582d61e241bd4c318f8a11f47ba4c299d6e0a8c76e4c259bd60a8c6fa4c21848609d260bc44b0ac616e2607c0d101ae00aa605c5210a5a2bba600c33917f306640b44bf59d620ae47864bf18b4642ea5f4c763223e09fa4c0c23504620e724bfc5a90aca0d241ce48a38b42228a4afc68d11d5194e4bf8981005519464b1895f0055020e328865281030204000808297cb1fec47c913097c3067c8544bd586f60dcc3bf834a935726ac4d6802a979b154c8a74bc98a8219142d085a50a2e2f1e3028200978b184c88d4b4185762d025e0c19720a92efe33d823a8ef31a5c3bc4bbd8fa626ca5dcc0b123352ed605b828e8ae3108c7e7423d8b7e15c2113c22704792ebe2dd860d205d234e0cd88d28ef7171c3bd4bab86e2449240cc7d3080e20625d1c51b0a3211fc8af48dd8666092c12488dc91a7083446949038ac2240a280c52708ea14025d0c5b50b4a1b743ae84ac9713077c31887e10c4218225b9c1df04012dc6105819b039e2cc47d94b6f896646da5b2cd63086610d47354b5d9de20a747884b4d8b8e18646af4b158a922c5259fc7db0fa6276259dc7450a392c9e39d89fa964b154c58a4b1f8892112c2eb84aa8827104c58dc7f703d716640f54b19846e0ae48c743c5878a18224f5d1a305a9063e29c818e93cb27ac291852d13c927ae4f5852713c5063e224844d031d2c56224844b013a175c253484f8892112c4274b0f8b961612585c5d90ac6112c3e0819f0b712c26121831104fd23761cb825704b22cb47b083d09123090c1ba479f8a7a3daa3bdc6190b091de62c0846e8bdb1b2c84e45b181421b7c13f44fb90a2248482744298bba17a43d743f3919228948dc431998522f641778c4286070c0c14e82ab18990c0e62882a318f90bde17b82ab057232d217bcc510566317a161c04f0d262d320aec2f7000a016c53b815d16ee0b0c62882a3057231f45c98cb485870bdc002805b14ee05745bb82c3053a0acc6268b9318bd0b0e002805b055629da0aec4fb02ba10a4161429b8cd20a4a0aec36b07e6001402d8a770bf617e42d785b107aa0a6c18c839b02ba0c0c64243f386e200142f6864f07e517b62d785f906d60dc43c3824b045e17ec31883d107e61bbc3bc80250ce22e8412c842c87e717e42f687f307e62efa3bcc005037113ee002805b14ee0bdc61484fb053a0acc6128b9318810a6e002805b14ee0bdc2fd85f907aa1de42d785b10736057414d8ca689f730a41588baa86070a945e042f78c5e17ec2fc830309f60fd41e98b190ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a860158b2d19214a7e39f90c8a53b18843938f44a53717f47f650bf8ce23d843cd833b217d2dee0fe8b7a88b300c433b848b0ad611648fe86bca0c71cec07890630fe94a6645a8a25200e16543fa52978f820e6a94ac5c307314a4e0cf839aa5231b9c7fc804503194a3e32a86ab251b1ecc3e751ada35a081a945c18d03991c7639d84b30e3941ae81f8670936b1f044da48498bc22322312c89b0c4a2124512858f20d53f767ee841311914a2638b8670a107170423a9082a50f035406e802a9d233a4470c835f1c3d3a461ae83691d21231634188c4a50b1a3423748c58ad63d6c4628794a5071c7c1de5027a04e10b28abce4f1cee455c6ed4e4fa5060bbc1808e4ea507372c75dc2e91b8d37661808dd89c6b02bc10043539d760d941b383531c693aee941835506d23aea941ce2306ae38a28c7c1171afd363e8c782bd054e363a0b8c15b02e149de33d823ea22f0e0493b5049874a445a7d4c0f5032e07ba6ccc5c51f51210e07f85431b31166e0ed82008a8305b4421823c886f15042cd4057813a175c30e845d086e152402b84a702f23da406990489f9b101c61e830b1f9949fe0ad816e98e349fc638855ca5030dbc797527f8baa17442ae41e582c2079293ec245031949ee306860f15c949e6117823104e9462e8c58126a4ef205c42388fd0c9a0cba8d6c5d91f8b073c0e58061008a46b278cc5670ac206326ccc19b166208040aa81db1f6536466cc8d908f6317347e247a1883a237419983cd072e0dcc1ba825904ae3f0c3d887a1051a19c246ec41d11b90a5637b82949d7f3afc75d835b1e313afe1a783531d7d178645a8a250bc11f7e20387d30ff207443ef5019944a22d439d90190fe949d628a851908fe0412939cb0f0f65031601b80c4814f029c0644d9985560ae415b8db09b23366415982bd1b21366675b82b11b31434e17890d2a4e31eec1c352618dee0a427b5c5351ed547ee30785310c7542360b08184979315842b287b28bc714cc8fd45e18a0e14142ca906c8b3703fc5e482130be217d428b81f18b6a0802086c10d0fee246c48f859b0a26178c0f8410d8bd2178408681f08bcf0ba421d41e98a564234464926103d107b60f781ed0b2e16642f385e90a1223e43fe526f919247e2936c02f0cea132c935c48b08ad38e61df874a9c4b38e41b38e249f973f2c0ed8b709f4f1bbc7d35269842a2f82909c4072425495e0cf87c113013f760ec87db1fba18f2909ca251efa495a8fcc1ef03da16448fc508d916a3df48465183909a460c45c858d0a0d07a631d863d0bb607a2905c6110c7540562958cb1a02a23246584b9b8f4e172c5cd4bc984262f228d4c1e12425429e2dd920a9e63154c8d44ce98f86429a5e2c5bd17891be637c8ce89aa30e2c1df8d511e620a5a46ec22f11b920663088818a2c306848b048e78c22239a8c0c5c10a6603bc8c052678f46160a932c6df0955498e1b6877f0f6549364648c3d883630f2914c6110b86233442288cb10ce1fb491b83691fa5104e0ec8a251efa1f6c2095077880e3cdc39d924c9a17065c9144c3d9efa30f46854cb181de14ac929863d0bbe176c2c681ed20ee32c20f4c59103d130f60768c3ca4c3177c31d41e981de07a4282525f9f5a491a8c0c4752301497636787cea4b7128c024846f0d2e1f3a92cc52b2029495e0f681ef0bd2164a92ac5332355494e295863b202a2322928c76d0ec60ef2927c0ed1781242629580ef0b82239c23a88c9230222d4484524d9192492e7be8a250ff21fec2f481eaa4931a643d94625880e226c44f8625144a354c58685929a1728947be841b0b26342a923c8c90c7549162f6827ea4871a3c920c05104a148fe7c081b2a47b1a443d9523b8fc61f942f68f610f7e1f3a91cc44d089213e291bc35f0fd909761a0825ca03711f480d52358db609fa6fecd71023e37f2918c41b246148ce2b38565068d48c63e991b92072247c2c88d53217540e68dc891f01ea40e2915c7d30ff1210642088451efa23349154503919e140a642c4b5190948be2f6831304fd48b66a98513245745442ef87de879f170c0c984190f7643d421485df079d48a63dd83cea44f172c7a050c3a186247a912c41b2371488e00f80250896041428b5015916a3df407781ef03da165c80a5221832607ba90fc5c3217540662919018a0ab03b482a46d181421b7490f46c58da21b1290fc5d72286073290ec24306e51b163628670a43712e405f52198e3e13dc25b8ce9062a0b5a877c56321dd4806900891ea42f06fc13e5215833e2dfa909c33f17f1313611a8c4ca42312d428c520f81d60542906c83d1155482e306856ca413159c2b2834aa22312d4888851ca40f12d429c84f6a40b151c237520381423d5a900cd530c7943ce25a90f2a05f158431784b50a7246c48174fbd8c5e3ef28ffc4670b093d0e31784b50a7246c47a187170e1a3e728fec8a711c14236077908d0b2e141a79ac1d91e6947ee03c8128a30321347be88b911924604281502f88ca40ba7cec6711ec23e728fcc5df0c6d460e4268f7d117223248c14f3581da3cd28fbc539203547d623e88f6a3e7179428051f1867e05a2841c527210646ba8f7c47d0b7132963078ca4a12b168c84a51ed8e4e036c8db4e85813e0c4c878458b9d0a162c2e4882ea3cb12d48a051e38d2623aa8eec16323b7) (ReplayFast.packedGroup 6 0x4bec4fad0c31fbd267e4d585d925f24b6c4be8025003e27d449889c5161648344cf810704462c424fac9ab0bb24be41d9897d0cd20094331801f164a2c2c906880b020e0a5c3a68b1f0ab62fdc4fa85270a5628a258fc0a10dbe2c7a5fbccf717ee0bec6464b2590162ab24d5c5d925b625f4012801f12de08544d5880b155a2c2c90689a9021e444a4d5d2db12de085486492db12de4bfc1fa92fd25f225f497d8b24934b112400b8029004a007c4d291b313552c964c68b25260217044b953018f761f6c4b9852712294bfe40589faa5fb4be496d896f101627d297dd2f5130949a62ec9268a5eb184497a52f9a5b620344b752f784263e12817c8091319251e105902e928b46bc31d89450a3e213c4a352f58c1a4b9296dd2db12f94b862a9884ea1a306548688fdea5b70f6c4ca92e513320fec96d891f10024b82977c7ff13194b9622480170052009400f865323662652970cd531e6e2612940c7ab0309498e3f092629eb71eac7ad526f8b9a1612931c63103be43ba7adc5cd1eb5496697b92f8a41b1f0431881a7182d462e2ff85f90b7146068c5863681cb050c0724c778e3231da89ac6910ce1448e34c9262a22f04546825107a176163c81551058b8644f2869c275220a09fa864c31d088942a63108fbca10f1ffc542502f83364b3a7f4c5c312290ca620683289f532a147c9c7ff15050ca63dd83291fbd3e463dd841719493e3648e88b9216922760ca80790b8a0e9444e81b6966f03c497048818c0a13c2194c881032a0ca459b4f5b83021622775c7bb2579243e971890e9cff06049694e6782fa4b1272dc19710fe49c272cc7ab1f1939364048a829c3b0e9c0b68fd29c2f17147c84d89a2ea448a6c2c231045e09da6bbc5b30f7a41a2657c8e321a52fb62b3913496fb18848834b558a720ef25a8c77f250123f6077918124b249ba472c45114f500d601a8eea91c3085485448c78136088a432c4151f5120e630e902e902314f48644459898e2df2198c3b3069508ae2e68d5e82e30a9c72d84591cba05c424283311c761bf414c82b31cae09b41308d1b1c9a00d402e881104562eac1b6834d118d20461988e3b0566395c22c826d1fd205c235ec03f1eb511661988e3b08b2346c1368cae88b3396c1988e3b00aa0a6434d8251069a05c424284591cce2eac1b68e171cb200c40d782b302b6395c1308e4d00ba1af222cc3311c7611647268261195d116633e83311c7605c4242805d08b2385c01881af00fe20ac44c82b31cae09bc7c98e608f2b056c88b44598cfa0cc471d829900aa1a6c1288171090a0dac72c82b30702395c1378e610d42219412a4171866238ec14c88111a3632bc13782611cc2393472d86750d42116472e869b00aa11bc1288569069a05c4733883906d639643f583810f2a23f440b88fa9073015414c869b04a205c42379227105d05c61a680550d3611bc2b4877906da385c72c8031035e056c0b891171071116665783311c7609bc73082611c9a1a844088d1b00ba396c14c8035091623941a684591cce2eac1b688c79c2e39640d7815b0d7b01fc88b882688b30d3424586750fd6116435e8e1711c20dac4638bed1cb1239637e83311c762044657826f1cc219d41308e4d0d42346c245803500ba396c1158e6706be1fac35e8b5511be2394401881710522d4412a83a500fd20464088caf8566395a408c33104da38ea35dc45b007e15ac90643318dfa4bda154c48509c2421a150c15b066102ae05680aa84570a645d586992246437c0168055008e0a8497292f504de09841548e631c3a3a649778ea3195e394c11580a9088e1a8402e807f104e205c40888fd02b60df42888e7e85530aa470b8e5d1cc2396c726848b24da06bc02e88af105601fa150cd770542362c6c28d0504de098433f8d891af6360c24586a100ba06bc03f882b11321aea976d2ed1afa0a9c6c552f99c760a9c72452f785720a8c73152f59a520aa468d52f3854a0adc71d52f18cce1eca977cea309163a62976c2bd054a398a975c29d1af947f68fe86bea5d30a64072520da41a05d2973c48501454b9697282b50552395a972ce63053e39d2150cd7f1b160a846be52e3880e492a970c47520614b7e11282230336417296ed02d0b71141e23a85290a0d40c639d9030a5b71cec96cc7db0ff141b639d8849909243a269ccd39087514068d7873b119222d4512906d0a014b5e47c9006a0c30c5c108844487930f2483052d58b96357a969c7ab244d416e36f92b29dcf3b9c82d47fd8e761ff280cc7d320314b4630f8608a59f176485452cd8336082c5b952cb8f4a4a72888c62122214b2607885e0a58f17647e552c5812e0732961c7ab0f614b062ec8b70a57f128c3e752bd880a329295dc5d10c892276422889c8f5f07643d752b991961b0411e52b78baa3fb238ec60f0a461c7295ac19916794ace2ea84aca4d708d411883969dd719e49354e0d8c9a08a268ace0d1a2a122c7044d419dd6122c6a04ec189163b02958c61d08ba13c2810d0210f9d3d560508f54a55f06640bb8b3ca55b098422252ab8aca0d22954c19b04012d866bf81131a3922a645480cc893306747a542bb85761a045b040678932019c24152a78ee20c924dfc423137d4a962e9821717c14a8e2e5846e9edb07741004e259c4a0da47b64eb986ce3ae21abc3571d7d)) (q (ReplayFast.packedGroup 6 0x1c4cc40ef908a4122003c97d05fe03bc33688c1000e248c4a1873b0a46183c25991a712121fec20089c3241a175484889d0928725f40038523139e1cec3a18803167d248e17f80ef0cda23044be85230c1e1cec48492bd194a0fd420b892301d624f62f0924692473f048a2821113892426291860f0b1e165431b88cf200d230646089e525c227b2460c9f1000e274c4be86690cc627b497089e31212276c3a6873b118124268d588c9116a289439d840523e646e2460c211083e21e474a8417139119b617f866d13da19b44be85231352104c4fd466d81de0bfc4be92e113ca19b4460873b135d23064be82ff01de4b844f288c091a301d435b88d091834b8446085c11246326446488b516dd19b633689092122248e20989f092134b84460c41313d119b697089a321222682313d1ab25c62322083c5c1216a22d433640ef85fe25f4493862701de041c29588c1135a104c4fe48c1918226bc405852b13c2100c65848c18a56104c3e9852b13461cec3a1c60f0966469c94c87f51192163c31b41078ffe03be3198559003e0094083897d124e19a43318743118203bc4d448c18a562c9c707462785fe189c460880b100627e2460c96f1332230417f8449236649ec493897d0a5618ec464899f2591230617f88c10c4e25f44fe89ef13ba3bac4e548fd8cf2230a460c627000e27643ff894a8c4f2634405897d124e1844295863b1192189c4ed901913c1189e3f4897d000e249c4b386110a5618ec46489dd119a211451284490896230431389430b8623f44e68195074a36640db89e900ea1b6c2ea84aa91fb14ac308863b20322322313c1df0c6217640cd8c170f6a189a460c9f1177a2722313c19b004a007c084820907ea40ac4cc450187fa345a209c0f50e76106c8c181ec85ff0bfc2808449118224ec8d98a130c4e24a44be80f511fa24c4403893d082641b247ec5010c4e24a44be8449118224ec8d98a1320ee24f2460c6110a02189c494897d127a1f4c46088c9144a4892460c50112fa46bc499884f082618ea313c9d50a0211342b18b891276189c49185c3217623244658a250d822304496823d1292284a460c93d137e3e0c4974627927618c422488d3161624f4498892f0f7610041f28399125a16ec7ad8a1285ff1404319862711820bfc11192ff11fa25f439d81e891fb23044be89af1352213c4d085c10a5603c439d8507116a232487490bb13490bfe4be88c101e2007c2808025020e198c5ec8b0b04be371c334874d1bb614ac39d82ff135e27ec47e884f13d123064ea897d0c6217640cd8c170f6a11342b18b8911a64834295863325f618ec4648a25118227f44ef89cb0802413a460c99911a614ac31992fb0c76232451285d9241a1f4c4d389b312dd189e4a08b0f0a02007c4ea8909004a266c4be8949002e00a400f80250ca2170c295863325f618dc4648627002e00a4012801f032a194c4b9855f08ea23043dd8998921318cc4be92fb12122c3e427898c9213253c0c9890912e527560038966909f151c4274501800e14044b3494b800e2752424c0f5238d1406319850125f625f442489990c76232439d841b24951406280894e9293112400b80290b9618746af9281128b1874587450192fa25142268563171221e4280863325f6005c0148025003e25bc4ca88491332194446987bb0fa6105c7f489408a0321e431992fb089a158c5c480170052009400f89951092266432884010f761f4c280912112e6170c58a8940928b25141088633089a158c5c4880e928b08444b78449021e11342b18b89132a0f9c4ab4943929225144a1894b119227de5128bbc93cf105c88249dd804a007c4cdc1091f8124e676c82ab1d55104e29589388817082c0cd8fb4821f153406d9282800f279c4ee840b000e200c4a4400792fa4be4205810f13324bf429585c30c7a23245128fdf0826279c4ee89f71006044400b801f1396483421081a70baa4a5c051899b000d27de40189ac93cf4bf44cc861121c2253c205894125fa18444be810f133214ac00b8029004a007c4fa865125fa25f4087852b25f2102c4ee8111002e007c9068421034e175494b80a312e601e4003c0071016156a4eed2db12dd26ae2dd8c5e9337252403c89e68b071eac2c1410f821e2662424c52712e64b844c6410fa5b6043c4b7466d91923262087c10f124d0a0e2938848821f198c334874d0766009414b897d0e76104400f866d021e27744d582831c0e37dc21e8e0107720b74701838b1be10a0e33483b3004a0a5c07a828308823ba2141c28305e60b844cd83171e0e3b441c583b91de927763348025052e198c00f825f085e381c76982f31dd126ae39d866d0cd20ecc01282971cca376c14180f522b2266c18b8e768cdb1cec20882110cda108474a466d84221cec1d9866d0052198c00f834b04be269c7478e81070239524d3c0170052009400f8650881726ac2058926933f1cec4be440b93ba102c10683b3005219b44cf837d069626ac4be8669004a198c00f829704be04243a680f1134e372417a8dc6934f380c70283811be1102e97c92fb133e26ac4be89a7133e102c97c89ab25f625f44938ffd10a224847ef925313ed269e4d38929135e14ac4fa4a299632363a206cebf1d720d7c75f440b881610344d749dda5b625f497c899f135624c44f089dd0a56) (ReplayFast.packedGroup 6 0x31ec05c8be300be0c0412a8c97191e1d6c7c487490dd2145c053c64313f9002e01688591112214c40b8009046e0304053800b06fa051a005cc23014e08dc00585670aca0cb463f834706f601142b08b3a801708dc004802d10b6133403f8c870082029c42c883d056e0cb463f88950aca159c1b7838318120df41a583b307d60fc41d284390fd2308c0b78c7b001602e406280cd17c6045c26084cb0602322c6498c970ed6331c40d4383846e00240168853102e029c42c88890182051e61183ab086210e463d80b9028e2f8c02f830116f608a464b82d90d3a1d5440d436f8ac2159c022836f03190cb612986010bfe15842b385a90b560c9c1c0839d07aa0cb46048045030e06fc611432d8ace05ac5ea8a88814f00b403f8c870082216c41484cd0012094c5c5805d047e01f46118b8b0912322c11f8041046e158415b8275029602e45098be308a2029a17cc7eb150901fe42d882900fe2ecc17c885d113215841968b8b094623fc647432d807200242b0856700ba08fc1b0807b181206b40c3423f822608fa17cc0090092014c5c58c0900ba06bc1b082f9047f047c5f18c23017231ea03fc85d1132216c4148561009e23fc64784a3250a2e2c242803300ba01fc4e6803d835a1904604402d807a00b2004c009007b1a1433d8c9b0f96323a004c00910c221542d485ab04a60e7c196802d847e00b4019803d171630245b78c22801316a42d58253073e0cb464183830ac200244238853173609541148c8f0c8e08fc0208033190e128c5c54b9b8ac2000402e823f24ee2e2c3438c8f0946321a196c34d06a248cc63f400999060e0c2d485ab04a60e7c30085ff0aca159c1ad83d3069631fc1da832b065a00247064b138886094c30085ff0aca159c2d485ab162602e41e9839f19060d2c219838318fe0ed45ab4b138d6e0d6c340823b10a6205c2d4859d17c62c4c02f8c0904aa0df41c08c7f16a21f3a5c8c0430ac6159c056917e962700f41ad88f310a6205c0b582370bfa15942b385a717c6017c1808b1304aa325c1be838118fe0d1c1bd87490a2e190c5c84b7b96260c925b7c5610ace2cee0df818696270c043af8c96961f16a42d58235046231344c08c7f18ca26de1c089b68f2b1dd462e82a718951dd615c82a3192519062b085671175167e5c381af180d14de2ce859e86c300cc1b081af162608fa287c795104d118e23182bd054e367a231cdb1054a3b7215ac2ad056a317205cc1fd026e10f411180b90532202419240b98172118c5bd84b503fa10f42168137043a067c1118c310ac210ac32085d3164a18bc587925713d23d8459d446383fa10f42168137043a067c5bd82231862158421585370c862c5432085d3164a30e43178775037e3d34587850f0f9e2cec3d38f60817307f421e81370a6e087411185d301722c3c3e740b983fa10f409b8223100207f409b8b7b0a6e10f410e82230c862c541fa80b910121e240758b0515f22c0c30984630b7a2b72231c8bd1efa28948158599081b07bc53540b996f607f409b8c39087a088c32086430a6e087458a80b9015629ec25a8f9a817310f409b81fd044608742e98537062a02e4206842c817307f409b8b7b0a6e10f410e82230c862c543208c39015a02e47cd8ae8881b103461c8deb08c6422c13d824303192cfe3b8855c967716e4304806d1b6d143e31785fd0a1d2c9e2648cee964b007c01281048b7b16f47d84b1fa426232258cd24d1e6d2c562eb80a110e52c4605b81048a6f1dbc29b440d80360084082435786ae1032419ce2506ba0d6c1af8e288a6f10f409b826f04e60c945bd81fd043a088c2e98833039a16ac0348db7020a02b405b80b905b21a245888536906720cc21e813703fa09bc1928c3916f62c5405680b7016a02e416c8689162214dc2ff8b851e312c5621e813703fa08740dd8833044609a458a8b190b523e7c2164b1983fa04dc082806d087a087411185d316f618bc58785b8962b0414036801b187206345878f74906710f47d74537844618bc41987150a6e186c4ec851524ea11f40118f9d085520ce111862f0c82182441987e108552c463748f88961f1f0421643c5878e0f124fec80f0f961fca4fdc163030d27e61858c3d01da40324d5c48b1ac10cc61d583ed06fa0cc2312c4070c49231601f88c4857700e415d43f987f23f7217cc02f05f125fe30789aa86b3159c4bf42a186b20a824f8c12d1d0527be25d929e8d7b1a0c35e49d9889a27623cec7e30f3927b659d8006817b02f484049e98c3a2e6a0c7c18f000d2796185830914ed1c46310871093c72f848a749e18ed22fa24efc5c3188127766b18cfc92ff16ac4bf49db81b647324ecd223000d23e62e18fd28feb027c8b4479d8f861e72283c7f511f2141a4eac0432195274e3f18ce8939f010c058813f01bd27360d7807e9397013c16184ed22ba435a3c7c78f1559272630e91fe938b195c97849c38bae02640e449af935e3b541778dee935f0ba41738e12935b0ad44d682e905ce35d24d6cd9d05de35b24d4cd9b1b660c046b749a79d9e3c5c1808dfe934b121424149a3813642624d0c5b32565267e2ec820d2125266e0c6802b033a241a4bec41b207116166af83710b09252e30f926292871cec20287fa92474b7c8a248c1a05e2612336c1711ce9001e817800713090bfe2e892f6800f))) (q (q (ReplayFast.packedGroup 6 0x326c114856b149a03240e640019812002462580410ac216ac2ce8431190200041b68c9b02e608a41348c870ad603240e68a55100e294a064c0c9014d09a60048c4b00820db464d80a7069a00bc63d85650ac2159c68082c30982324c159867d0e1623b44778887112a0fb41d983ad069508a664085610b5216740d78b8b04524afc6434229993600246258041005e31ec2ff85ef0452324c3f982b304862a12114c02f18f60024625822f014e06bc5c58b9117c6308c09d85610ad6284c08e8c8b035a01041a682d109ce414424288c482e7326c64084310012312c2d4859d02b606bc5c582710f9d056e05387eb192615841618c870ad600fc020834d02ea207c44583b0800330240008c81014e00bc63d8009189608bc0d7807f171500066048c7f02b632042188041069a05cc63283810752220c4428817108e20ec197927f0c9a00041144173814e002462585ab0b3a098c1328b8b039a051c6478033146d029e053802f18f62ecc15880410012312c2d4859d0486098c138817304ab0db43e7417398ca32042d485ab18fe0e741c08a72814f05cc218802f18f62ecc15880410012312c30085ff0b5616745c5811f0486092412a836b18fe0f5413488e1039e287c05383b5190509a62b08567030d09565c5802f18f632045d982b10082002462585ab0b3a30240e6823f835e445211dcb03046f0f6c55f4173976600246258041005e31ec158816f990210e41218a768083002462585610ace476c2b385650bfe180402083d5068e0f4c20e802f18f6320421c8c0906ba2a3203ec5610ace16ac2ce928a808315942b383490082320463f8009189616a42d5834f073a01f41318b8a828f15842d3859d095612b42708d00819300bc63d8009189608bc03fcb9117c6098c1738c64808315942b3834918fe002462580411716098c6328c8107020d3c54440418aca159c1a48c7f008201f603a8009189616ac2ce8c8100ba30240e681af145d01762b0856723b501061a78c80805f002462585650ace01045c580c905962ecc13083110626090c6328c81005e0d241ac8c7f00fe0d3c1c0823f144500be0208b8b0012312c1308c6500ba09bc64780c904860b2c5d9802f059a324c30085ff0aca15842b383d307aa08fc1a3837d04aa218443188a7105249b403e8c87090a1c0a064c0411716002462580c917563024018826104de31946408c8f00ba1a840a38c8709162734413881704520df41c0851118fd051e02e800918962eac60480310ac21c0c8058485069a0db44e6850f18fd03260048c4b0b5216745bc407b8d321f3a020c00904da312a004c009190100f635280c88067158403d402d85d2325a004c23700123194118835b006631ec21c82ab005a1aac01e8859111201045f182ef05d6325c64180c905aa03360538c22819315942b1868921b5029e2208a76808331ec21c817306fa09ac1d48b8b035a06bc6048641019900f60198c7b05560d6c479823b007a1a04649402d806631ec1558439046e00b416a90ec805b00f40168c22807b15840208039190e0b0c5d9402d801231940538b8b00ca00cc63d835b0556323c33d823b10ba2264434885b099a08c42b185610ace00b4024803d093a478c161802b191613045d980a502460322016c0a7171600cc63d82ab191e10e411b8c87005a033616990ec805b002463282311722010c09d8b6f1812033424284871916139c01640cd806631ec1ad82ab0cf608ec42d88ad0012319411885650ac6475435e8c9719361ac486e40a7806608dc03a827e8067029c0b7800918ca033464b8267171600cc358835b046e17fc2fe85610b4e17bc0a384331846320c05c875f0a2e1d140a592a70c861b84374826905320b644078c9311e61fa43f9868110ba21a438484c10faa31c20a3c00918ca033464b86b1046215942b185a90b3a051c37490430ce1051e0048c6504ce2e2c019835b0eea23cc42c8889112a051c1f683b30aca159c1d5833106fa109c03f41478b4e08dc3ba8a7705b2002463280cd192e099c5c5875f04d2323c019835b11e621744348c930ac216743f58c9b028e192c26087d5190e12ac2458b6682df03348f38c96828f0d6c5c5803324ee217444c867b0d7103360668c8f0d3e19ec1ad800918ca099c5c5803317010336004826918c9029e2218c2280ff320c21985a90b5631fc1cd83b506fe2d5a03dc4850916123464390bd191500f60248561208a11bc26086931926192c35c402d8bfa169c32185571d1a1572005c5a90b3a1f3a004c35b00121584016885b1052002c34386810d0a19ec6438c931936323c16184a317662e2c01c805d047e01f403d8485035e1de4604400b801200f400580b91845002e0058bb3019a0e0463f8235007a2e44129823704e900f60058bb3007a01fc09d8c2280ff308c5f1807f05ce31ea03fc03d17c600240058bb3087a2dec14c82cf19262c4c1398c8e807b00b403f8c8700822f8c1808c9700be00240058bb310b620a412982370bfe17bc5c58147007a046c08c8c8b184631ec21e8761064a0b3c053827a807b0d8401e807a828f15842b3811106c201ec60481ad11750336611800b176600b442c888910a6205c06683a9035a19046048b0f035e2e2c5c88be300be095464782e704e631ea066c02d10a6205c00485ff0bfa169c2f784310872) (ReplayFast.packedGroup 6 0x20e12180831506202c666843914ed05be66982ef17dd020e04182b104862a0a041c0c102de020c116817304821db467642418182020c0b984cb0eda33d2116c2b1018217bc0b785fd010613e41218a7a82df00b400086ef046615942b185ec82b71b8c2658706828f0bbc5ed4033846615942b1803281930bb462b40838bfa15842f78d010e06126c27b407f846615942b186ef0d2a19c2019c6ef1fa900be0168001046600cc0419057060a030416d80c9005e31bc1728033005a000418290570182477c16d829907660d3403f87e907e2224c47a91c918ae0efc3f7837880ff01fc0178033018a00b400090570532477c1d9830501820b6c1a68c5311e61c14479814709821d44663414790b6133418580ce80ff00b40008233060a415c01980c105b600f405b86f50aca158c2d3859d0ce231dc03f87250d263dbc1bc850d1c723f3c66d8cdf08b23362064c6b100fe0dea041c2b100660314017834d17de288441888f52392314a019c02f006633140168001056210d487682330dea15942b1824f0ce21ac41728c6e806700b4000802f04861bd411985650ac6415c8c38bef077e0b9c1bb8c6f0d3200ca017c2b1005e00b400086f5046615942b180830d62092c3384083805e00b40008233069a158c2b380830766051c60380c9087200dc44b8895099a21bc5108bdf016e415c126802b00c20c3c08f8b86828f020c017802d0002158c1219057087229dc46e8a7305ca0b9c1c08bf3077e2faa041c02f005a00041219186805f00b400086f504660c14060808306f60b6c017807f0d6209da064c43907d5020e01680010dea08cc182837306f6461c199839104ee00be2b2856321c900b6016802f0eba020c18280c105020b4c14f8a82810700b404186b1005e032411a8281060a03042b2856306da05bc0ad4083818200bc0648235005a0a0418285a90b3a051c1b6815b01060b5a0adc59d0b520a7c3e787591505051e182837b0f9609da066c6e90d221fbc39540c5807200dc6024083807a1f3a017c0c9046a00b406085fd0aca158c2f7802f01061ba406284f30d26033433840c5819208d4016802f010600f4609829f050203042b085a70b3a03142638c1123c6425c02484ac818b0c140a387511695020e60980c10bde0a7c14083050bfa0b5c0d78c14805f0a7c06085ef05020c140ad82d70bfa13dc53d80c9069a158404180c506da34040b98cf319f200bc6764173898e2c9a062c037053e02a40b981230992031462e883111ea23ca0b9c56119e633d462d82bb0996047c67684a3172d020e16f829f018217bc140830502b60b5c2fe84f714f603240b986b7019200b439a830506f609dc13f80650452020c2648cda84530e2c80741738d6e16a42ce825482b700b414f80c1045a0a041828146819300b40ad829f05020c1406085650ac605cc11486e9045a0b4c127822f019108b63a88a82845332fc06085fd0bde330416b81af89ee2d1a0b9c15b005a0b845f5850d23c1032633886b105ba31b2016c02d05c60322016c02d08720b8c669402d82b600b416f81af076605ca0d7c037053e02a41a683eb1126223c44b82e311ea2e542668285018a192408f8241173e098c63041738aca159c1718cc31956339a0adc3b90c0217fc140832707aa056a066c6b1019905be12790db05ad056e14f8281060a030453a814784860b4a053c1fd014d033616e8c0681930b7463c40a7826a0872041c23119ce338c358807f8aca158c86e404183fa0882019c6b10ce100be017800104ca090c14f87890bfe17bc16e8c750fe60be2017c001053e09c411785610b56167401e8265048600bc019816b0ad6073452382dd0b3d00ce000829f05c6090c13280010c0217fc2d485ab183231e4802836b07aa330c1dc8032805f334c17a8c6e805b0b8c60c400985c600060048c4b0082090c016802f07c20024625804100020dc464d80a70ac201fc1618c870d06111c1b58c7f0eee08b41a6822f0aca158c2d4859d0f9e17b43c88265007a1b8447d8c65192e1a8c46b402f8012312c020800106d631fc01683b5190600bc63d8c810872033203fc009189601040008371193600bc63d85ff0bde324c3f982b305f100b603f800918960104000837106d631fc64085ff0c020f540178c7b045e16a42d585ef010609948028c6507022d643f9803d0059020e0178c7b0012312c0208001190210e41b88c9b06d631fc3bb80a7009a0d342b08567191e19dc3c88821111a204a03fc0091896010400083710b5216743e780091896010400083711936029c2b087eb19260b0c6438683088e1a543f4836b18fe1ddc1168c81069a08bc132803d0ec6319464b872b1f0e1a8c370808280670e0459a4001805e31ec00084391901000606480010012312c020824314ee0f8460486010bfe16ac2ce8c810066323c1388b8b039a06bc0ad8147149100ce053802f18f600040048c4b045e01fc019414787aa0db464d40338d6e32046048009189616ac2ce8b8b039a051c0d78033149503260008041005e31ec0048c4b0192324c159816e819300246258001008200bc63d85a90b56320421c80c906da31fc0b9826318ca0e741c087ef16b505ce60480c9000200bc63d8c81087216ac2ce8b8b039a06bc3f78a4e819300bc63d8c810872029c2b082c3190e000460485ab0b3a)) (q (ReplayFast.packedGroup 6 0x67c19987a506ee0dd480287ce887b26cc1d284fc817b02f41e24353a2ea4212116c7d30f76065c20c88bf1232246c433887d0fda48dc89c414f86a226da048c0c5151901662a180ff0aae01641908091045e447c8a9815081230c8402c80ff0aae02440d3814f04ee09d43a7915311ee16cc4c0414f81fe0c8402c85570a8608c48a989e102a1024619080ff00e601642ab80910462454c13f874f11ee11fc12f409186421b6c13b40738e8247d202cc6db029e084407f85570a860c843b9874100b201cc1a9843d04fd01ce02c85430642053c108809101fe155c039822d087b04ec8a98d9105b626c2116c54301fe155c048814f04220c8402c827f00e703fc21b822f00e6454c7e08151009a1a848b183f5145e1a2c54d40598a860c843b98741029e084404880ff0aae0164351843d045e01cc8a981df02a220e40268185005608b42c5443d8a8603fc2ab8091029e0c843b987410d4610f47ca88328d47084407f835323d610f60a88d9105b6254c8a940598a860c843b98741029e084407f855700b20d4c21e9153046209da21ec54301fe155c0a7821106421dcc3a0805904fe0d4e07f822f00e61a648a98fc103be3d840a891b51bea10f202cc09103120c8407f85570a860d4c8a981511066013401591e50a8603fc2ab814f04220c84048818906a6454c0a888330d42340489f805886a708d411783528d4301cc0268f45005608b62f8914080b3053c04881890a860c843b98741042203fc2ab843702221a847e08833045e454c13e815104be2ee402c822d06be0d746e28e3105c238b2116ccfd0d4608b477b8e2f1dfa3be477f91bd1a8d1a8e76f8ee31a7a3b8477291bd1c5508b6351822d05c2370a351c3e515fe2b7c575915505c214b470446a1906601ce07f822f22a60544026916300e6109a0a3c3e5028d03160628a9a8d172a5c5449105153908b61168a348a1f2a341f48ad083e314b48d5414f81fe150c0f8814f0ebe1a820a7c54301fe053c2da850f0c06155c34586051762069c102880b084d053e2a180ff0aae1a2c10082070c0a143c2d9880b1302409a048c0ff0aae150c105819b0402081c302850f01221a2c4059257204d024604891a5029e461445146a182aa010c0a9469f8aae0c848a9815483e303fc2a1851911ee18140f8468b81fe00ac8b08bc722811a16003862f21dd1a0e2fa83d48c8f24e415186468cfb08548554677854634ea2abc44d0aad193676d82a51b5d19266d582a51dad191e49c829d1d65190632082a30556395a320ce3d053a38ea28ac44b089a145400346138c26190414e82b31d5d190675b82a71d4d184e15582b9185116f637a874c8b3f184c2de45578896143c003446388c60a7415982b11b5114462b092d08a1f150c28b44c98036003c0c644a382e2398a22cc0ff1911111e25a91b0888736246af4441837e01140c2443d8d32437a21ac305024a04646fe44339d463a642438e9c87db0954846912e87d712d47b243b98f761f4c0cb905e876b198441f43b1876239041b28e1887630d6c1ae8e14875b391474483511cf90eae19d87868753187496a439181e240c21c1c20d033646b47fd43818bae3fc21bfc00f063a09248694379a132071c0cd822286df28946a9910686c332bc1ce4359831227ec1ba434b8526438c14881e30c110cf605982be86631714458884520fe1242197c0b702110cb6196811d024a343a196cd1d0236372a17cce711a4a047c6c342e584da137c381826f09590b7e3cb8786859f188427b42bb867a1e1a15ac61d1f790ab62e585b8853f18747f74285801e41e2140c71f01b613da134c259073d09560089058848311747b5422d82da2b2a0f5c68d0d16357a0d7c16d147d05ce357848282df1f3c138883282b71e9c36a414787ae2b02062c3db1515029e2b392aa810732bc1cf403383d640aa017c35f06ba215a016c083005e00b400082330aca158c2d385a9014e1bbc0ad803306e6354435a913506f500ce0ad834d010603140a3803311e6217444c802f02de339c66f867b0e6505be053834d010603140a3803311e6216444a802f005a000417582ed17fe10d40b7415b81061f2c1bd40a78106051c019802d000208cc18280c105b6029c0ad81af02e613242658ced0eda2a0a0d7c5610d1a05cc26084690dba2a0a0b9c5650ac62d0437085ec82b70c1406082db150603042fe85610bde1db436986dd19ea13dc234817314f5029e0a383050106030416d85ef069a031401988f310b61334017802d000208cc2fe85630ac2159c0538c1519fe33ec5b58b9d17f629fc05b827f00c200ac02484f911ca33ba053c147060a020c06082db069a031401988f310ba21a442d84cd005e00b4000815b014e43b20adcb6b05de3062053c4310d0210e421a8cd3060a056c5f782330ac6159c05b827f00c200ac02480971866029c66c416f87d603261d98f7a8067020c0178c61006600b4000830506e609dc6a880c88067020c18281470066317406085fd0bde0b6c541876d035e316a019c083005e3184016800100661aac1748c46828f0ab4041802d00020ad414c802f18c23e9c0a340838562090c017802d0002020c7d3816f087243b2041c243005e020c2b08a7f12aa2544541880915022a1c3ff880b0b762a1453b8439086a334466983990cea1b8c34f87b71185) (q (ReplayFast.packedGroup 6 0x2c6e2fa8fa48c4b226c3128f7d144a177c2ee8b1a98c316ec7f54c5fa1c229aa62dc23321fe241262bc7ab18a7172c7b94c4b8f3641c2623c60f01864602595ca4116562afa620c19f02fa02640e6478f960629043c78a98987330e451783a1146130e61d283a7151130c63e987db158130a63e0819f0739308e0ec8ab2980f18546034c1990022c0a60bc619258518a631490d0982b1aac1de4acb8fb62b2a384cd210e12360a609c0eb1781304620c8aac936f11844db4c099a3a39bc2458e72980f185c5724c05823a048c6814bff824235ba3bbc77711852fee32a865f0e61166e0d0859a913b112c226889c86930ecc1a44bf9899243023acc299052514363ac850c97ef02c41629100806b122c8fe80348d4b12142ae450d8d4a14325f9c0631e952fc614c80de910317d44404bef8b9617543814b398be62ce25f5c5f521712fa60cd8208840b0894102487389b23e3a3adc5d5256621cc3ad4be5844649621a2cceb06892f8e34d8055062a09425c5c0a917150ab62b082ac97bf07140de85b8853f20bc14f870285230a641484bdb8c624b725ecc6b104f92f1e81682088f031e048c543c784ee1ac45b140cf8efa0f1c5b340cb92160e72001c0cb0006033a58bc681162d2ece242846c96bf452c5af4bb1822204125d1cb87142d2e7e37a8b9b858243e25ccc2c507dd2e5e53d852314f90cbe035832e972b1d4c84444c78076048c26390d9019d2e2e01d88a908ad2e1e1858ace9703285c56e807914812dee2df8e1c8a1b14347b748eb8f5223aa071c29901c52dbe0788ac8944f289c559840915412c865b783f787ee10145614a2787ee0ff454f4a1d943a03b407a8a26943b28740788b2096f31bbc37c80bb052d2dc68eb8b6f956610445694b6b8df22e625b3c6f70fcd2d860b88ea48daf085c04e85510dad2c3e03c85c5116221145874b5b830a42346674b5985320c9227dc41b09f621225abc1632309081e7e28206969745bc8b681a3252d278e4f1819924f92d1e596802b1ec232425a0c31b01b6449259dc4191a152cd620e8444964f12d49584a479ec2291a589c72913d52c3e8298e169597104446343418f860d047f349b78a7a26dc48147c58e7614940788be4870710849358631070509a63e2826894ab090c18a82789493090c5244827848e209a399c3330e65294e12382da911317344448fba8aaf001c07f855713d9293e0bb833520212936121827694973d044174a4986b233c24d8c9b11099291e88783d28e87148c3a14a238832396a510c5151745252e069894a828f1ea436a40c5828e03121d5c7e30755275609689d4819b1d440664a1f8dc22b2a4f7c53d13dd27f6330928e821b18a408649fba4f249124f0c7bf1aed27363179110939344345b08119222d26de2d987c320d126d60158101120926c645c88f893030ce48084955830627224a8c1792351252e2a688248df71cfc14486fa927b18bc3e291ee920f14ac39d893c8c771cec31d48f98966241a28ec44b089a14720d4c1a904ae0e72476cb2d11d91e761d388f883d7172c30f87a30f821f3c0f592572366112443b879d253a3d147f986c91e7924e607c8f9891e717643d581811cfe3d6c0e38bf111e524262e587a724b90a062a6828090b7216c90949078a42411a443c09d0db24284443443d880210f224fc49f0f9d23fe39c88d691f716dc23848f582ce3d62477c5cb0f5606044778f5a91e746743e748ef9cfe467a476c56113d218747b0906a91cb1efc7bb8f61207d18ee291863b226523863d58fff03d63dca44bc7c10b964082041c7c10b9615842bb808285bf252c3d581df0ac218c43f082df0c3e225a463c73b1f1a46e2462c73b12124af216fc7e103be2ec4318861f03be158443b91b300a61e8c2e582df1e8a435c41691c51eee19c436487ce917f228c01548a7a4ae2c2c483463b919e18ea451c17917f1227628b8006912f46cc2748f44912b1c548cb48938a5a39c2205c40b06e922362eb909c91171e244bf4889918e422a443c09d0aa64aca442c17d049a0dca247c52d091d206e3df87bd18ed12660cd863121aa206c24c802a90df17bc2fe84f88f230c543c840818d7e44dc04042838e760a0a431c6d90f3d218636c85d50f3d216e17792e290b303fc9664361833618c42ec820b16e20d840ed911c903f1f0494947c98f923ce2042c19d010a073a16fc7e10f7a0cec16f4499903e126242acf6d005520fe28f812888bf0ef427b845f20e51cce121889108173f441b94361833617643e087330dce4a44205856702c60d8241dc1a912162cb488d40339efa2894019483184b209da414c72523d1209e32a86d316c5208660f8c2705ce2f5a0a7cdf9029e378240fc6010401206e86a81030055205e07f8fc09027100444e47d58e3e1dca37dc4bb0df50e6e3e1839a8f2f067c20e89b48f231b6c1218b628f0f06740e7438396160e0a3bad24d23f51d8612189e28eb711e43a643d18c0618141e84755813a43c2399c63124ae2c2c963470b8be6180c2794709823e39aa383c70d25111a3e2a380a120b501ee347807a8a3b147400347058a8e3eaa371c0dd23a51b864058af88d57034c7ec45a58b6e169436d87ce8d4705ac70b46a189c20b6a345c401074a170c21e843b0bba43322c5c8110baa4a6a1c0c6d9013a0e0227ec7c10bb2) (ReplayFast.packedGroup 6 0x19c414582d2917f036c895868502a6463435088958f560ea23b0c80d0b621d52065c0130052058c0654755991e2c0c3088abf07be326a342c89505b516c64068afd010a056c18b8445083a2942042c08502b60c5c2229269085d124e645810d957e0f7c54c4085878216c40ad8317088a10742ec8085101a124c0868afc8927056c18b8493131a05fc0bc81810056303c14382d305ae091c6638ca71e5e22fa086c3c10b6205fc0bc815b062e111420e85d9010a0fd406d875519ba1a140758b050ec229b44ca8aaf15be03e43dd81970b822bcc23a810c8ec329ac55687d3182516c60ad85d90ec216c2342c0db11c205322d8c15b0bb20f044f192ce87830f0458486851656056c18b8445101a323c1fa8b030c2216c2342c6851657203457e815b062e111420e8c8314a12c263d58cf094a32c14520893994d61e3e1e78aac8e53056c18b880d088a0fd457e86e10c1a1e3c2d8c5b116550f060ad89390e520f0418b8445085e0c4412187cb18fa0dca49cc3c10d091ca61e086e1101a1a1464787290f1f1b843068ac114da438458347298c1a1ca464d92b922a11ca664b8a328d0b056c18b84450dce10ba1e0c80d0e52124c311878f02b60c5c2228243243a24e41bd833907820f0c06887cb0d0a454c584478f82b60c5c222841d19061e3c370472982b60c5c22280db0e5224e61218ccb2439238606d89ed1f662cb4143921a8e5324e40ad80db062e111420e86e107ea20346418a5114d62384394814c91c3056c3708317101a24e46418a51088a10741fa88e10e531ca457f860d160e43d4557472981d61b8430a8afd14821ca48a848e182b6036c18b81530a76056c18b84450e921074649826311c22a62649c15b062e455a641d0ab02b524e6742815a8a7f24e4003853f0a292cae5618a450f5e29ba207ca6b157e103c5954c799c660d6c1ae834f1c452cee07680f114c92cce2ff85f90d4e1f720adc80302b52c9e2ee8b3a91fb14d4593472996664882249c65d045e08cc33591cf0e5210fc16a4491892623f42484c358b3e30d4859415b82b6322a5b5cb190dc12d8e6498ac091c320cc3e688e0968f198436587bf251923863e5827711c22d8a592cb6b052d0c46121831106f60e3c8c68359117631e465e8cd682b720340ad4a53811e32723c3c08b0f0d22fe5968f63050e22fa40ac44b089a001c5928e8c8813294c641415b9016056a1c7c37b02c60dd20adcafd142e1024188815b168e069c210826924d618443e08383252e2054582898d157e0e3c520841119820dbc94a88cd0b3221141ef8a9904860cd465f87cb10be2d3c13f89bb0dde316c0218cd6997f1f04238837b0d471a8c56e4b4795fa184459acb050b6332fc535415b881216c44df88d302b61b8457e8f37103f232c3608a99047a29022d8c311166a087c57e8311083a1f0440a8c87033e09a440f833f168e16c450b8cc3196223225a3d1cf048e09145a34ccd848644aa204cafd142e33345568ccf08122c143dd909f252a247c5208d53133e239c56e4ccf91a633044648a251f062c124cfc0a1133d33365358b05142e1f4c662d24f1559330e92a8adc998342ec2e18a40997f438455f4c9b99362a2a658cb05187a29aa655c5a10b6a073a652c4b51d19326e54e90e114b1325e1ef8a2e99272c1c5578a9b0652290a648caaf153e0f7c54444098812105c5614c8f95fe2af41ef8a96991b14c4574434782ca0d1a1b1c5170a3211f41b146a189be1a82645c80b160532265838a6d14860f3c5574c81804a006400880211901321e59289ec9907473c16b82db050e0a241228671121609a247dc1810f56236447d92029903473c95049f193e204fc44e8c0e988f170c0c9882322a12d2e16982db05121ca2525c5c3032648fc8a8458986d6292c2c4413993da04e43314397883a0ccc1cb87ab21f6315a5a2c5cb169526ee1bd89bb05a92376199841d20064ab4205429b8666102c20e8b450e662374012829a8e8b31dc37d8c468cc7198c33487450a2931fe2e08fea92a318c458581018bb2066c7e0895102060404015817f25891ff629580f10e7643a446488b5144a14142f287fc9663176436c910b013202340158101097a4132483c0f1120d23d62ec85571f9505be3c4816b02de073246cc1810f563d6c73f88d8914f03ec0aa449f8ac21e8c24f91b2903b08d440e43618336082c5988631114e2c2c1b0401b9a360b8c695400f801e006c47a4c7b8ffe0242623c2470ce1056e2e5841f239e48340ad4b0f8a662c3a0adc5cb0ac2107c0ef8631034e1f041cf834105e2056a15ac5610569056e0ad8a46962f11dc82685d51fad1ff63dd84170ff927f61088421219127ae09a82248f43108c83247198e661e84370439b866e0e6a127c657049e1c644f5499b8a62311a3f2c89d22c10abe1578b168df71f9437d43ed9e320fb247ac99b030923962d488e488bf48e422f463b8c1e18ea453c19f114d0d8692b83609087082c42148e18f7e27f2053c0a711e917b62e588e08a1f031428742e585ca34021d5c3ab0bda1f3a63cc24d06f6012c1694c758f561b82637cfeb15590cc619888cc9883175c6204625880e1892636d0371fbd319638f80db0a9a2faa42ac19b255e2152103c19b040e3fea4f3caa113ce28d2489c5c31fd62a821bfc09306fd0dbe486836f1225)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235443d8a251142157c39a853b14e61e8439d8a7514fa2a0c7df80ff11ee01cc22c87b50b42180c25d8c4b0ce22d3c92e455f8ff21fec3e987db0f762a1453a857114e514ee0ca83a50bce49c2209c63314ee079c29d8a2d0442170c91684290c7a247c46487f9242603ac39a81011506104c17d8a7d0a8614648718e5e8a7729dc1fc8a75070604047c98a850c22482c92f88c9119629cc512924b24261b043e085d923420ccc0cf902b0e6a03ac1ce8a7f0b1e104c2058a7d150609947cc90f30f9e29e44458a7a87070e0c53b450796f61e741f28a7f02d621dc542438394e20f947d441ed8c2231aa080c10114e62a1c20b8e4d150207b453c85c1227a3ea2080ca8715063934540808314ee040453a81e987b6421a080ce4d1502020c53b81ed14f2280c92a88d511422794202843b0706295c0f4895712a61e8443c8a71044a00bc0808a7e870707b453c8a031c9a2a0492a8507119107b650185d503da23241c18a570a0f30f454343838baa07a423b83830c5e255c4a98507033616e42b38b311505141e2ea8e4d21d629dc0f688d51142280c4f281e908ee0e0c3178a2d044a140453981a70b7217f461383250ebe20421c1ca870f8229cc20b87b51c9a2a041c18a790b820e647d44383950e1f0453984170b4607b44648a25213e3ea20f6ce4d150207a450191fb1e6e29ec53f845d10c62a0a0f4ca8714fa280c39d8507145a393454081e90705074691281d103d90e0e1c18a568a0f03c439d84a3097f393454044a38a56170c2f090088707280c07884a314ee234c1c18a75150e29cc3ed873b0f76141c4cf8a788947280c7268a81150e0e462958405120e17742ed83910b2a418a250ca7d12a614ac2938b971406015c53c433180f249542998330892f29dc1f28a848927125c25085b888db2c0c221c3e51531108630f8722882b14a456e440f8466443a204cacf15320f5c55f422b8c3e1fbc393846d04550f060a58643167d0e7e32f893d097d0e5e569841b14bd0db61538dde86a70d4c15c82b71b150d4e6bc82bd1c910cee336829d09450ca60a48135113a454a14dc29b05560ae473a429b9c7a0acc72440839006202c0418b02843f35fc1558d788107020c0c1c00521d5020e10f89fd1016020c1948611081d020e40580830dc216ec3088f3711961b0414d8182865349a410fc00521d6202c1a9821f000a43f40c1421f800a087c5018a57150e020c5b5421f90161fa431986110676087c04186e10b760ca479b88cb0d8223742d8433b90160cea1a9c3e1157d0cee19486110f2e2cd2194c80b03050c5e3e987428623158430e80d9218903a66c880e90c2509a61b685888437402c22141d7a5e64622041c80b010507562e185c1146d020e04180051506060e1f48a988107172c3e085610f56315c40e81d50c6210840d3920d252e0e7c2dc833500e20994041837b030626d20eac7e9072e46842d84005901600120adc54d0fa904e64e98f130fd631dc788410d8c22292c1ae8c46800b200c00240f38c3a08aa002c80d16062bf4086800502b60c5c1089061083e04e41fa8421160a03cc5208aad0b861f4c30887bb122a147c666815281e7056c0029061083e04e421080f2821b2c0c57e815b000a418420f8421062e04340ea813901ae03440798b0514822ab42e187d30c22056c8308139062e08442ab83f5083e427c3dd8919122a1b0428f8abf0486075c3d5837b071e3f0c8a988a683af090c0ad90610aae108420f86e10abe18a4239831108161f1c3e6920917b503ce5b180f31482324455f83291531075632e822f0cd62c4a086c15b062e001410890610842107c09c810d16c6090c06d88bf25a60cea09cc94702b504360ad831701b63374002821120c2155c20f810d027207549698243117d07560ad800520c2155c18b80db19ba043409c8421083e03cc5208abf15320ca455640f381e62a7209cc73d02f24b02086c15b000a418418b80db19ba108420f8139021a090c19d413982b600148308557083e4b1c249400d8f32274a002c15b000a086c57e815b000a085400685b081e70f7c561400d96060014006861102b6085409c8a410b8642ec46586c101e61074935871881e724e4582400d82b60014134821514822c1453587d30b8642ec4668845119228947be86110326106c4be8b8d24963124910898713162a645748af103ae075439c87370f6e03cc91490350dfe2b74006890086771a14010918d17a909a60ad800504362bf40ad8005042a16c4581861102b60014134831701b6337410a81391482170c85d88cb0d82090c66b82d30e2a0a1c19d8375081631d219dc24306760ce48a9922e84d3056c002821b04d2323c0ad800504d208542d8426982b6001410d8afd02b6001410a83c114822c0c2e1861d1292172c0ad831701b6337430890bb1196219c20a841d168a1e243e5879906a6102437e88290fda09a43e88c811215105653585c32176233442288c91efa1e3c5588a9d10ca10548258af5244201d429d920e8783056c00282150dc20f0479b45b1881e1844581440f8b62170c31c88c91efa103a2d8ca331456438452243c18dc2207c581408585a20b1477140058ec2001404283c102b60c5c22285b1085e1f041218ce50e5215842e5817b0f56315c0a3881d06ea1b2c19b838b071a09d422589f11f86) (ReplayFast.packedGroup 6 0x1c4764499800e126233ec007103519c600388288cdb001c41d4669800e2392331c0070d55196e00387068ca7001c7bb4651800e31da314c007108517c600391528bcf001c4f040f9800e03e22f1c0072059178600390be8bbb001c36245db800e3d0a2d8c0072475166600389fa8b13001c7ce4571800e20e22b1c0070e210976003825c8abf001c6074557800e242a29dc007165914760038f5c8a2b001c3ee4507800e2d3a222c0071f8510be00386e486ff001c7b0431d800e2412146c0071ec5085600386708057001c015400f800e153430e85612395001610a831d000a11149348947085d0016003809b042a3cfc0cc85d90f0e3fe484a831d24f219f4002800f06fe434c1258b2d00560dac5d5923b07560a341ea44bb813609f2250c65d2335118e2318ecd05463bca231c2b9054e3ab21e0c3c105720af46ca444d889a0aac15c8f14889b3b341598eb488970a7469644499e2a0af46d7443f800e305220fcb5d054e0acc76c43e987d20f8c568441d8bb21f3a1ffcb0515fa29ac0418c1087bb32a47f28c0c87833b2415b8dbc863f15fc311414f82e23a7200fc01f029e25aa00ec027002a008c00e893f24ae19420a7c31f029e2562191cf371f022dea18fc7ff13110b563b582d8829f0f944c84105846608bc66e91270201009616a86130201007e0028101004a007c1198235020a0f341f483dd13ad041600f8005020219ac119822f0cba10fc309880b0e55007e00f8025087e00140808233045e184c11782350209007e1198235079a259400f8024820b1fbc1ab40259532201c0028101046608bc11889c1004a0c8c309876304ed00960028101045e008c11a801d12560c2401289b922e2107420f899d020a03b41e0831f029e37ea1e0c233045e08c46f682a31bb903be077891a85274a7408042758be6451a070c007046643fa007c215000a0c7433e809b001e03848698c732481003e0038019001d038613e924304e9037e5358a41160a0f3c2038aad13be05ac43b837715f20ccc3068b348147170c0c983ff074a21040db402991a600140808803157e0f845814025800a0f84080401f800a0f740804007800e263200bc3130201001e4048007101625ba003c01725c225cc4cc801f000e005c2ab862f130a17044a08b0b25ea253c87a8962803f26644c280170aae118c4a7401791822634283829301be001c31985c3002e26643e9801f126224cc23190bb125223244658a250d822ef4202892f0ff2483439a85cb0a2a284c29c823d126a128449683e712fe05ac080878919e1007e06f896f0526170c00b8999217623245128bbd11aa20dc4c68507000e11342258e8d01d6205418585e307b60f944e389d1137e26f200bc98d000e112400b8b7d1329005e00b856925c9005e4c680170ffe24ea00bc977002e007c01480250ca614c425d829301c2005c00f898d0a0e028c224851d00f211446ad8d2307820c2c6a4451d931a25cc283c0070892218225dc0df12dd118e2e18407245a10a448f87f90e6a145428e851f01d62c7c31e429381c2250210cc4871ab108363e9843c81bf200c32d8005101619a4395880d041a001433480250526005c06f82d704da09bc4058663190e27b40808449133231c491c821912ce10446d081fd25d9086620f916a841b202c33480050cb6200c3958005002e009406f850681c3038440680e110062654070800502020fa41f0895b12ce234c2af40e192de03844ca902f04322612070c80101c226143f480070c5e2c2c00b8029004a007c328894f25ca43dc4cc40e181c220044c292fb0fd2001c3178b0b002e11342b18029004a007c0cd89270ca225bc4cc92e50b763cdc63688d512ce20dc5c48b7312ee03ac1858531025201d479f40e181c2083c106898512de086497789948433005c012801f000e18bc58580290ca226642008449227a0f942dd895b1eb6194a070c4631006118c10c80e10abe12ec29d455fa5f6001c3178b0b0892005c0148025003e3d6c3708999130a16ec32890f5129d14ee32d80050cd21cc400b82510a0d118e23182228a0f19a4012829305b1118e32189d885af118c0c7c2d70201038600b802501c2263422585d9000e18bc2b184bb033616e43da8b0b1012261400b8029004a007c0c7884f1332249c4b989950ca2105c29984bf8b8207b225dc007190e14e44ec44a1926a284c49b90b312650b6616c8a290201125e25b882d09e1104e2dd860d0c72235445088c9144a21ec200853a87e700bc21d43838a32146c25d85b308fa2d3c1d541e98fa60e9451182e7178104068758a770202101454341019506202c25f8a77020229d40f48a8282030e0c7c98a85150e040453e83f30b76170c53f84a114590fce3e983f3217504065438a7707063e4c54281012002157c89e8a73092e28b4209881714ad104e7c98a850fa6157c85d88c9144a1fe439a88cd108a3df489e8a730732166428f895712a620640f784130a0e074c0758a7f14e220e47e485190be217b224bca7707063e4c54290010abe42ec4648a870202216424b8a5714e2104c47d8a7e8abf04042e185c1145a0e0453c453b832a1eec1d28501215e0e1a209c51f0202243c909873501d63e649088a790a5a29ea1c1ca8714ee04044ab89530706104c52b853b258e28b229dc10112ae254c2e1863d1192)) (q (ReplayFast.packedGroup 6 0x3a614c80e8904f209c0804835a256040239ec73d02011ca6394810085030a0408046a18d420402416c9bb02011e8614c87a090530a645fd424f849e040240fcc65020112be14c84ae90370a648ca4817853241d240ac29917291bee37d810090232d04080480d949a0402403ca4902011f7e52a81008d571aac08047338e6604023c8c791020119f633e81008ce319c408047dda03a0402336c66d020106e614c81b88f930a6481e46e38dc6040219ec29906791e5e14c910086970a641a5475585322752398ccf102011cbe14c8d64819b0a64066472b8532273a328c6510201039614c80e48e4f0a647d3410f821e0402055c29901551c9614c900a8e3f3f6c08047158532437a389c299254d0a5614c82948e1f0a6493047078532438a370c9db02011b5e14c90408cd30a6488c464fa4320402316d1ed0201186e14c8c948ba70a6432745d1984204022ccc8910201163e14c90568ae70a647bf455f8532432a2aec2991769152e14c8baa8a170a6446d42bf85320afa1f7c29907dd110e14c8f66887b1c5408044378e260402168c2d102010b361668100848b0914080424d849a0402128c29904a10b16162810085970b2c08042c98592040206ec0dd02010b1e163810085830b04080428985120402145c28b0201035606a81008487090c080428f85320a3a210c70f02010c6e18d8100862b0c5408043b98e3e04021b1c2990e5d0c9614c873081cf0a6407342db85b60402189c7250201091e123810085a70b4c080428785321caa068c0d10201035e06b810083d30a1c0804147960a1f4c0a38a4107ca2a641ed8abf03c22ab40f482ff14d507865c3861b022226fc535821d196203b47f192bb106a2e0441f4147960a1f4c0f5822d07b62afc66285d31312067c3e08333073a0f9c080888506661f040a38891035209643cd853b03c108de393810083c72bf460c83ff15fa036c58281e30a1629ac11b8a41041e0c9211bc7d307ca2a6411b82ff822226fc5568ba30879078e60383ff15f2036c5678ae908860bfc58283b9155a08dc0f38b050fa60ccc80e8cb1243a1e2441a88bd121a05ac3f685730996131482a40db95fa285c210850b100211b45828a17148208ec06d81e314d6084c21b887915e21d2455683a50e763a3a0f1c801160617440c981e303d22ab20f1cb030fa626244be8af103c60bfe1f3810083c71f040a383330352090c189901d16961e6c06b80d10abe14ec2ab8567127a0786207828c81b72c144008b030fa60bfc5358407032607843ef87f903a6247c28983e72442040407580db0ba20bfc535854b0c362c143168243062615741698749096a0d8a0f0c2ff14d6064c2e88f850a96186c4008b030fa62624316873507ce040406d8243062646dc2ae87250e2a07840f1865307560ca43cd85988abb036c4c491b70e4a1c544be866907562bc480d85068477200411d450b87fe2b3a210cafd07fe2b3c582822d10022c0c8dd8ae9042e174460b8af9215605ac0be86d715ba2f1445e8a25177a4a9455641e98fa607a421e440981b604021ffc80d15f90fce200913a845b08b41f9880108da2b3a1f9c22d15fa2a64285880f07fe04045678b05080e1894204822b15f23cdc464885b07e508ae3d1861f10ee05fc00f87e11e8a108411587130ca611c21ffca9907c62b3a116c50b03ce001440688030dc2163c54c8afd01062ab42ae8a17160a0ffc58190150c2244f4578822d24be170437e8c8d11fa2b72370c1e70eaa23ec2ae8aad01062bf22c7c79711f62ab42aec6e115fa16ec30690f51609142e2858acf005229aa285c1eb160911565d1843a882b235445083f283d707ac535819b064a4b3c50b43f18f763f7c4a18abf10b22bc2192c3250bb22c0c20287d3033626247aa8f3f0f0e2b7404b846d255e1c1c3918af1082a2cda1d7cf6d00550c96088880115fa1f5446a88a1064a2afc1ec83af02010c962ec811103362624218887916e6130c5568ba307ea0e4421d8af107423cfc86a810303962a640228177005507ae2188987131629ac107820b15fa203c50b87e90faa232446588d5144a1b0445083250202142c1d98ba3080a10ec0f58a9907e2161c3d289bf2596223c57c8cf1155a49ec57485bb02d61eec4d9856f0ff61f643eb845511fd07ae01783a115f207ac556450b864a0404535820f15fa082c55f83af8862285c3ea88c9144a3f7c55683fb0fb61fdc3db87b90b1e1fe446a88a111961b044c58987035a2e8c21d873707ae10241d785870f4a220c57c8cf10aee235c306816b15ba114c2b7432594d60c941ec8abe864b0a641078afd0862082c50b87d5119228942ec819b0c6226243f081df07c62a642c38c01137e399c57c8aad0c1a0c941fe87bb120e1fec57887350e46001c4e68c590a1615744ee85fd0f9216e23eacf3723f6495457c8ae924ce2b723e8c6530f9d1616000829d0546313a10dc58504351e3e1598dc0835f06bc54b476b86660dd23b0cd7f0566362a3a2c74505620a74683475f88fa146a3a2cd09054a34ea1c1c2bd1e45001e00383828e87001c5994311800e0c42207c007081d04e600381388e7b001c3a24729800e4a1a391c00722f51c660038b308e23001c62d4707800e21521d5c0070755081e00382068dff001c4db46e5800e2f6a362c007178d1aae0038a468d0b) (ReplayFast.packedGroup 6 0x51e080822f0a9a00d40a3816d8b36054c0aa8b7300c6198a0a3c035259a3f0410983e7159a279c569413195a20f9c1838b07155e290c3458afe81df15340a980d301dd03e6026804702a103be2cd869e817f027c381403581ee02fc1dc81b9006a188407782110bea17cc0fe814681df03dc05f83b9006a13bc38686950c3a18842f9854d045e0c840ab804704e2098c2f8825101de1d4432987d10576168406fc6b5042902fe01a861d017e037c097813722620b5c381858f0e09037e01a861d0a9a037c275870306423d7a06fc54d017e0ef409880db0b1e0cea06dc6db0ee502fe01a861d0a9a0c6c08784090e061c1404f86dd0eb61bd40c74035806a0c8407f80f70a9a1b6c3b980bf01b61d3432a86af0f7e037c2fe80f90e4a1c541de40f9845e043c1228bef0dc9037e2a682810e4a13c206dc0f701f61bcc37880da817f03fc07b80fb045e18c412182490b1e00ac16b856703b61d547ac8bd90e9900d619080ff01ee03ec075854d045e130434a83b90e3606e405f85a10b4620242e585d90db617545f780f90492202c01581db01de1d440b680df09b61d5413e81a904b205ec183803503620e945228a37147628fc1418a3c83632aac5518ab115520a0c55340359dee3bec01a8d468353076c386871b077218c42c4808302f7287c5668ac515920a0c56940df8642153411784f302ae180c13180de82db04bc0fe84f30c06051e1e9810181062acc1f08ad081f303dc1dc81b90e36153488f861b09e6011c07c860502ae08440fe83d30a1d037e35a82bb0cb502fe07b83b90e1a1c6c34a80fb0a9a08bc05f80db09ae086c06f804704e217c412887d101df0dc4891901081bf03ec3b1822f017e03dc1dc870d0eb21534190871b01de036c2fe860509b6037a077c22f017e03dc1dc870d0eb21534190871b0bde17d427780df82ae07e410881fd07a6037c01582490a1d037e1dc8695045e18c4009825104fa0bc412f839b0cb5036e3188bed045e00ac33180ee817f08bc05f87f51e6211e432d877d08e102fe2a680f90c060c8411780bf0e9e09c4363845901b6178c06980f702a102fe2a680f90c060c841178631017e16d42db85e301a603dc0a88f5104c6037c3a886b481bf0ee434a86070c0617cc386822f0b120a4205fc3b90d2a180c38d822f017e036c3a88458817f153407c86070c0617fc2f983210c62198417880df01a603dc05f8209078a2d9a07cc6030be60134077c05509e5037e30386030be608bc128802b04fa037c3818f9b23321d5410040df845e1114134901081b7196c241878081070f9c1ec8ac080db054c5b68150801f18742328543096a45048d8862f06fe003c188919080b701ec3d4837480a301b401540298bb210747b9908e800b0144401805107fe00140148a6a800b01441ff8083155a2c143dd841900b629040028a1710062c0c3e986110732497c80a8bc10b82323457880eb1e922b7202dc05107fe020c55683cf160900a65818b05005229042e1808318dd01465678b051312051c50b80db0c6610140808051157e037c52085c301f203bc6368639155a232c360805b101e15a43d2857715ba0f64403824d0c5a30d4574405b8b8603bc6368aad0f82069c02d8af907b6172c581816d0c3e127c2f640ef8b86016c30686110c1e2be45818ae910ee05ac0b68aad01de3f7a0b6c9e90f56172c2b081a718ae1d0c353856281f3037c52087db080a29ac62f83f9245a1ebc306860f0a3e247c5818af915d21fe42e5887712aa499c39a817b15ba149c57880f92421037e47a8a6b21c2182c30692c315f101465828051155a051c50b84050202036c0d487a502da29041d280df05be104c57c416d8b0e2be4306816c8353051c80080da80a3051c06d8633101e2c140a380db080a04043e089bf14d60ccc02d89890f4a1f841ba837700a205ac27e8a410852064c4be81a908e21f74578853b15ba2e14383851115f2061c859856721522ba20b6c5bb1e6e43d44648a6b144a0fc2080cb05028e285c06d8a9902da2ab41eb83e5157e2c0c1f1810115f216ec306841321ea06c452041018fc2187c43b91b30f46014c3f98293020210dc86b8b5b206a2e9c1f641b1928e29aa0b6c14701b618cc4c4880f0f8207841168a4102da158430f85cb10ee46cc3d1916d02d609542bb87cf0daa032c0d1816113be3fcc3a18a6b056a18c4657416d94822a6457c818906460f5c0b68a6b157e108c71b41478362051c0f0ca99074e08b45204147960a10140f08aad03620e945208147160a18cc0f5880f1f5a23243ea41e1960a078446488cd144a32c461e8845137e2afc3ed83db07b2164c58187a503d629042bb86a30e6107860a386330faa203a0d8c147160a044420284551136227c5128d530faa441c5814147960a2bf40a3861910022c0c3e981e103c62ab41f28401177a2a6448d891f12420f6c9618e59108a144c4508abf148205ac0d8843b05fe065408c840c83c72bf40a38801160611b43d583db07ce1f7455f41e195fa2004236814715fa18644008b0304562ab40f185c7022246840f089bf0f56315c10e85ed1abe126c322422b87ca0e9454c92c31481078e11d8afc828f2bf40f1814718310406115810084370a6410d4839a43a0402250c299094102160428100881f103c080415b82b6040209cc1390201))) (q (q (ReplayFast.packedGroup 6 0x9c461d867905e6180c5fb82cb1722000461382e117ad180e61984c10bfa17bc27c8ba9058e2e2c00042f385e60b922f9c5a70b3a129c13884a4883330b4601835d06dd0b962b085a70b3a2ea415e82a5056230fc0008c2705ca09b48e08b8317ae044c1378b831866169c2ce8c3b0956122c50642f3883201345fb855f00022f5c14e8c2704c20bcc60f44198c0610642f946038b122fdc0b88c3e8be72e4c00045f1856219222f6c649053a368a147c28f1b4d030e0618aea8bbb2edc1558bac8b8f0adc759438f8b220e3c0b185b786ae07622d8c2ab1b25168e2d18ad50a66283a2d1c5310a5a28322c9c61715fd112e69a82a31a8510d621a82ab089634ba2c8c37b106607622c5cf7124b1162661f82b91835161e10187230a3915de40580048ad3359c1538d4289eb13d47b9455d9cbe0a8c72245119c8a0ae474e436d984a0ae41b645038a060a9c15c8eaa8a073bc41518ec8899734b41538d3686db0db461244a39b7a0a9477844198546306a061c0c31431100e38383c501750b5616a849287071bbc34a8324851f0a746d740bb8e0e1c3c05d828e86df0164546436186760d8415882ab053a38ec88f8d7c86c3395c15282a31afe447c71e431b82222fc2124c5670e4507be39d84a283bb1cd451041d980b2202c5464139880210ec44d889f144a354c09bcb0d1365049e058875881db044497440738966148c20180f5049207bc8fc85970a05016654c8a9d00b229640398a8b03b2202454b881903b901ce0938a9d026e28bc02c8a5906c203b407a8a0515261ffc54d8073119242ec2e08381151d01ce54e805914b2101c3ff8a9b06de1f4c308836101da281407580f5152601cc2a1801f1f5a4b8c42d8a890e6a48447e483e715222a3c18d852d02721e2448880da86c3016452c8407242623240ee8209a176441c2c8903a826f202454b87ff1536487c464805914b206b44048a97242603ac2038429245a247c3fc8735086208840c9897d187a216c5498a0521e63f242a183211522224c547405980b22a2454c8809152e2a743dd8401026e28bc94a81dd8ffe2a6a09bc947140a2a6402c8a8907fa0c2c09b8a97153a1eec3458391145e2a4c3ff8a9b073217044468a8e826f202454c405995322a7402c812790122a5a02cc05915260e44502812715163f0443c80eb025e04dc07b863b1522051c370841905b5049e02c8a930722281409385231522051c1ec86e0824f1f6c1fd80591526049c51785c30a21049e02c8a9306c215a202cca9d10122a5c20281a70aba01640938a0480b303fc104872103ba0162093c5770aba10c4185812701d63f0463d4127951e495446a88370a66049c2658f030ed20e0c18a44cb81821d9c29c877115223c1416d84cb105e3c022bbc633034e007c21884050b0e2a5479b88c9144a15dc5458fc110f203fc11287c1256e159c38c458793de15842e48903127a1f0c37f85dd0f3d15de3ed87f70ff21ed439a858a8ad30e445024563901200122aec431084631ec00245138a4e144690091b88a1f3f044f588788907120c2d8448f8b82123a27ec4830fa10e7e2fe839e81970084065439786220e5a279c315104d135e3178b16898f468c01244bb8d9620c20f1c32103c5056e18d815a86a31e141a8429f84620a7a24fc4210df5124e89382d28907207400f447d989a007a236c2350efe0852232c04d05a213b4073445fa39e1aaa0e8c0f50e76074222dc9b124410bfe3a082fe85b7364416d43f187e20b4a22ac5f30d0510fe32e822f0cd60c94309443781e22bca21ac6771a5d10660dc912688270004206c29d054e32ca1ffc2330cbe199c377845e87f3449c1f8c76905b10fb618a8243011633821d1c1470dc10e6e243848d1a7e0a8c698437786ee3aa415c8ee286ef0a8c1538ebc86a30f2c5b343298652313c1598c5c86530aac15c8cb2852701840704115822a0a4c6b481231b950a4e08e918e831f0cb47388dd50232349208bc18f018e0a4c08b8d108623100c2028a6e84230c44788418f831e084218bc31705660ae469743179a9e0aac69b431185723aca10fc3110562087a188c21f056e38f217fc47d0d8e41f216fcdbd056636b215dc0b70cd2157214fc0ad00d600aa14cc53b07a90a4e1498435018d0a4e21a8c0485070ccc41c42818f4a0dea134c33306e509563e0841c849b361c15b8e4484933df4464884d117232642c69016847730746178351185508b60df8224831717640c5422b890e19e4263421d803201c4372421b95a628d456889131599084e5698ad1158e2b3418b8ac8822f047408b8d08831f046c0c742119bfa04945ff41f997a23cb201dc03b1152116a0f5c77f24e504567388d87022a375203dc04700f609420f1c6db097507860bc802a83631a5c92d8bc9092506a632a8b46831f10d46fe81131b5905ee61c8a35151a0e8c550417395fe2b341ed8abc81f30fec20080f9157905b633f8f8a828f00d400240f99f822aaa077caab074a28fa05fc981203e109a01ac22f0c62153401a80ef06360ee4087881f1022102407c869b02a202fc1948087013e09c42f18567053e1c0c0ad861d1eb205cc098c653055903be3ff83210262084407740bf8a9a08bc00c802101a6252c21f81510c3a02fa077c035045e03ba098c54d045e00d40a381011f824b340b682130261) (ReplayFast.packedGroup 6 0x269a2f8c2b11a1917b615982bd1a1115d631f85750fe2188a2efced9054a36b2147c28f056219322eec5dd05620a9472b45dda5d635fa2e3c5c71cea0ac46c545c7857a1d822d5c36b23b915e63b187510f5a196a2b7c37b106600222b5c1e10b9a1e1a2b2c0470c35037e2d3856501bd07be07881ee8a9312f401545358ee6001227cc549156e13e45598ac30f760df4513836f0a6a2b045de92950732247c51985bb0b82354c55d8ab523f606045048887000915262a48abb0b7613e4561837d144e2afc89e87ff1581152627c8ab3157e2b0c3dd837d144e14d456083e5252a076473f8a328a6b1ffc55f44f990162afa265d25f0bbe2c9a255cc2314bd07860bf81e0890305843044051a0221b1402886e488e31174430445785862b22218c3e906dd106e1b98c791531106637587e688271eac00f87990f4e04c4240821485a70b4c5bc82da881b08bc119802487ff139c1b1421184220acc1558ec887bb171c6d641d1883607421e0c5330a6214ac5628ac71ed62b221a9c5f10bd90bd663c837303b10a563f0829485e7132c15c82a31a890b963b8876907810b360268797015638d2161c3e515e50a8650c803d143509a61118352847f08941a941cf86ea07620c1c1110aee1c4a0bac5dd05620adc627416f827a131a0b6c8b90a1104f637a86e9004902a650483db07c2060c505407b87be2aca01ec4310c6600f44ff8223140201ec50380a9019b0f9402c40a98dce05ac48b8a13011b215c3c4807f800a1b6c12a407b87ca2cbc02c88f3142500fe0cf9099066609a41318c28807b00f401f87e9086218cc4928a0713fe10041f28bbd227a016448f85c10b7630046a98a0d1426482c73f880f141e1c642918a10807f0f9401e89bf00b100f61ed8a0880771f040cf85d90c1a16ec79b88cb0d82429c0b7856e806f022c015403182822d62016c5770201002e5308ae1121e2b6a004c1d91531000601687cb005a00242b08d01045e17f42b3859d006200dc0008237059e294c39440018b4e167425680090ac234042fe85ef04da002c0008bf70fde13da01bc5a70b3a00c4256802d00121584680869b045e17f42b285a90bde00dc136800b04c600045fb83ff09ee085406686b4806f00b4004869b0aca158412187b2806300b42b080091a0215142a4849d0b5600c41b88f57006e060c1128c2d170608fc60140378012158468084e10a8a15242bb822505c900c600485670af2002439281830ac234042a28549093a16ac7ab8225083100062b0800108260b0c01d400b8b4e16742a48f788013002c0048371005b16a423840098b4e1674932800b04860024016803704da1a6401885a70b5216741388263094a31a440a8cb70d6a01fc17a8000806f00b401e826d1966104c15e8037176d00f6121800a805b002c182802d000200f401f840d048500fe14e82d0807b002c0168001060a00ec121402d807a002c01680090d3200c42d385a90b3a00dc01f8bcb00fe0b1c13884a504c6205435a403f80160acc121403d801216742d387cb0955002603d803f001200dc000803d197501ee00480310b4e167413782cb095604f4974403f801200c4242807b07ba303465486bd007e22bc415808d25d204442f9809f02662e3c5b48be6811b17fc2b085ef05a21fcc0ba8cb280f7002401b8001007b002c14e8242806f00c45dc4009801600c4242822f0b4e167404684ab094e01ec0b682a1006e2edc0e7803d0eca1cb40048bce806f15840168a1f006e02a2150cbd3005a32ea0b6c59d0b4e02340b641cf8ac217bc2ff87f3179605d63f58afa80f7002c2ce85a7011a12ac03d826f07b901ee182807a811b002c242826d011a0f7403dc07b005a2f4a046c561143e0234054cabb07b2090a046c561143e09b401b802d08722eea01bc3b30ac2287c1a68bb71976303465486bd006e22944558847107a0a840ba8c9f0666328c1d28aa880f70f740168ba50ad62f0a005c5a90b3a073c03d8183039e09c402380a9011a08bc2b3859d00161a645e480a1196a027c13187ef100200ac16b8225016e2082005c1cf04e2002a0e7c59d0b4e4992054c5a70b3a02a20b6c26f095502a6137826d095502362d3859d24ca00c42d3859d04e2129409f92e9048e002c5e4805d8ffe0012018c0310be6151c29a85fd0b4e16a42f7859d00ba13e404684ab04da00ec131800100fe1d2435a408d84de00ec00086cd00fd017601885f30a92139c02e826f17ee104a02ec5f309ce0134018822f0ace169c2ce84ab04da104c0588cb5005500ee152829d176d00c60b6805d0bfa17bc01884f9046e15842b2816d247a0234163800109822ea46198c45180602a401d416d811a17f42f7803109f20b3411785650ce20b1c0c185f30a8a152424285a70b561674371816d167a1b2417984aa82db15842b385a90b5616740c38371039e09c420e408d8bfa17bc01884f9045e159433881830be615142a485a70b3a023411686c9095502362f985490306151411281ad0bfa17bc01884f9059a159411b854709821584121923d174630346548cbb06d21aea018c22f0ace16ac3948031011a3d5c2b0856704864612018c2c500020b440c185f30a8a152426084850ac2159c2d3859d044a22ec1798c3f1866300c5c184ab0cfe00c422b88ad11e205b43f587cb18890bce1128c33045e)) (q (ReplayFast.packedGroup 6 0x21342ca816c884f077c2118b4287ff343c6e9848b1bad0dbe121827e85e30c541218651004908162bb8be9040907560fe92af0e4505f62bb8426807f16fc30a8732800f05f401f81d5156a001c56e41d5807e0f6c56f87ff15b905f64048adc8173169c2fe8c3719b602e4656403f8aee2b12005c6db0486187a003c7ff15b62b7c570836f000e2a8c3dd8401073216ec0ea88d915b1001e56d87ff06de2b7c57087d312e21f044df8a61000e2364600803f15b205ac0be800b1e6e215c0e8873511921e2456b9213083a03ac3b68a20800f2b841b789bf14c2101c56d87ff15be1f4c4b88a3705e248b4464891f24264b8c0758735187a48945068ad70a8623dc2d0800686df15dc3ff83ff06dd10562028f37061610520e9c5770449037e2bb805d03a609044648fad0586037c44b845281bf15dc3d580de858730f450c42418b82495485d8a1883a715dc02e85cb080e10d421b88c903a6225c3d5836f07ca286456f901523f61b7c579824115d5074e28f8407007a0b0c56f85a312e22a8c3088b8d1652074c55a857100090b0e01e85cb0dbe118a01ec407007a286480a8af2807b101c90f803d202a47ec1618a3b15c639fc02c446383ce11dc58a84a51912117490f803d23f628e221bc4350a3e484c9718fad086e03ac27f873515463d1c55344358aee079c111805d099610d4464843708a730f450344378aee4b8c39a921301d6017420388970f560dbc1f28a1915be40545798fc9101d10d6905902515be2abc8848a428863010c02382da884b191c8c9848d08690ffe2bb8ac507ca2b7a1f4c4070c4a10ea1eec4a30ee20b5a1bcc14116a50d860ce88e2868b15dc218433d833205dc0e6431f8aee08842ee430d8aee109205cc0b90a2d0bc60ea90ba83831b6c002406f85ea01bc0e741bb8382485c0dd82f0860717b46a742df86060af416f43039e220ac46de42a19bfe0a9c6f942379dde0a8c76340318ffe009416c823700620a82172c49309ce0092166c35d06b6389c1538e208543496411bc237004a094618a8004845b0e2c17a4037980200da0dcc2a1142902ae02680aa825712143bc41298a9a08bc19080d901a604a473f870282531c1436e8ba10bd6480c0bb8f6881bf0f941b7406f8a9601bc24986ef0fde1b5c405854b00de124c37787ef0dae1d9c348832502ea2ddc06f87790e1604a42bf834a825301bc2a584930dde1fbc36b876304fe152c03784930dde1fbc36b876702521c9c0dc8153037e463206fc0df0a9601bc24986ef0fde1b5c3b38691064a05d45bb85810afe1c2c1a540df8a9601bc24986ef0fde1b5c3b180df04fe04a62a5806f09261bbc3f786d7101208b410f40df8a9601bc24986ef01be02748c6875881bf152c03784930dde1fbc36b8691064a1c9c88140b387ba0aac1588d9480df1fbc037804b0a962e4c1b184a10dae0ffc181858509da13bc375849701660584015858506061f1c3e687cb17e609fa037c7ef1726152c18185850252037c3328691064a1d8c40587c70f9a01bc095866302020fa40ec412b8a961614181815f05e209da037c6650cc201bc2bc41298fde1bac386833d10120c7a06fc7ef1726152c348832509b6161427783030ec6012c6c282150a0e1df43cc84810319024613185a901bd01ee04880c500f5049e02682510cae049c1b041019012202c08087ab0ffe04a41f38a0b159a297c5698b19143d04a65838a6d14322bfc58c8afa82031eac3c4880b10121ffc094810105ca26fc0958aeb01862c1c5688aff15f62abc307897f0a620c342dd84010f762b7c8c086a901d61cd47e4843682570f9c5668ac7143e14c48748c51119504a640587ff020226fc40487ab02522b345688aa115a6318450f4129901204041f481d9137e0b941f3830d160e2abc4c881290ece1c5c3b187690e1a194c095841d044a3e8c521412b95fe26444c9898f0f121eac2838afb0d3a183442b8f370b7605ac46488cb0272289436083a5136615b452187d90fae113c3688adf0a66114c4618f0e8253202417283e715fe04041f481d9137e2abc583830d059a1e243d58afb0c1a215c79b85bb02d6232c46a81390d8220dc1d2856d1486113c368837915be01d4299812b025203045aa8436859b202417283e715fe2c1c04082cd068a14e41abc39115e50d164048aff13222c1c1de869b17de1b6c3e783910bce2bca166c08110120b941f38aff02020fa40ec89bf155e2c1c02682cd0abe39fc36d8afb083a1ff42d98ca515e50b9650583e714310b36404808117ee089419d85a50599073e1ab81ce81030b940408345004a0fbe36d837587de1dca040c34505ca164436d804b1012202c2c5804b1ee2157c112822d08c6140c179836d035a123408d8080868b202416c85b70b221b6c1ba880b04d208fc20e82550f7a0d141df84c3124608b4285827a8b6f16dc31085910db6107412a87828c4315dc11f42e58a3e188417282da8c431dc401280b1102e16421e6c28d079a077c216461f862a09fa30dc8cf03e106162f18b7281e70614079818c83f300e40fc46198442051c112442f8b5a1abc217407b80f62b42309c507066e0dd2143c6ef050d128e25182bd054e3692301cec11a65086610c8d571e3a122c7904219843235542468f1e8433122410c443f846610fa2f9c5f3135a0af44d445f3935e) (q (ReplayFast.packedGroup 6 0xc5c05884e9095d00d616d8035004a02c402780e701d2125c0024035852a00d407282bf010205c215fc0e5052a05c403a84db225213aa072c2bf006a2d3416d80e506f6012c1ac437b806a0dea15fc035004a0b6c058881706f5039610b829a806b01d426d844d052a13bc3e5802d228612a401a854502e100d601282db01624ba415f80e701ca04cc2a889c316e600d2277c07509b6113416d86d90952154c2a392e8889b001c24587cb089913ae2758006852b1e9401282db01620a547e382bf06f513ae2458489089a1db410844e982760a6a26dcbf505662fd41558ec489b3350415389ab1e49135e6b384891e4d130e24684871aba0a9c69f44ab8952001c68a848d090e344a10cc21902bd128e018870a806f025c01b44a18c1a40ca24bc0310dc11206245828e88c73c242458f0e88af151c00344538fc205c208ac153022a00fa221c76702e105360a689c9007d10de0cd83ae886b178c1d7442d8aa6001a1d7c59b075d0f762458006815317ac003408f85b63324249406f811e001a02cc477000d00fe2b183dd142a286c02e8a1900de487c0d688c91196074c51286c1177a281c054887914020f9406f805914260f9c01f40a980ba02a2215c3d700b102a60548a18865f173c003425d851207a412e415ba3a2056c19741818302422a212c52318c50fe61d984c687e31dcc2c782d6879b15dc1e643ef8aee18621f1c57709550f062bb83c087bb15dc50543c38aee115a1cbc5770a1d0e3e2bb8b6e842715dc109421b8aee086a05fc577017d05ce2bb817282f715dc0bd437f8aee19ca1bcc577072d01062bb804086eb15dc5b843698aee2c821b3c57711110d2e2bb889680f715dc03d43298aee2dfa17bc577204d0b3e2bb921482bb15dc0ae42238aee088a15cc57712d508862bb8220852315dc564427b8aee2aca134c577159908fe2bb8aa0846315dc56342258aee28d2102c57715a106e62bb896c82eb15dc4b441718aee203a0a0c577085504a62bb8a5e820315dc21640af8dde1d64393801100422882037c5770372282a036c1790c3a07843948824806300c42fa86010bf6181c03780af09da1c34036834b092501b6057870d0d26137c03687250db62fbc32982f70ea21eac283870308f23e5c13186b4815f01bc0188809015e2fac16d85470e4a1a6c02a846f0aee0b6c47d86190b8d00d62bb8034815f01bc057802509c20fba057c5770e4a00c4270804f00de202405780db17320cec09d81290c3102be0578bf080df00c408080af009e01ba080c5770ed20404018406d80da1da4117823300da0b64190881a82032fac2a6871280df0c845f8406d881a13b4082403584420a6a018c031006a137c349870d0ed21d8c082806d0e4a2fbc17b87ab0a0e1c0c102809f1f2d01b601a80310ed205041fc87690ba60f2c03740358aee00c40b887250002057401a854d09ba134c304851f0d361c943b683dd0dee2fbc10240358aee05c4018880902020c8401a82d700da163c06d41018aee05c434d87250062202436d8bef02020bdc3e784b70b6613dc30e870320b61a3c13682250b8d05c62bb803110122c8c16c82db064208c4383869702e213dc167823f04d218740cd876f020217643e38b47036227143d98bf904f60a441a0825e82e315dc01882db06421c4a0a0cb7705b605d4274410b8baa4a8a018c03109da1384190810b0d361a341ba8024821700c419084eb09da252c0858141088600920a0c4ed006213ac08584e10e4a2fbc2fc85ff0642103436d87731eb213f43d58507216e1abc3fa4031821617e42ff84ed09c213ac4048031045e1c9434d814117ee0ae428a837f065209bc130826d02021a6c392804f05ee1f3c7ac89a10e0623642af8170865317e42ff80db1eb232e417bc6db09f90ae6018869b02821c9432f86c7040b040427e41718aee08940b88b611bb2394a0a0cbef006313b402780e909da0204085804f1ee200c42c08bf10aee02044048021015a2f9410282f50f560f0c5a440318aee13b4027810b1ee200c4040877d0d2e04043d9410b89da1364270804f09d614dc08585a70ace15840008795028208cc0588081005642dc04791668283042c0a080018ac20004381414189da0ca40a08588821715dc27684d909d63ef4304815d0e4a0bdc1bc857702ba1c940ec863102160f8c50e8bfd05722f7211ac2351c960da470a423586ce0d9470f423186420202093c29b024e171a0ebc57715a507462bb90288357027400341878a0e3dca0b2c42502bf12a400340b58aee20241c7822510c214f423b86d9256601241188187011e15dc430853d08ee1b6495980490baa27bc317815f00021a6c136865316ca4adc0b28021097a06ac8d88e8d071a085458880b508561f8c1ea41658aee155c216415f90c214f423b86d9256601244f781d70bfa12f401581d1256e05940af82f483af11dc7468b110ef6075c1f84187846a009c1178983132e253417a80df030d08c62bb87ff10120e3c11286d9049208c4117899107ce0c5413b424990c214f423b86d9256601242c3824903fe1f92124c8610a7a11dc36c92b3009227bc21a92b70492135a21ac5770b0e1f040e88723204d0e3e2ea84770fe907463e386530d360e3a050c0a1000d03d60e885e901e905b62e085270a2642c431e40f581ea074442484fb0bca) (ReplayFast.packedGroup 6 0x208a153c33908a9068e0d191f08547169c7a942958dbe001a124c54f000d026e04d803e845b1f4c11642418a4a328211bc217000908b6402800e842f1ffc00740f58e7603d2107c20f1ced045e08b815182a200fa108c2d701c20532107cd2b023e3632102c5df05620a746d241219a3a0be40908d7e83ef17f400084f082cb2e4c0b241f38e4e17720f3c7630009078e6a08487091a34fa0eaceef1dda12246a141978952001c0cb81d508c6352a0eac487091a35220cbc4a9032e001a0c5c18b0b6236aa06fc1f301bd065e7878d4d09123c2a0a3c2ab1c8504f672382ab1ce504e672282ab1ce104de11b84a9000e35041518602821f3bbc1538f2881bf07d40fb831c818b0e6c22584891d860a8c77640c3898615a426b8489054e3bb205ac2310a6209a204ec44905621e3a042c3030bda17c201dc03b05620af478640838a6614bc573405797720cea01ec2111772107a01dcdab056636e2017c4a907b9003e5838b030076020c09b800f15e6020c55787bb040a26441c888c5128641bc01f8aeb123e001c6a9805722bd003e1028b03001e29b40418aaf005e264401e803f010a2bac185868b1486066c0e8809d00120e841eb8139158216ec0ef857115f502760cd92af1e7e2cf40228722810b00f401f8083155e0814200800f14da00bc4c8860f23f614c446a89f511422b040ef830b087614041d08a430012176410392a9229a075201ecb03001e29b40418991064218a409b400f81062abc581802f1322079c58391731f5a232415f8aff1912132c79b8afb11e60d1401e800f15d647ec296803f0702001a007c00f077223f41208006807b020c5578b07040a2c0c15f8aff005e079c6448fad11923cdc57d88f300120e84511825303c600f2041c08314da2c0c01782050f822c1c4048aff010a2bec2dd8f37121e232439a921301d6027452186e702d6215c250873b0f122bcc7fb8146813b2c0c04e8b07040a00bc4048aff010629b40428afb1e6e232490980eb11961b04487860d0b760c8c00483330e661b6c161840b060e0c845e68e4f0e0639cc003826322b50216102802f16062c1c4048aff010629b42038993131e02d45218193245a170c4208429123e1fdc3fc87b70db6037c62b832100120e9c3ce897d07d206dc745816b15e60d14171807511d20ec42a1808502ad02d62e5808314da2c0c5838205005e202457f8be101bd02760418b03101229b4581802f040a027401f832102822d9204ecaff1582081479a8f7d018a232479b91fb24aa2bec5758583000d020e581802f1322030c5798249160600bc43c8ac1040a0f6418a8205005e21e458180c315e62d9440486db05fe264404180c5013a090c62b80b5246a09dc773822c81870814017887915822c1c1fd8c312372247c6a9807b1606202457f8f370db60a5201dc80915fd00be581813d007629b41078aff040a2c1c0178aaf041600fc2ec839115e60c2c0cd87bb0802264408788c91196235451288b30d8222847ef89b30ff610ec56085e50e6a0e844468009000e300473388d90e462bec8798aeb22aa30d479980c30485043e09e803b14da083c57f8205160e082c01f839115e63cdc8fd925515f62bac238800680770afc01781e702022abc0cb8b07040a100409e8aff044621fc8b98fad11923cdc57d8b0303c6094c938838907420c9c0048fb9258500be09e819f005e00fc4d1820b0f822c0c36d803b04aa217c194403b827a067c017803f134605ac04d820b14da085c57f803b040a264419086db03c6095413f82590f121de42a58857021e2bec575800d00e61cf4579402f960e08140178af3057e0e4457f402f857e00ba0a3d0f322a900be01d800715fe14cc0888223027a2c1c1028991080a0c2c69c817105fe02744df8951001200bc57d409d8db609542ec819f018a020c5278e6707da1e6c28382f1051600aa01dc14700760afc111403b8f82051c536813d033e08144c8821715fe00ec57d805712062bac0398af280770b4c004813d042e2bfc04e803b089e44a458142d3827a085c57f809d028e29b42eb8b07040a26448d08c41067a2bec48787350e7614fc57941478f82051c39a813d041e2bfc105803f0bae067c5838205080a0e445798477256e240c8c582d315f6109c79b8ac1062f232451292d8828f04f41078aff041600fc0cf8b07040a1f040a382d3256e0d5a169c009027a083c57f820b007e2c1c1028561082a2bea0a3c13d041e2bfc105803f0bae067c58382051322293c620839115e611dc7f687231ea504f609e82bf15fe04de52185c3040a2abc1fe8b070d161eec1838b030db6051c48d88cd026d051e0ca83a5108a21f40db9049070a0e1c03a835504a61f7c004413d857e04f411081d3028e1e841a241479f8203fc5798aff160e08144628b0307462baa09ec2bf0442074c05ac2050106005c5218aff027a081458385c302e20e8c575860f118a18e457988cb016a1164459800709621be4296871f048601ea09ec20515822c1c1fd86310b861cd496c891f1aa63cdc31c83d915f6182c307856115d6005c0a38409027a1b8426382d3076a106215fc80916050ade08590cf18cd0a5662b8afa83170ac415b8eb081d3058c07487cf1ee61e0a074c5cb0315039e2eb800681cb1a2436185e0810339c474f82e31cbd00d616d8025006a))))) (q (q (q (ReplayFast.packedGroup 6 0xb14722814786b63a2209ec0b11baa08cc5c98e9d027239c40c7805705ce0bbc1758431058a394474f8e931c8a0194135822902de0f1c8ec802b1cfa0ecc1be8b1d10a504e65c982c1173e144474f82610602394202fce45049a08cc088813903d202dc08a8dd5086e099c1398e511d363a2402f835b177e0bf41be830d1d2504e60d6824d1c8a361c119802b02b204e470d816302ee0eb4004413980720d943c94127823a39146c380570d26012400283b9233a2ecc8e18e9a823b0be401f40ed807e027c0498bb280af015c09380ed02721774276813d013e1d5414e8e5f023a372209ec29502bd04e65c98727022903b609385c7067602c42b982950a69015e093813901da015c2e340ed824e04e402e8383000a177419e80ed013e063c24e80ad08c904e6320821f053602c43778363064a0cf434981650086038c04f4127827a04e4093864105361bbc1b183250da6051a093c13d027207cc2e38127049201341258bb283e704f409c805d07061a542ee804d17660a7472e8487091239841388d1a8273017409c82b3053a3a741c18e5e827b04f4159829d05623a7472f8b931b0d04f609e81f304920b3e018800484930acc2198e9904e2122469441f3800a09240f98114849313b43b1829d04922e4c72e4249890e2e4c730413d8c82087c14d86ef09da092409e41478d2604f609e8487028d089e7228e970ec61d4411386871d362d7c74f41239a0a347401f81231a490a8e3b680048243048401f427b816221b20c7c18f02a909263b183fa842f0f6c03f41ef8a5a0a520bfc32308b903c659c84a3077101fe002807f02fe085a03fc0f10ac609ec2348a9f00fe2af42e189650ffe1b6c0078c570c2242ec55d88cb0d8200b418a82430976102c13b8c35066a0cdc12b8ab70ca21ca416d40f1800a158c55e807f01e210b41c28ab903de2b0a078c27b0ac62af403f80f115722b0c1fb873b040e247c6a9921f046d03c602c80f104f6158c55e807f15860fdc1248ab723ee1cd4103891f1aa63cdc90f8abb001e0d645be424981d609ec03f8563157a170c0d6860f0c7223249098a5d01fe055c185853113360c5473840f184f601fc2b18abd0b8603c455c80590a36145c39a84b515860fdc55b860f0c7223245128207a456085a078c56304f601fc55e81ad01e20c8404f802d02a2102455b88c51585060604f815481e3055c078852b1ba9026625a8448811b0924002407f80fe158c55e407f946618cc13d8469153e0234242816b00fe1e2442b8abb03021e8c103408d895618cc24b87c1011a2aec8d0809903a61b9c0bc82cf169201741a540998956023455d91a1013206fc43b8207801e05fe13d83e515150266255808d15761f042ec89650dce081c0bc817f07ea028424c8ac302da2ae2046c005011a18c424b84ab00ba003c13d85bb2176235441b88cd1162232451287c112ca2b0c1f287d31516293c256836905460e443fc85330a622ae439a8099156e1c8c87942a39586125c2dd807506d20e4489687f9157203ac39a82a321e62f7c2378ab6895b1f042ec89650dce081c02283f509321fe439d8ab8811b125c255863303a61b9c0b5808c895718cc2558a9e88c3001419e8460895711a413d44a980160012252c01706dd125e04d856304f611a454f84a5005a259400b85d10486095c13f849701ae03440158177090912962528a8a894f10ec00244a584f612861f28236884f109c002449d885a057a24dc1c104fd125e04d802d106a0b6c0a884958eca0012246c42d000906062e68180890b1764845441f883e001223dc0ff075d11e61dc800488ef1a5c1d14471860616e2237c4731fea0162235c0e703560722234c05d157a003c1f284f888c706ac0aa4461870a01641c4445d85e20e2222cc2d3052a3dca22ac3db001d11361698059000d112e003895f070d112602c851682230444973443f82221a921eec11107b9038e08880e2844704442ac4109822204220e9c1110445055e08881d2807f055c01f415382a600fa0aac155007d025604a803e885b10b401f409f813e00fa044c089007d06ae0d5803e8813102401f40d981b200fa21dc54d007d109e2a1803e826704cc01f4143828600fa0a5c14b007d04be097803e828b051401f441f8aaa00fa0a4c149007d04fe09f803e8127024c01f4017802e00fa043c087007d04b6096803e81f703ec01f40fd81fa00fa07fc0ff007d03de07b803e81a3034401f40d781ae00fa069c0d3007d04ee09d803e8417082c01f4135826a00fa190c321007d0efe30b901284bb0efc12e416d8e7605b201ec03d05bd106e68a815e815f08cc05744198cde184a05fc1db017d105692b895081971adc2554027804e032a0fbc5ef03ed0e0e1c182c6850f017414343fd8c1e164a17ac2f508350fee02e872e864b0174192434580ba0d121f6c05d087d00b602e802c86c701741b143e980ba20a21eec4850ab50ed6242846887471214237439b890a11aa003c4ad000d0e262528006870f129c00343858a7a001a1c0c49b000d0dee24e800686b311740034095812a001a1abc495000d0cf636c8006813f027c003433988c2001a191c6c9000d022604480068133026400343078b92001a181c47b000d0bc623c800685a7175400342c3803e085207cc0f904d10afe117873c8557487c2e18195074a) (ReplayFast.packedGroup 6 0x37c1a880cf11461c42017c0a7003e038422b812b062a138426f85630d3601540b2802f02d1043e0e9863101be1822053c24301c2007c26e84e109be158c34d805502ca0174000822f000a0c5421d84570db60b5c1d187cf09fa489c2d7828905162c94053856a81d30d6450f40a783a6077c03d401f814e1a6c02a8165003e028414a810f0b66001a00fc24301c2063400f80a70ac61a6c02a816500ba08bc1d1861d1f6e0734333811b058a05c436d834b01d20f3403d41cd80ba1a6c27e86db02e106362b180e100ba0ee40b840a781c211e412180e1003e158c02a869b045e06341d1812b0c3a1e64860811b05861024165872903324ad484c81d304e218c480885350d0a029a0c6c24301c21a6c02a816500ba00041ac80a1052a492422680070efa16b465590a1031a058443981cd242e14d48e882d6839b090c0f1411b803e13dc25b82c281c3015483d82290d3601545d980a102ca046c1dd841d01c216cc3218006823702840e381cd0c86046a114c05d02e2090c34d805517660a5411480a11a020174007800902ca067412490990776314c1e183e5049709a411881d71f2208fa124c19b0236074c216423984ae096429d840f051a0e2c22f42298d3601545d980e181420a5484a841d0776071a036c385000900be12180090d360154227807501422ecc1d1805d001e0384017806d0c22420c1f28291039714e4002406d87ca09a2017c09b01160284136822f005e14cc002826907722d9403683670201038634d805501422ecc1d1808b04e209b40b2822f033610dc0e5858102f21ca407082d7087a13f2028c221008207d407b8050844f1f3c1ab85b8842f3294002421187b60a42107c2c523be045a0fbc0b1063507ce3b8800483c72f8c00241c98392057a0ecc2910e76075a0eac321000907260f181d4837b202405a41a1808a044419e83890ece1d7416d83710d32098c35a82c2833b0cf41c2844c81e7114c592406980d22ec200fc01f0009030e0b180f2809701740b8401f833a1dbc0ce801f037a197c5cd832101860c5200fc19d037a068444082750392187427885f70972197c5cd805d003e0f5403d401f8096198432f801f02c63cbc079802b0aae104a0e4c1bd0342197c0ce8b9b110209d402e807b16ae0f520d0c1a1033906f60ce83bd034300c418a419d8cc2195400f86c30a6a1ab4357819d077a0b6c0188bef00aa07dc0d083a30c3a13dc32785f7097216e4372855702020d1c1e8419d8d8614d435882770caa202422386c30a6a007c35786ad0e2a07dc026840901aa068409b818f0bb206720d0c05d05a60e241ac81a8833b1b940e9802e826f14a409b418f82ae00e20bbd0a303a505a686381c9033208420b2c0e70b9a0e8a071c36101c609f43b683dc829f055c08f41479cf60d5470c413d88ae001208dc5b5037a001a011c09f067a129200ac023002a21b4082410f852a1072071c19d08e103165538fc1042d030e3b881d9021e031439280c302bd031606282f30a0600c4027811b01c602b41b6410f84da0b341bb40c38186136408741378a662bba062c137018a057a09cc2f1000d048643b83b4823f048408f80050eda09f2093c695050e0b1a08fc121024a047a091c4df1765047e0a6806b024e09940918121020a0b5c2e380b7048e0914002802b02122ec429c8385040606840ed8bb31812354408f8168824f053410f8493016e049c0358835176221e48694127824209e424a82da8247048c16d8121024b1d9c00241239a3a34141588121029a048c1638d1b024a34643a382e3041d048e16b8d1d1a0a0ac4122824302420014004875d0246083c1748d18824b347468282b1058e0b7468d4123829a02dc082806b0e1204245d8834f0b0e354468f411f8e1204840a682db0486047c091827d00d603840048163069e3602091c2650a1a35ec1748d8c824300e40918121024a00fa08ec23502c638fa08ac09f007d044e0d58ff881db0f9c13440ab9766035c076405f84621484148405781fe055201cc005005e00e402b80250ea2020202bc039005e157418a402f8072397c02b805f00ba053c152826d1b0e09bc01784ed0ed2315202fc25100ad00be74d8d25005e3a5a02bce7100ae02ac12282430072397c089826500bd044e744811d031e09f414f800906ba0d3c8118e1a815739c401c8e5f04c6017e16e8e50807302ac6c380050072375408a83210226349413680ab00720454002824d062900e600280ab1b0e00e473891c11d3a0af418a4039816e0014055830500ae0474030803923be017c08487410ea20b6c2188243057e0a4c74481d906860d3c73e405f81560c1408e8057000a024c02f8243048e3a240ec835f069e0d747508e7d1c3609745a8405f860a00143a882da807302ac182811d00ae00146c38e9f028e391416d8039024e3a5c343805f027208e202fc30500ae02ac08e8147016e04f474f806100bd051e16382710a69017e0558305023a015c16d805f024e089a09ec305023a018402b8245012e024c02e8835176221e4404821b027310e474440ab800a04f40558e7100ae0b14722813922f2051c005c00b001104f60558e7100ae0b2474e82c51ce239142608057028e476442e8869055e3a7c44c8681000a192c3ab86b91d3502ae09c82c1238202ac28841399baa04e4738813d00ae)) (q (ReplayFast.packedGroup 6 0x2c6025876705ad024600b802f04e2158c0e981570336012c05d84e30dde1a543a98091016102ee00b802f0ac61cac0258539011e098c3ae85f281631c1c31880bb08060f240ef82bb024100be02e82e50e560b6c2b18442804f009c172872b043d009e01780270ece171a017c017063602c4273833a802f129c00b40278b8e049c2ee401783aa00140178105002e202407880e902ce00c41de87170e1a05dc0b2810b02d2011c2b2809b010e098c1f7815301ee1c9c01580bf0ca622542d58027053205f20bbc02f01d200c49284169805e03a401883bd02ce2024082801702ca042c023816901360fbc0a9416980c204d407b82030055059e017880901d200c41de925102ca026c110831f0e4e054a0b2c1510e4e052a074c3b901d105861f280d98486002200bc02f01b2005c0a7c47901d105160a881fd007d04ae1108114802f036400b4123851201fa06cc005005e00c4928812281a701741f3800e816b3e0c0eb402f83aa00bc00287630eae036a017c00501a610241908031028a052c3aa8409064200c40698145029604ec404812b00ba003c06c8087013600b41a283e705720614015853b016a0a9c2ed802e8297065c14e81c8828b2e4c2b987728257102400280310247027c24e411b81ce06ac1c340e981d20ef201ac0350689042e059818b090e365a081c2d302fd03f60f4807e81e711fc07e851681d3000416d40b797e60442046c1d30071014e349868d0a69014602980510119014e05b812300a5038643c807e80d3178c03440b780a202dc1c2804a816f137c02987670445029e6ed8d2b023239da029c05106f600041c0801704fd014600080e9014e050c0a582db01c2014c3508051000203a405381430296042a053c0e90ac60004095811b01c2029c3b883a30cba0e6c3468477214a0f7407084e105b2134c26e81d30c62055c08180df028a02dc391856701e6043a0a2d09b0b66107208dc0530236158c074817702ad04ae2b180010256013c233843f0ee2042a095c0e1024707cc05341218c620f1482e411b81d2158c0e9863102ae000402481bf01c211f42b7869708ee15ec1548bb30ac20b64269811b016e0a4c03081f5164a40441e5810e82370124000856301d2055c0df856f0d2e2ecc26980e105520b6423b857b03a6046c1ee8561037e11f40e28049033618c4045831d01be0f147a082b500ba1df45b3411b8092048a085c76705b503a607480010216046c34b83b50f560ec4004411b81d2000408d410b82560004085411b8e62046a028c2db0d260484028412b81d2158c00083b100120a040b84103887e0f740818c84823708d4004410b8ee21a82074c11b0216000402980e101d2138416c81e9025605ac2b1851f089e051402e800f00fe05cc03d83db11ce2ebc4668a1f161e1ec41124145800203a400b86a081d3046c085805301c2158c0008145087e0344074414581c2000409180d106420b6a08dc05309ba15f41cd410b80a603842b1810b0236029c3b8843e8237014c0858cd501c2000400b82db027e09fa085c12b00a6038408585630002138426986a1002e1dc41ee862f05b20a24119811b079216742d483ab1e31046e71f85990011042e000805301c2158c085811b09c20b6411982970e96195c37b83a30ac205141ee8fbd02c20794015872319090516029810b024703843b880a6823710fc5d9886d10d60b52053c0010d42029a085c05301c2000408584e1028a2ecc43580248217014c070800101d3005c16d40e18d26048a053c2db004a013c13d408f816e01c6030810880a32ecc027808e803f018408840038a760a32000c563014e000c00f824300ba015434d822f02e20c5436d827d00a2036c35880e10002055c0c7832d015a01ac856807b17620d0411c4001803e000c053824300ba05c418a805101b61b6c13e86b101c2015434d810b000208bc20480d11a022ecc00385b50b6616b4038822700561e642bd82c3085e403c29d81db02ce0ca2070c14f05ae00fc08b85bd01fe0882028c05d02e21b6c18a80550d36042c0538003003e000411782d10772108433e814f007e045c5d982b709fa014409c846c814f007c12180a70a3e0174007800907ca0894134823f03ae170c30887d3082e4482067c3cf03ad029e02a869b048601740858003045e05c418a876d04fa3dcc03d82390f32481468040038486007c02e8055045e000c8df837b00ea003c00480a707ca0894134810d0251029e053815702220064030818500f5029e21d817080071a6c121826d00ba003c004801f00aa029c0c7809f17660e8c26084090c3a02d4067817b1b6a3be41f28003099a21c418740cf88120e5c3278170816b088401c40a78d36090c138801f00aa029c0bd87c102161f3c05a809f17660e8c204861d0f3211e408d40b5814e090c004801f019e02d41d38a3f0a6228e2067c01f0486029c0bd87c10d36015408582710f9e033c09b83eb0221033e121826300ba015411783592492448c3be839d0cda01ea053c24300ea01740078009003e113c05383e5044a09a405a8541066203a2053c69b048601740078055013e2ecc1d1861d02e2102400483b9240e0f94017c2690a4e0a4200fc5630096029c070801f09a6137427084df0ac61a6c02a805d000208bc18a843b08ae0b5c1d1812b218200bc0e9810f0336) (q (ReplayFast.packedGroup 6 0xd3c195401f80360184017847900ba018c090826d00ca0134206800f002e007c2ec80a100d614cc28380cd04d1007e00d8061005e11e403181210c5e019420680d501ba005c00f806b0f8e01a410b80990b4e02da034c62f00d22e4443a401f802e1684169801f042d01ae01781c11ee6089c27e406583820184017806500cf000413f4065809a01840e0801b002e065c0af8533061609a2026c01b038201840178017011a0194026827f0002031c0cb8119083607f401c404d80360704030802f08f2018c0328017011a063c033804b078e019400d8017005e023423c818f01ba019c025811f00020b1413a80bb009a0dac5a880c2809b00bc000801b002e023423c8061031e035406e840d0bc6251459e801b002e00bc0468479038201840c7806500ba019c08f82c5000209d405d912304c6003c0fe841d0b66085c026880d0199019e0318061005e070402e816f00ce00041318c2904aa059c4a2912280cb006c00b802f011a11e40c7802f01aa0374030840d0bc6018c0e08065030a024408f806b058a09dc13f83c7053e06fc0d1406b805e006c0718025000209d2032c02f00c2018c0e0805d003605bc0f280010432098c406807a80c7006c03081c10a6a00bc23c4061805e0942018c19d052100be0e0801b059e00bc0af80a1005e08dc16785630382006c00b8157007203b41f382d3078100be1a282370ac6006c00b80ed07c20f9c29988e7011a232451281f7016a08fa014c0f10315009e19783888037158c018802709ce0354128840d00c2006c014802f038e15ac8c281991e7d00be014802704a2126c0138031058a091c06e84e704a2103406a801703a6178c318802900360184004805d001e01f40e09099037600bc2648b5700c500be13e8031004e0374273840d01aa178c84c85d900fe0ea40f087c7043900a600d8031004e01842738251081a017426a84e501ba035403f8017011600ac2b3802f03a606fc0e2810f24de40440e083510f0a009492482470052060a017c01b0062009c06a84e701ba01840e5805d04a21034045802b001200bc12382c504a2103401581990012003c2ec8b3d0ad6058c0d4806387be000a017c567023a0ec40e1816304761f1c017401b8062009c030813d04a2017427280dd00fe005c00d811100ca037c0888063050a01940ab8009048e3a440f59273028e1ef41ce817a803700c4013801702ae0184004813d04a20174007807f00d60b141518c0902820f941128079003501ae151802704a209fa030c03109ce009c128840d027a072c06e80d500fe005c121808500c20a8c0a0806b005604240ab859b16760ffa035c27902ae302403583ff05de029a030c031004e005c042815701ba094409e811100ca01840a0915681bf0a8c13b4085804e094412182e502ba00c4273840d09ca037406a8017010a074c1378037011600ac06f856704b909be01384a8810b009c1288243010a009c01880d501ba139c128840d01164abc0154085854609fa03fc02700a1001604280048017002c0024003800601fa11cc23900fd083e1d9820e837b06f4002422d845a0012103c207000906860d080048047008c002419d833a0012136c447000909ae24e800484cf1dac03f40e580fe03940024265876632f2130c3f1000900de01b807e84bb0ecc59241cf839e0012127c3b307c505be1d9816e849b0bfc0024249850601fa0d1c1a300fd00a61d9802881b7036c002402d876600b2006c00d00fd08d63ee807e846719f40024173876605ca114c005093e01fa113c4f30009088e20a807e83ef1e8403f41f5800a0ecc12741e987660dd20f2c3b306d1078e484800483bf1e44002407b876601ea05ec0bd00fd076e1d991de839b274c03f41a58ca200120c6c9bf00fd062e2f0807e830b417403f4183890601fa0bfd067000905f67d0807e82f30ecc37c417796e601fa0b8cfe100fd05a67e0807e82cf0ecc42f416587661d2a0adc421000905063ae8004824f1d4400241218e7e001208fc1df00fd042e3a0800481e31b0c00240e98d9e0012071c3d300fd02ee1ea807e81630ccc03f40ad867e01fa048cf3b00fd023e1d9814080cf0ecc0be404b884601fa018c02700620c4c02581f305b5012e0188027048d00c609e81cb009600c42b18027002e27cc59d83dd07721dc43ae82db023e372c6ed82631d75012e0e5856300ba05c4018802700a2005c22b83b916361dc416d82d7023e023c02392a90402069408840318ac600c4025404d84d20a440eb8611120d00c63ff802707721dc416b876d00a22c6c29c80170ac6074c0ab80310f821efc3de840f02fa2fa4047815b04f900c601383b900a221bc2b1801702ae176401383b90ee20b6c3b684570a72074c0cd863100a216e41218031037e019c4a281a8806317642dc909901c606ec4d2402f83324ad40bc85b90352019a013c017030600c40178031009a009c2b180b0804f00c40268055004e0244002808508ad00c6013805d05ca00d42738727029a190c221402f805e00140488027002e115c01881f7010b021401d848b0eda0272048c767024d00be013802f09be139c3a28353000a1d942408456805f0b5c02e8017001e0c2418d83e7015a0a841c785630a7205c2013c02f008e08bc00b83090ac601740078027012202c4273875502e214e415083e7071d) (ReplayFast.packedGroup 6 0xc000813b025e08c400d81690442075c02e8485001e016c0b587d306f242cc38e8a1f052208a4042401b802e0074000823102760194319801b00760014296819c80370074032863304160062000c1d500ca18cc02e8001003600740eb823f001e1f4c013812900762f0428f80eb02a1009e032863300ba000400e820b0435000600b801d0462006c0ea81050006019400881c104fe09f40008247048a08e413581cd001a007e3c4897f143d006e04d8135003a01943198011044205a400cc05d0435001600b8026800707540018005029204ec218801b05b609c404e802f013d001600181d5006a000c00e806503aa00640188017000612340028055003d00c600b8231022e006c0f782608033005c00181d500ba00740328143003208c4007803d084a14b40184019802e2ee2001c017003a01940ea8003029204ec00d80470926049c11880af0031011e00b805d04e20e0c0238695013e0a3c5d9848706a5000e0ea801d00ca18cc008806f002e01f434a805d07060fa41f6812503ce052c680805517660c1c00385b5060618ac00180b1043501f600b805d07061c9409281e7029501be0ea81e704fd017e202816c803b005c032805d001e017c00e806f147228c452280911fd628ec2e0806a80df005c00e806500ba003c0ea820b06f2040404c807d15da2bd4213806f0a5a3c0c21c8f1a80fb019402e800f003a082c04c807d14ca296c63f806e80fb01940ea820b06f20174007801d013201f41f38101014a2a9c213806f03e214b4464885b1e050296032805d001e184487a85c100b501f600b820b00ca01740078611154a298c571807d21e9026600b807f118a48c4531407f802e29bc0398aec803b017c032801d00fe0244105809900e629ba04cc065003a231403f4091918a291203fc05f002201fc105816901fe28ea042c19f0bb21f042b088ef001a078c49e82c280ff01943198221013607540e0848500ba003c12a827f06e2033202dc1d503560a54033802c803b005c02f837d003a0044032805d001e28e4576820b0bb2067c53180f515c6109c02d891f1aa642ec03ec5c100df06ac0ce405b802e10143e0805d001e441c10388c90e6a484c07583e507ce14640048229097a0e7c0c580b100b5017e00b806500ba003c2e1806f15da3fac02f8aa480df019402e800f03aa017c038848d05a60a54037405f8022019431981ad0442017402f800e80e314b402e800f243e233445888c9144a170c0388bbd07ce25744b08405252a0f9410385950f721edc39b800b00ea1242038c05d001e2ac41f382ab07ca01d4005406f813e0f9c016800702720004181914880cb158c032406b813e0672002c1d502920014246406580ca0884034c05d001e01341f2800907ce026c2544065809a07541058a3f00ba2c040078065155603bc200819507ca2ef4004891b07ce21f493882530486070413b406580220174007804d00bf0634066404d8ac609a2020c2d308c100b614a826a802300b40e08010804f08c400cc523052100460ea80270082004409d801904ed01060ea8011004e04ec16d849304ca0084082804d0692110417a401983aa0b6c24982650032056c02e866104be106403d40278022075413f4011804e158c000805f04d6075400885350e6a083c0e483b700ba003c0b983db0c22170431c831703ad0046000805f0022199c32c822f03aa017416382d100f6194c0e481510f360edc20e80410431004602f80270021017e04f805f00ba01ea02fc22f03aa07d40268263045e08dc00b86670cc21fa41ed823103ae185c2b181730ca617048708c6d0a0e04a411f84f503f60cdc1ce402783aa109c0a4848d083e050c09282d700be0024013801707ae08c4148810704d1009e00483d703b10046031801703aa45dc1188011034a14d40b78001041e065c0e482d705c204bc20d80cb1c2213147054011802e08c40ea865f002214d41fc810b0002075c1488acb04d5004602e807b03aa45dc00881e5004e00041688219028a023a013c1d700ba075413c84930d621acc09789cb0a36009c39d829080c7017422a404d802207540a4813b026a0b5c249805d034a003c1ed8017046200040eb8103024e2b2c3af8290802307540fa805f00221bd410a82370d621abc085873502921fa4026800107b6009e00b82310522075c1098acb004d01360ea82768023005c02f8135027605240ea81f50a6a01741328383001e00440528063002e05e428c834d03aa01a4035867b16ea01941778b9d009a35c2032cdad00ca35ba035c06b1d6601946f0406b802e0bbc17482ed1bce378c6b58ddd1aa208ac17a81cf07763792034c1d503ea005c04f8bb300d219ec0fc8dbb090e36fa034c017009a3b2a031c1790a320d34031809e80cb13fc1084063802e2ecc031806505de005c0268f2a80cb005c0268f0e80c737a47058d730d0e2dd202fc05f03aa090c031853502860b6a031c1d501922e4c092815080c31cec109405f83aa05940ed80d102820542026c3db00bd00ee0eb812904d2132c11f402f802e0b6c243803b003f1a6c5d9401b802e017410280b307060b7a00bc02f0036005c128814e802f158c017804d002e007c09b806501aa01c40308479081a0704050815700de1ca40ac859b16760de46eb8dd10d7e040404788df06fa02b44238dcf1b9a)))) (q (q (ReplayFast.packedGroup 6 0x2bba008c017000a158c4c18ae71602003407580030002075407f80f701f62bbc25984050e76081c48e88b90a0a23e428f811501a6035c0158203002e003407580050ac62b9c07f8aef1602000c202873b040e247445c88f9000200440118009074e0e8451f81131555008e00b800d000a158c0ea800100062c0420280ff15de1cec103891d01d62b9c45c88f90966141428f81150f92008a008c017001a03ec07b80050ac6260c01581d50002000c580840501fe2bbc39d8207123a03ac57388b911f212cc282851f0a1204548bc8473002202fc22282d30895004600b8001000600142b1800d1602101407f8aef0e76081c48d887d01d62b9c48e88b911f212cc28484730b2e07fc07d80f7130600ac00881d5108a141428f858d022a45e4013802d0896039c0c4402d860e0a54003402788d606d451f40118ace18c4580816b08d602fc80881af064e2bdc1f98307071a2aaa006c005001a158c580400d800a009c00b80030ac6260c0068aef01f22b9c02e800f0fa6231c069802c801b00040ea84270022054c02187e5001a080430280f2805b00040ea848d02a6055402180d1011210d2013c237000a000c2b18a69130600040ea83e501ea0f9c0048aef16ca023c0808229049a141c11a401ba5ae081a002c017004e001400d8ae315da000c02f802c804f005c002801b15c62bb400b8003080a00040ea816d091a027c14a802f007d006e00b800515da000c00d80eb01fe298c18880268037005c213800515da25d4001800103aa054c0aa804300ea027c04d80870b8228e40068a630146101c420922d032610a4552891f036606dc3fc824d00ba05ac1d38735001e036c00485190f5e1bb4283817c801b1f941d74005800a109c00080390a5a01aa002c00d000a000c5328af5080e006c0758027a426232410482368037005c0ea80010006101c30790e112f225ec016852d03e200e431384cb11921cd4553921306321cdc39c8e4f10b60bec12c8257184e39b472b89a5024a0a8c1ca8393071602f473a8e730b7239a433a85750eee39e2006c001001a109c00d809f00210036013800d006600b201ac4a1001100ce00b917903aa0a54017c26b009e1f24033402d891a00040ea8180801b001457a8003004e07c44648a25005a0174006800e805b14b400081330071009e0018001004e018c0704027800a009c07f8af5000610140ea8001154e00b42468114805b1eec29685c103da08da013c0050c1e000c00081d502a6053428f842700ea2bd40138aa703a206440cd8a3b074a18d2013c1d50002054c2138003080a12340f888c9144a081c39c8737119a22c42e0897912f6053403a851f02d23efc2ca87b7092100367c180c4800b000c00081d5000a009c075800d020a054c0a6848d005a02440498087075e069c038402d805a000a006c003001a00b6462807e801b0754259860f0a4603040008003000a009c075800d091a07c446588b309a21bf4206813f012200b40708070805b075400080030b360f6406b80d10a3a178c01582f704ae174421540278a460004013802e800b148c307800103aa00140758027091a06ac01f80c1006618dc2c69017116e00b445984ce8067009c291860f1192232c45a88b3202e3d3c239844f02350016001800103aa00140f888c9144a00cc01a813f007a00ec0cd806302ed00f60398002807729bc001800100ba3fe40078bbd14b500d604d814c806717040a980c10069001600081d5091a118a001c017000608c411f856304d200141488f9103ad001600b8427000a158c1348231000200e4296809b052a016405440058ac609a4001823f044a00140678128805f123401c40058ac609a4001823f000a109c14881d7002e00ca002c0170ac609a411285c3005e030415c8231000600040ea8005006a0a4407f801100861f940e8403583e2233445888cb1166232445a852d0c1e12cc01390b509a203ac39a86fd02aa234429a40058ac609a40008005005e0ae400080ff002211242cd804301121522018c17106f100be2b18017000608fc118800103aa09a4018803f02a6017400781d70f7600d414880ff06f200bc29684be806b005c12540339f2208c2018c01704d2000c11f8231091a07c44648a25016a08da017c1ab025500160028038804f186c47c401d802e01742e385dd0706087a00dc52d0071003629180388007005c11880010ac60174134800f00060034094824f00363fe40d581f103ae0dfc01988c8803704a402e800f04d208940f487ae801b005c11882b90002158c134800303aa069c0eb800d03e22324512801b0522109c07f801103ca054c2cd92d90086077200dc017159608c2008c00103aa109c02b400d802e075c000856300ba00440ce800c8023005c0eb82b90112025423d800d80c20a42001c0170002158c02e800f04d208c407080030e0200347fc81ab0dce05ac8598a1f122e0d12006c01700ba003c0eb87d3025208c41fe8269037205d411285c3188648a446488cb119a00240e088671162315c1bc87ed143e0e6492587890f1a1e2c2ca87b90e6e1164461848e8007005c000856300ba003c070812904620ff413482b903aa000c1128c4311960704360801100ea002c13f827d047a091c1228a1f001a08e2008ca4b021a05ac12480088007026c7fc4001802e00440328633003a) (ReplayFast.packedGroup 5 0x174006800f1f0608fa003c0590006158c134862f057216ec50f8041067204c2002c0010ac6063a001c0170002158c00280070106063c0e080350006034c128836e8007005c004808b000a158c0008007010602340cd800316021014013862f061601742ec80b9001e45941f382511019002600b8097000a158c0008007010602340018b01080a009c4c18a4f0e4600440b44007802e0014001856315ce0004005852515de01641698009052a0284003400d802e067c02c862f00ba0a54020844d0f823dcc02482ad11d606c2004c01705a6158c0018ae70002002c2928aef00b200140bf8983160228fc0068aab002629a47e683a700120a5412681868027158c0018a3f001a2aac000815701c2004602e8172801b158c001800116020c2c10682368017158c001800b15de00140008295089a02840c7400b802e000c2b18b01080a2b9c0058000800b005c00185631602101457380010a3e00140368aef00171cec3e285950035001628f80030ac62c04000830b00ba00140ab8a3f102601e455589f914d205cc0704005802e158c02e800f00062b9c580840500020f9c028830b094200247ad8af708a205cc0f981251cde3c0478687eb0b3e074c02588bd13ee2aaa001c05d001e0f9c0b0805d001e0f6c02e800f07ca017400783e704a2005c004800100ba003c1f38015000603f40918005001609fc07480288017005c0008015006d001600b8001002a0024319805d001e00141f381570382002c0ef8277044e2d9433087bf04b61acc6a88373039e111402280770f9a21b40d04003802e000400a80090c66017400783e709260094001815b01ca003409281270016063c8bc80430a6214ac5108ae2801b005c000863300ba003c1f38015004a08cc37e84930182184420e827f024a049c3c480a10106495404088cb037e219c1df882d0fa62bb2002c05d001e033400b800500ba003c00083e707b60634058824304ce0dcc3c487ab02d6215c572877514cd001602e800f07ce001425080d8800b005c0008aed23f6235441b805d001e0f9c29881c104a209fc03a90e7225a0f6c53780eb02d1000e00b8021002621b2000c017000600040ea8005001a03ac2b18b0115ce0044534840700460074069802b147e488422d885115de2484213820700721cd4017802d098a12242438d2903ce349a017c01700a602aa016ce6f08723a1a015c00500d1009e00b8ae715de302c23a873b0035007604d800d025a01d40118003000a158c580801114d2101c075800103aa28fc0c985c5244200744258845036606dc0b580ef074e2d94004808f0491008e0028563002229a4580806b01ea)) (q (ReplayFast.packedGroup 3 0x9a40eb80010eea04a400480170006001c002806d0462158c13481f111961b044648a2503ae3f7c11f81c100ba0954007878907c2167c028807b1eb6287a003c017000606f40004005802e000c0eb8005000e0a4439d800b00ba084a005c017000608c40eb8001048222e448e822d23720fd42088030800f005c001800503ae08c4000856304d2023400381f11192232c51286c100ba003c7c1823f0012070412a87890b3e01ec3d58a1e8013005c001856304d208c40f888c9144a075c02e800f1f0608fc3e082230382007c20e4007802e000c2b1826904620014000808d033601640bf800722fa232451280e703ae) (q (ReplayFast.packedGroup 2 0xe3c31d804c800b017400780170006075c3e98007000a01b40008009044a01e42b1823104d207c446688b1119228942e081b902ea002c0f28fbf0ff216543db87b90e6e1242005c0170006075c00580010012158c0ab8269046203843ba81288017158c00480030031002600b8007000a01b400182310ac6) (ReplayFast.packedGroup 0 0xb80030462001414881d70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32276 : (runProg 6 (evenMask 217) (s32276,get4 s32276 0) p32276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h64 h78 h84 h87 h92 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3302 124) 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,(R (R Z4751 u14 14) u78 78),Z772,Z772⟩,⟨Z1579,Z6160,Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z7115,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3579,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1042,(R (R Z5097 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z6410 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7350 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z341,Z3847,Z341,Z341⟩,⟨(R u23 Z1167 23),(R (R (R Z5186 u14 14) u78 78) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2017,Z6696,Z2017,Z2017⟩,⟨Z2754,Z7660,Z2754,Z2754⟩⟩,⟨⟨Z501,(R (R Z4168 u14 14) u78 78),Z501,Z501⟩,⟨Z1362,Z5960,Z1362,Z1362⟩,⟨Z2201,(R Z6921 u16 16),Z2201,Z2201⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z826 u78 78),Z4803,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1604,(R Z6240 u16 16),Z1604,Z1604⟩,⟨(R u109 Z2363 109),Z7189,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3619,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1099,(R (R Z5128 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1878,Z6452,Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R Z7386 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,⟨(R u84 Z1246 84),Z5270,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2050,(R (R Z6769 u16 16) u92 92),Z2050,Z2050⟩,⟨Z2777,Z7803,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1414,Z6020,Z1414,Z1414⟩,⟨(R u107 Z2228 107),Z6963,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R (R (R Z4917 u14 14) u56 56) u78 78),Z908,Z908⟩,⟨(R u128 Z1661 128),(R Z6280 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u128 Z2477 128),(R (R Z7297 u16 16) u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1124,(R (R Z5146 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1943,Z6518,Z1943,Z1943⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7468,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z393,(R (R Z4052 u14 14) u78 78),Z393,Z393⟩,⟨Z1293,Z5465,Z1293,Z1293⟩,⟨Z2084,Z6812,Z2084,Z2084⟩,Z2819⟩,⟨⟨Z604,Z4462,Z604,Z604⟩,⟨Z1504,Z6072,Z1504,Z1504⟩,⟨(R u43 Z2247 43),Z7027,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1016 84),(R (R Z5064 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1771,Z6338,Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R Z7327 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3794,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1151 23),(R (R (R Z5164 u14 14) u78 78) u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1982,Z6612,Z1982,Z1982⟩,⟨Z2681,(R Z7591 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4143 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R Z5716 u127 127),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6870,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2876⟩,⟨⟨(R u109 Z663 109),(R Z4588 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1528 30),Z6116,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2307 45),Z7070,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3307 124) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,(R (R Z4757 u14 14) u78 78),Z776,Z776⟩,⟨(R u23 Z1583 23),Z6182,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2328 109),Z7152,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z174,Z3585,Z174,Z174⟩,⟨Z1077,(R (R Z5115 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1850,Z6424,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3866,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1204 23),Z5210,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2022,Z6719,Z2022,Z2022⟩,⟨Z2759,Z7667,Z2759,Z2759⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4174 u14 14) u56 56) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1386,Z5976,Z1386,Z1386⟩,⟨Z2205,(R Z6927 u16 16),Z2205,Z2205⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4872 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1621 u127 127),(R Z6248 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7200,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,(R (R Z5132 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1886,Z6466,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z7413 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3984,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1255,Z5275,Z1255,Z1255⟩,⟨Z2056,(R Z6775 u16 16),Z2056,Z2056⟩,⟨Z2781,Z7833,Z2781,Z2781⟩⟩,⟨⟨(R u107 Z558 107),(R Z4240 u56 56),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1434 u20 20),(R Z6038 u16 16),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2233 107),Z6967,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z923 84),Z5002,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6296,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),(R Z7303 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3758,Z270,Z270⟩,⟨Z1131,(R (R Z5150 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1959,(R Z6544 u92 92),Z1959,Z1959⟩,⟨(R u124 Z2662 124),Z7475,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z397,Z4116,Z397,Z397⟩,⟨Z1305,Z5481,Z1305,Z1305⟩,⟨Z2088,Z6822,Z2088,Z2088⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z613,Z4484,Z613,Z613⟩,⟨Z1509,Z6084,Z1509,Z1509⟩,⟨(R u107 Z2270 107),(R Z7055 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1022 84),(R (R Z5068 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1778,Z6354,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z7332 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1155 23),(R (R (R Z5168 u14 14) u56 56) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1986,Z6620,Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z7609,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R (R Z4149 u14 14) u78 78),Z455,Z455⟩,⟨(R u30 Z1326 30),(R Z5760 u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2155,(R Z6885 u16 16),Z2155,Z2155⟩,(R u128 Z2881 128)⟩,⟨⟨(R Z746 u16 16),(R Z4620 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1537 30),Z6124,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2311 45),Z7077,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4761 u14 14) u78 78),Z811,Z811⟩,⟨(R u23 Z1587 23),Z6206,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2332 45),Z7163,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z178,Z3599,Z178,Z178⟩,⟨(R Z1090 u87 87),(R (R Z5119 u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R u84 Z1238 84),Z5247,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2038,Z6736,Z2038,Z2038⟩,⟨Z2768,Z7674,Z2768,Z2768⟩⟩,⟨⟨Z512,(R (R Z4182 u14 14) u78 78),Z512,Z512⟩,⟨Z1400,Z5984,Z1400,Z1400⟩,⟨(R u43 Z2214 43),Z6934,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4909 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z6264 u16 16),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7236,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1109 30),(R (R (R Z5137 u14 14) u78 78) u127 127),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1890,Z6476,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z7427,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z382,Z4012,Z382,Z382⟩,⟨Z1279,Z5435,Z1279,Z1279⟩,⟨Z2064,Z6786,Z2064,Z2064⟩,Z2785⟩,⟨⟨(R Z586 u16 16),Z4318,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6048,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u107 Z2237 107),Z6978,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z5024,Z934,Z934⟩,⟨Z1742,Z6304,Z1742,Z1742⟩,⟨(R u49 Z2502 49),(R Z7314 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z276,Z3762,Z276,Z276⟩,⟨Z1140,(R (R Z5155 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1967,(R Z6554 u92 92),Z1967,Z1967⟩,⟨Z2666,Z7509,Z2666,Z2666⟩⟩,⟨⟨Z402,(R (R Z4129 u14 14) u78 78),Z402,Z402⟩,⟨Z1309,Z5608,Z1309,Z1309⟩,⟨Z2093,Z6833,Z2093,Z2093⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z617 u92 92),Z4520,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1515 u94 94),Z6092,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7060 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1031 84),(R (R Z5089 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,Z6372,Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R Z7337 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3816,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1159 23),(R (R (R Z5174 u14 14) u56 56) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1990,Z6640,Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z7619,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z483,(R (R Z4154 u14 14) u78 78),Z483,Z483⟩,⟨Z1353,Z5772,Z1353,Z1353⟩,⟨Z2178,Z6895,Z2178,Z2178⟩,(R u128 Z2886 128)⟩,⟨⟨Z750,(R Z4648 u127 127),Z750,Z750⟩,⟨(R u30 (R Z1544 u14 14) 30),(R Z6132 u92 92),(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u109 Z2315 109),Z7092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z822,(R (R Z4766 u14 14) u78 78),Z822,Z822⟩,⟨Z1591,Z6222,Z1591,Z1591⟩,⟨(R u109 Z2356 109),(R (R Z7178 u16 16) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z182,Z3613,Z182,Z182⟩,⟨Z1095,(R (R (R Z5123 u14 14) u56 56) u78 78),Z1095,Z1095⟩,⟨Z1870,Z6440,Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R Z7379 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z359,Z3882,Z359,Z359⟩,⟨Z1242,Z5258,Z1242,Z1242⟩,⟨Z2046,(R Z6765 u16 16),Z2046,Z2046⟩,⟨Z2773,(R Z7695 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4188 u14 14) u78 78) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),Z6007,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),Z6942,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),(R (R Z4913 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u30 Z1636 30),(R Z6272 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7255 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1113 30),(R (R Z5141 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1925 109),Z6484,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7434 u92 92),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z388,(R Z4036 u56 56),Z388,Z388⟩,⟨Z1286,Z5446,Z1286,Z1286⟩,⟨Z2078,Z6800,Z2078,Z2078⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z591 u16 16),Z4426,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1471 30),Z6056,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2241 107),Z7018,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨(R u84 Z971 84),(R (R Z5060 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,Z6320,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z7321 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z286,Z3767,Z286,Z286⟩,⟨(R Z1146 u94 94),(R (R Z5159 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1976,Z6602,Z1976,Z1976⟩,⟨(R u124 Z2671 124),Z7572,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z406,(R (R Z4138 u14 14) u78 78),Z406,Z406⟩,⟨Z1317,Z5661,Z1317,Z1317⟩,⟨Z2099,Z6858,Z2099,Z2099⟩,Z2872⟩,⟨⟨(R u45 Z634 45),Z4548,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1521 30),(R Z6108 u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7064 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨Z159,Z3559,Z159,Z159⟩,⟨(R u84 Z1038 84),(R (R Z5093 u14 14) u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1818 107),Z6390,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z7341 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨(R u23 Z1163 23),(R (R (R Z5179 u14 14) u56 56) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1994,Z6666,Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R Z7646 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,(R (R Z4161 u14 14) u78 78),Z489,Z489⟩,⟨(R Z1358 u94 94),(R Z5782 u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2197,(R Z6917 u16 16),Z2197,Z2197⟩,(R u49 Z2908 49)⟩,⟨⟨Z755,(R Z4716 u56 56),Z755,Z755⟩,⟨Z1575,Z6152,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z7107,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3303 124) 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R (R Z4753 u14 14) u78 78),Z773,Z773⟩,⟨(R u23 Z1580 23),(R Z6170 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2325 109),Z7125,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3581,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1044 23),(R (R (R Z5098 u14 14) u56 56) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1833,Z6418,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7351 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z344,Z3849,Z344,Z344⟩,⟨(R u23 Z1168 23),(R (R (R Z5188 u14 14) u56 56) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2018,Z6713,Z2018,Z2018⟩,⟨(R Z2755 u56 56),Z7661,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z505,(R (R Z4170 u14 14) u78 78),Z505,Z505⟩,⟨Z1365,(R Z5966 u16 16),Z1365,Z1365⟩,⟨Z2202,(R (R Z6922 u16 16) u92 92),Z2202,Z2202⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z827 u78 78),Z4826,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1610,(R Z6242 u16 16),Z1610,Z1610⟩,⟨(R Z2381 u78 78),Z7191,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z189,Z3620,Z189,Z189⟩,⟨(R u30 Z1100 30),(R (R Z5129 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1879,(R Z6454 u92 92),Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z7388 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z369,Z3976,Z369,Z369⟩,⟨Z1247,Z5271,Z1247,Z1247⟩,⟨Z2051,(R Z6772 u16 16),Z2051,Z2051⟩,⟨Z2778,Z7804,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z554 107),Z4224,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1416,Z6032,Z1416,Z1416⟩,⟨(R u107 Z2229 107),Z6964,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2984 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z920 84),(R (R Z4919 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u128 Z1671 128),(R Z6284 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2481 128),(R Z7300 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z263,Z3719,Z263,Z263⟩,⟨Z1125,(R (R (R Z5147 u14 14) u78 78) u127 127),Z1125,Z1125⟩,⟨Z1953,Z6522,Z1953,Z1953⟩,⟨(R u124 Z2659 124),Z7469,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z394,Z4076,Z394,Z394⟩,⟨Z1299,(R Z5469 u56 56),Z1299,Z1299⟩,⟨Z2085,Z6813,Z2085,Z2085⟩,(R Z2834 u127 127)⟩,⟨⟨Z606,Z4472,Z606,Z606⟩,⟨Z1505,Z6074,Z1505,Z1505⟩,⟨(R u43 Z2249 43),(R Z7043 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),(R (R Z5065 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1772,Z6340,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z7328 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z296,Z3797,Z296,Z296⟩,⟨(R u23 Z1152 23),(R (R Z5165 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1983,Z6614,Z1983,Z1983⟩,⟨(R u49 Z2682 49),(R Z7593 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4144 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5749 u56 56) u127 127),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6871,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u109 Z664 109),Z4592,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1530 30),Z6118,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2308 45),Z7074,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u124 Z3308 124) 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R (R Z4758 u14 14) u78 78),Z808,Z808⟩,⟨Z1584,Z6184,Z1584,Z1584⟩,⟨Z2329,Z7153,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z175 84),Z3586,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1078,(R (R Z5116 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3868,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1209 23),Z5211,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2023,Z6725,Z2023,Z2023⟩,⟨(R Z2760 u56 56),Z7668,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z509,(R (R (R Z4175 u14 14) u56 56) u78 78),Z509,Z509⟩,⟨Z1397,Z5978,Z1397,Z1397⟩,⟨Z2206,(R Z6928 u16 16),Z2206,Z2206⟩,Z2952⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4904 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6252 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7217 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1106 30),(R (R Z5133 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1887,Z6468,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z7417,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3998,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1275,(R Z5276 u127 127),Z1275,Z1275⟩,⟨Z2058,(R Z6776 u16 16),Z2058,Z2058⟩,⟨Z2782,Z7834,Z2782,Z2782⟩⟩,⟨⟨Z559,Z4246,Z559,Z559⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z6040 u16 16),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u107 Z2234 107),Z6975,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z924 84),Z5012,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7305 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3759,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1133,(R (R Z5151 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1962,(R Z6548 u92 92),Z1962,Z1962⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7476,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z399,(R Z4120 u127 127),Z399,Z399⟩,⟨Z1306,(R Z5484 u56 56),Z1306,Z1306⟩,⟨Z2090,Z6823,Z2090,Z2090⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R Z614 u92 92),Z4508,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1510,Z6086,Z1510,Z1510⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7056 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z5069 u14 14) u56 56) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1779,Z6356,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R u23 Z1156 23),(R (R Z5170 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1987,Z6624,Z1987,Z1987⟩,⟨(R u113 Z2712 113),Z7612,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,(R (R Z4150 u14 14) u78 78),Z459,Z459⟩,⟨Z1341,Z5766,Z1341,Z1341⟩,⟨Z2175,Z6886,Z2175,Z2175⟩,Z2882⟩,⟨⟨(R Z747 u16 16),Z4624,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 (R Z1540 u14 14) 30),Z6126,(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u45 Z2312 45),Z7078,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z812,(R (R Z4762 u14 14) u78 78),Z812,Z812⟩,⟨Z1588,Z6210,Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z7167,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3601,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1091 u87 87),(R (R Z5120 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,Z6434,Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z7371 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨(R u84 Z1239 84),Z5248,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2041,Z6741,Z2041,Z2041⟩,⟨Z2769,Z7676,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4183 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1403,Z6000,Z1403,Z1403⟩,⟨(R u43 Z2221 43),Z6939,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4910 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1626 30),(R Z6266 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2435,(R Z7238 u92 92),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1110 30),(R (R Z5138 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 Z1892 45),Z6478,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z7428,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z4016,Z383,Z383⟩,⟨Z1281,Z5441,Z1281,Z1281⟩,⟨Z2067,Z6787,Z2067,Z2067⟩,Z2786⟩,⟨⟨(R Z587 u16 16),Z4332,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z6050,Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6979,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R Z5043 u56 56),Z936,Z936⟩,⟨Z1745,(R Z6310 u92 92),Z1745,Z1745⟩,⟨(R u49 Z2505 49),(R Z7316 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z277,Z3763,Z277,Z277⟩,⟨(R Z1142 u94 94),(R (R (R Z5156 u14 14) u78 78) u127 127),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1970,(R Z6558 u92 92),Z1970,Z1970⟩,⟨(R u84 Z2667 84),Z7543,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z403,(R (R Z4130 u14 14) u78 78),Z403,Z403⟩,⟨(R u30 Z1312 30),(R Z5613 u56 56),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2094,(R Z6842 u92 92),Z2094,Z2094⟩,Z2869⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨(R Z1516 u94 94),Z6094,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2275 107),(R Z7061 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z139,Z3553,Z139,Z139⟩,⟨(R u84 Z1034 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1784,Z6384,Z1784,Z1784⟩,⟨Z2522,(R Z7338 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u23 Z317 23),Z3817,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1160 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1991,Z6654,Z1991,Z1991⟩,⟨(R u113 Z2719 113),Z7623,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4156 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5773 u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2180,Z6896,Z2180,Z2180⟩,Z2889⟩,⟨⟨Z751,(R Z4672 u127 127),Z751,Z751⟩,⟨(R u30 (R Z1545 u14 14) 30),Z6138,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u109 Z2316 109),Z7095,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z823,(R (R (R Z4767 u14 14) u78 78) u127 127),Z823,Z823⟩,⟨(R u23 Z1592 23),(R Z6234 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2357 109),(R Z7182 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3614,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1096,(R (R Z5125 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1875,Z6442,Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z7383 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨Z1243,(R Z5267 u127 127),Z1243,Z1243⟩,⟨Z2047,(R Z6766 u16 16),Z2047,Z2047⟩,⟨Z2774,(R Z7742 u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z545 107),Z4196,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),Z6008,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),Z6947,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z905 u20 20),(R (R Z4914 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6274 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7294 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R (R Z5142 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z6486,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7442,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z390,Z4044,Z390,Z390⟩,⟨Z1287,(R Z5453 u127 127),Z1287,Z1287⟩,⟨Z2079,Z6806,Z2079,Z2079⟩,(R u23 Z2807 23)⟩,⟨⟨Z592,Z4432,Z592,Z592⟩,⟨(R u30 Z1474 30),(R Z6062 u92 92),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2243 43),Z7019,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z972 84),(R (R Z5061 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1756,Z6326,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z289,Z3771,Z289,Z289⟩,⟨(R Z1147 u94 94),(R (R Z5160 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1979,Z6606,Z1979,Z1979⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7573,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4140 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1318 30),Z5670,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2100,Z6863,Z2100,Z2100⟩,Z2873⟩,⟨⟨(R u109 Z657 109),Z4560,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1523 30),Z6110,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2299 45),(R Z7065 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3572,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5094 u14 14) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u107 Z1819 107),Z6402,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3842,Z331,Z331⟩,⟨(R u23 Z1164 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1995,Z6674,Z1995,Z1995⟩,⟨Z2731,(R Z7647 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z495,(R (R Z4163 u14 14) u78 78),Z495,Z495⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5788 u127 127),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2198,(R Z6918 u16 16),Z2198,Z2198⟩,(R u49 Z2911 49)⟩,⟨⟨Z756,(R (R Z4720 u56 56) u127 127),Z756,Z756⟩,⟨Z1576,Z6154,Z1576,Z1576⟩,⟨(R u109 Z2321 109),(R Z7108 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3304 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,(R (R Z4755 u14 14) u78 78),Z774,Z774⟩,⟨(R u23 Z1581 23),Z6174,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2326 109),(R Z7134 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3582,Z172,Z172⟩,⟨Z1067,(R (R Z5100 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1837,Z6420,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3854,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1201,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u127 127),Z1201,Z1201⟩,⟨Z2020,(R Z6715 u16 16),Z2020,Z2020⟩,⟨(R Z2756 u56 56),Z7663,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4172 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(R Z5968 u16 16),Z1383,Z1383⟩,⟨Z2203,(R Z6925 u16 16),Z2203,Z2203⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z829 u78 78),Z4828,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1619 u87 87),(R Z6244 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7192 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3632,Z194,Z194⟩,⟨(R u30 Z1103 30),(R (R Z5130 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1884,(R Z6456 u92 92),Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R Z7392 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,(R (R Z3978 u14 14) u78 78),Z372,Z372⟩,⟨(R Z1251 u87 87),Z5272,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2053,(R Z6773 u16 16),Z2053,Z2053⟩,⟨Z2779,Z7819,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z556 107),Z4232,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,Z6034,Z1419,Z1419⟩,⟨(R u107 Z2230 107),Z6965,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2985 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z921 84),(R (R (R Z4920 u14 14) u78 78) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z6286 u16 16),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨Z2483,(R Z7301 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R Z268 u14 14),Z3733,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1127,(R (R Z5148 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1955,(R Z6538 u92 92),Z1955,Z1955⟩,⟨Z2660,Z7470,Z2660,Z2660⟩⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,⟨Z1302,(R Z5472 u127 127),Z1302,Z1302⟩,⟨Z2086,Z6814,Z2086,Z2086⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z609,Z4476,Z609,Z609⟩,⟨Z1506,Z6076,Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z7051,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),(R (R Z5066 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1774,Z6350,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z7329 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1153 23),(R (R Z5166 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1984,Z6616,Z1984,Z1984⟩,⟨(R u49 Z2688 49),(R Z7595 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4146 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1324 30),Z5755,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6872,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2878⟩,⟨⟨(R Z665 u78 78),Z4596,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1532 30),Z6120,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2309 45),Z7075,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u124 Z3309 124) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,(R (R Z4759 u14 14) u78 78),Z809,Z809⟩,⟨Z1585,Z6186,Z1585,Z1585⟩,⟨(R u45 Z2330 45),Z7158,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z176,Z3587,Z176,Z176⟩,⟨Z1088,(R (R Z5117 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1856,Z6428,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3873,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1215,Z5212,Z1215,Z1215⟩,⟨Z2032,Z6727,Z2032,Z2032⟩,⟨Z2763,Z7669,Z2763,Z2763⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4176 u14 14) u56 56) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1398,Z5980,Z1398,Z1398⟩,⟨(R u43 Z2212 43),(R Z6929 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2963⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4906 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z6254 u16 16) u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7225,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R (R Z5134 u14 14) u56 56) u78 78),Z1107,Z1107⟩,⟨Z1888,Z6470,Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z7418,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,Z4000,Z380,Z380⟩,⟨Z1276,Z5432,Z1276,Z1276⟩,⟨Z2060,Z6780,Z2060,Z2060⟩,Z2783⟩,⟨⟨Z565,Z4248,Z565,Z565⟩,⟨(R Z1436 u60 60),Z6042,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2235 107),Z6976,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,Z5015,Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6300,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R Z7307 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3760,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1134,(R (R Z5152 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1963,(R Z6550 u92 92),Z1963,Z1963⟩,⟨(R u84 Z2664 84),Z7479,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z400,(R (R Z4122 u14 14) u78 78),Z400,Z400⟩,⟨Z1307,(R Z5487 u127 127),Z1307,Z1307⟩,⟨Z2091,Z6824,Z2091,Z2091⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z615 u92 92),(R Z4512 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1513 u94 94),Z6088,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7057 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1027 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1780,Z6358,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z7335 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3813,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1157 23),(R (R (R Z5171 u14 14) u78 78) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1988,Z6630,Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z7613,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,(R (R Z4151 u14 14) u78 78),Z475,Z475⟩,⟨Z1342,(R Z5767 u127 127),Z1342,Z1342⟩,⟨Z2176,Z6887,Z2176,Z2176⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z748 u16 16),(R Z4636 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1541 30),Z6128,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2313 109),Z7082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z820,(R (R Z4763 u14 14) u78 78),Z820,Z820⟩,⟨(R u23 Z1589 23),Z6218,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2335 45),(R Z7173 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z180,Z3602,Z180,Z180⟩,⟨Z1093,(R (R Z5121 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1866,Z6436,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z7374 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,Z3880,Z356,Z356⟩,⟨(R u84 Z1240 84),Z5251,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2043,Z6742,Z2043,Z2043⟩,⟨Z2770,Z7678,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4184 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1404,Z6005,Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z6940,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4911 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1627 30),(R Z6268 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2456 u64 64),Z7246,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3680,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1111,(R (R Z5139 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u109 Z1918 109),Z6480,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,Z7429,Z2626,Z2626⟩⟩,⟨⟨Z384,Z4020,Z384,Z384⟩,⟨Z1283,Z5443,Z1283,Z1283⟩,⟨Z2076,Z6788,Z2076,Z2076⟩,Z2787⟩,⟨⟨(R Z588 u16 16),Z4338,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1467 30),Z6052,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2239 107),(R Z6995 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),Z5045,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1748,(R Z6312 u92 92),Z1748,Z1748⟩,⟨(R u113 Z2506 113),(R Z7317 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z283,Z3764,Z283,Z283⟩,⟨(R Z1143 u94 94),(R (R Z5157 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1973,(R Z6560 u92 92),Z1973,Z1973⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7561,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z404,(R (R Z4131 u14 14) u78 78),Z404,Z404⟩,⟨(R u30 Z1313 30),Z5623,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2095,Z6856,Z2095,Z2095⟩,Z2870⟩,⟨⟨(R u45 Z631 45),(R Z4540 u56 56),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),Z6096,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7062 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z141,Z3555,Z141,Z141⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z5091 u14 14) u78 78),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u43 Z1789 43),Z6386,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z7339 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3818,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),(R (R (R Z5177 u14 14) u78 78) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1992,Z6658,Z1992,Z1992⟩,⟨(R u113 Z2720 113),Z7640,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4158 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5777,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2193,Z6898,Z2193,Z2193⟩,Z2893⟩,⟨⟨Z752,(R Z4696 u56 56),Z752,Z752⟩,⟨Z1572,Z6140,Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z7103,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z824 u78 78),Z4774,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1599,(R Z6236 u16 16),Z1599,Z1599⟩,⟨(R u109 Z2360 109),(R Z7184 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z185,Z3616,Z185,Z185⟩,⟨(R u30 Z1097 30),(R (R (R Z5126 u14 14) u78 78) u127 127),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1876,Z6444,Z1876,Z1876⟩,⟨Z2575,(R Z7384 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z363,Z3884,Z363,Z363⟩,⟨(R u84 Z1244 84),Z5268,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2048,(R Z6767 u16 16),Z2048,Z2048⟩,⟨Z2775,Z7797,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z547 107),Z4202,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),Z6016,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z6956,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),(R (R Z4915 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1659,(R Z6276 u16 16),Z1659,Z1659⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7295 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1115 30),(R (R Z5143 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1931 109),Z6488,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7449 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z391,(R Z4048 u127 127),Z391,Z391⟩,⟨Z1290,Z5454,Z1290,Z1290⟩,⟨Z2081,(R Z6808 u92 92),Z2081,Z2081⟩,(R Z2808 u56 56)⟩,⟨⟨Z596,Z4436,Z596,Z596⟩,⟨(R u30 Z1475 30),(R Z6064 u92 92),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2244 43),Z7023,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,(R (R Z5062 u14 14) u78 78),Z982,Z982⟩,⟨Z1768,Z6334,Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z7325 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨(R u23 Z1149 23),(R (R (R Z5161 u14 14) u56 56) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1980,Z6608,Z1980,Z1980⟩,⟨(R u84 Z2673 84),Z7574,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4141 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1319 30),(R Z5671 u127 127),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2101,Z6865,Z2101,Z2101⟩,(R u128 Z2874 128)⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1524 30),Z6112,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2300 45),Z7068,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3575,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5095 u14 14) u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u107 Z1827 107),Z6404,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7347 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z333,Z3843,Z333,Z333⟩,⟨(R u23 Z1165 23),(R (R (R Z5183 u14 14) u56 56) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1996,Z6676,Z1996,Z1996⟩,⟨Z2734,(R Z7648 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z499,(R (R Z4164 u14 14) u78 78),Z499,Z499⟩,⟨Z1360,(R Z5792 u56 56),Z1360,Z1360⟩,⟨Z2199,(R Z6919 u16 16),Z2199,Z2199⟩,(R u113 Z2924 113)⟩,⟨⟨Z758,(R Z4732 u127 127),Z758,Z758⟩,⟨(R u23 Z1577 23),Z6156,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2322 109),Z7112,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3305 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z775,(R (R Z4756 u14 14) u78 78),Z775,Z775⟩,⟨Z1582,Z6178,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z7149,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3583,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1076,(R (R (R Z5101 u14 14) u78 78) u127 127),Z1076,Z1076⟩,⟨Z1849,Z6422,Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z348,Z3861,Z348,Z348⟩,⟨(R u23 Z1203 23),(R (R (R Z5192 u14 14) u78 78) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2021,Z6718,Z2021,Z2021⟩,⟨(R Z2757 u56 56),Z7664,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4173 u14 14) u56 56) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,Z5974,Z1385,Z1385⟩,⟨Z2204,(R Z6926 u16 16),Z2204,Z2204⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4861,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6246 u16 16),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7198,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1104 30),(R (R Z5131 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1885,Z6464,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z7411,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z3980 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,(R Z5273 u56 56),Z1254,Z1254⟩,⟨Z2054,(R Z6774 u16 16),Z2054,Z2054⟩,⟨Z2780,Z7823,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z557 107),Z4236,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,Z6036,Z1425,Z1425⟩,⟨(R u107 Z2232 107),Z6966,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z922 84),Z4960,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6294,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R Z7302 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3756,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1128,(R (R Z5149 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1956,(R Z6540 u92 92),Z1956,Z1956⟩,⟨(R u84 Z2661 84),Z7474,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z396,(R Z4108 u56 56),Z396,Z396⟩,⟨Z1304,Z5473,Z1304,Z1304⟩,⟨Z2087,(R Z6819 u92 92),Z2087,Z2087⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z612 u92 92),Z4480,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1507,Z6080,Z1507,Z1507⟩,⟨(R u107 Z2269 107),(R Z7054 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1021 84),(R (R Z5067 u14 14) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1775,Z6352,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z7330 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1154 23),(R (R Z5167 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1985,Z6618,Z1985,Z1985⟩,⟨(R u49 Z2694 49),Z7608,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4148 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1325 30),(R Z5757 u56 56),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6874,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2880 128)⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R u30 Z1534 30),Z6122,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2310 45),Z7076,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R Z3314 u127 127) 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,(R (R Z4760 u14 14) u78 78),Z810,Z810⟩,⟨(R u23 Z1586 23),Z6188,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2331 45),Z7160,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3598,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1089 u87 87),(R (R Z5118 u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1858,Z6430,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3874,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5221 u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2035,(R Z6732 u16 16),Z2035,Z2035⟩,⟨Z2764,Z7673,Z2764,Z2764⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4181 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1399,Z5982,Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z6933,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4908 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z6256 u16 16) u92 92),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7228 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R Z5136 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1889,Z6472,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z7419,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z381,Z4004,Z381,Z381⟩,⟨Z1278,Z5433,Z1278,Z1278⟩,⟨Z2062,Z6781,Z2062,Z2062⟩,Z2784⟩,⟨⟨Z579,(R Z4252 u127 127),Z579,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),Z6044,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u107 Z2236 107),Z6977,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z5019,Z927,Z927⟩,⟨Z1731,Z6302,Z1731,Z1731⟩,⟨(R u49 Z2499 49),(R Z7308 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3761,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1137,(R (R (R Z5153 u14 14) u56 56) u78 78),Z1137,Z1137⟩,⟨Z1965,(R Z6552 u92 92),Z1965,Z1965⟩,⟨(R u124 Z2665 124),Z7508,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z401,(R (R Z4124 u14 14) u78 78),Z401,Z401⟩,⟨(R u30 Z1308 30),Z5598,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2092,Z6825,Z2092,Z2092⟩,Z2867⟩,⟨⟨(R Z616 u92 92),Z4516,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1514 u94 94),Z6090,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z7058 u16 16) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3548,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1028 84),(R (R (R Z5072 u14 14) u78 78) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1781,(R Z6362 u92 92),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z7336 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z309,Z3814,Z309,Z309⟩,⟨(R u23 Z1158 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1989,Z6638,Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z7618,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4152 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1343,Z5769,Z1343,Z1343⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z749 u16 16),Z4644,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 (R Z1542 u14 14) 30),(R Z6130 u92 92),(R u30 (R Z1542 u14 14) 30),(R u30 (R Z1542 u14 14) 30)⟩,⟨(R u109 Z2314 109),Z7091,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z821,(R (R (R Z4764 u14 14) u56 56) u78 78),Z821,Z821⟩,⟨(R u23 Z1590 23),Z6220,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2337 45),(R Z7175 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3603,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1094 u87 87),(R (R Z5122 u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z6438,Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z7377 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3881,Z357,Z357⟩,⟨Z1241,(R Z5257 u127 127),Z1241,Z1241⟩,⟨Z2044,Z6758,Z2044,Z2044⟩,⟨Z2772,Z7682,Z2772,Z2772⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4186 u14 14) u78 78) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),Z6006,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2223 43),Z6941,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z2973 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R (R Z4912 u14 14) u78 78),Z883,Z883⟩,⟨Z1630,(R Z6270 u16 16),Z1630,Z1630⟩,⟨(R Z2457 u16 16),(R Z7249 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1112 30),(R (R Z5140 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 Z1924 109),Z6482,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z7430,Z2628,Z2628⟩⟩,⟨⟨Z387,Z4032,Z387,Z387⟩,⟨Z1284,Z5444,Z1284,Z1284⟩,⟨Z2077,Z6789,Z2077,Z2077⟩,(R u23 Z2802 23)⟩,⟨⟨(R Z590 u16 16),Z4422,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1468 30),Z6054,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2240 107),Z7012,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨Z87,Z3491,Z87,Z87⟩,⟨(R u84 Z970 84),(R (R Z5058 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z6318,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z7320 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,Z3765,Z285,Z285⟩,⟨(R Z1145 u94 94),(R (R Z5158 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1975,(R Z6564 u92 92),Z1975,Z1975⟩,⟨(R u84 Z2670 84),Z7571,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z405,(R (R Z4132 u14 14) u78 78),Z405,Z405⟩,⟨(R u30 Z1314 30),Z5653,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2097,Z6857,Z2097,Z2097⟩,(R u128 Z2871 128)⟩,⟨⟨(R u45 Z633 45),Z4546,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1520 30),(R Z6106 u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2277 107),(R Z7063 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨Z156,Z3557,Z156,Z156⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z5092 u14 14) u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u107 Z1815 107),Z6388,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z7340 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3823,Z328,Z328⟩,⟨(R u23 Z1162 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1993,Z6664,Z1993,Z1993⟩,⟨(R u113 Z2725 113),(R Z7645 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z488,(R (R Z4160 u14 14) u78 78),Z488,Z488⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5778 u127 127),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2195,(R Z6901 u16 16),Z2195,Z2195⟩,(R u49 Z2902 49)⟩,⟨⟨Z753,(R Z4708 u127 127),Z753,Z753⟩,⟨(R u23 Z1574 23),Z6148,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2319 109),Z7104,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z825 u78 78),Z4802,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1601,(R Z6238 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2361 109),(R Z7186 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3618,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1098,(R (R Z5127 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1877,Z6450,Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z7385 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨(R u84 Z1245 84),Z5269,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2049,(R Z6768 u16 16),Z2049,Z2049⟩,⟨Z2776,Z7798,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z548 107),Z4216,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),Z6018,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2227 107),Z6959,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),(R (R Z4916 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u128 Z1660 128),(R Z6278 u16 16),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u128 Z2473 128),(R Z7296 u16 16),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1122,(R (R (R Z5144 u14 14) u56 56) u78 78),Z1122,Z1122⟩,⟨Z1939,Z6510,Z1939,Z1939⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7451 u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z392,(R (R Z4050 u14 14) u78 78),Z392,Z392⟩,⟨Z1292,(R Z5463 u127 127),Z1292,Z1292⟩,⟨Z2082,Z6811,Z2082,Z2082⟩,Z2816⟩,⟨⟨Z602,Z4440,Z602,Z602⟩,⟨Z1503,Z6070,Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z7024,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),(R (R Z5063 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,Z6336,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z7326 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3793,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1150 23),(R (R Z5163 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1981,Z6610,Z1981,Z1981⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7590 u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4142 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1320 30),(R Z5692 u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6869,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u109 Z660 109),Z4584,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1526 30),Z6114,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2301 45),Z7069,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3578,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z5096 u14 14) u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u107 Z1828 107),Z6406,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7349 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z335,Z3845,Z335,Z335⟩,⟨(R u23 Z1166 23),(R (R Z5185 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2006,Z6690,Z2006,Z2006⟩,⟨Z2751,(R Z7650 u92 92),Z2751,Z2751⟩⟩,⟨⟨Z500,(R (R Z4166 u14 14) u78 78),Z500,Z500⟩,⟨Z1361,Z5956,Z1361,Z1361⟩,⟨Z2200,(R Z6920 u16 16),Z2200,Z2200⟩,(R u113 Z2928 113)⟩,⟨⟨Z767,(R (R Z4733 u14 14) u78 78),Z767,Z767⟩,⟨Z1578,Z6158,Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z7114,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32276 ok32276)
