import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1153025968144105492) (lf 57349)) (node (lf 12550774955) (lf 139651063988348) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147973) (lf 9371864818334892130348) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 140750105600060) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111943) (lf 3211625) (lf 1099008062188847212) (lf 110512261111943)) (node (lf 1499191) (lf 102262903357464) (lf 1499191) (lf 1499191)) (node (lf 131405532717199) (lf 14227996756) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 1153011673687425032) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 13087244312) (lf 8707800042780114944038) (lf 10671546503)) (node (lf 7010609527555859234970) (lf 123155906297886) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 1008908579166224442) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 90170691190796) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 983075) (lf 1153052358839484472) (lf 1351717)) (node (lf 17248559295) (lf 7527109343968265453608) (lf 17248559295) (lf 17248559295)) (node (lf 1040479) (lf 1008922872817385556) (lf 1040479) (lf 1040479)) (node (lf 3285391) (lf 1062977062656868364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3473729) (lf 801734202898137130) (lf 1597575)) (node (lf 59927477723149) (lf 837761893560287256) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262138234951729288) (lf 113261912113206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 140751650029648) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3506545) (lf 8707628904894762926116) (lf 5167489035)) (node (lf 105015777091735) (lf 112158239719448) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965263) (lf 7527109351664846848054) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538450182222) (lf 8560090965708674318344) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1302683) (lf 89620801880094) (lf 8707709972986590625834) (lf 1302683)) (node (lf 12953559227) (lf 7379562407478526738462) (lf 12953559227) (lf 12953559227)) (node (lf 6510288969) (lf 918839885421969472) (lf 6510288969) (lf 6510288969)) (node (lf 8389615731) (lf 855774093314916364) (lf 8389615731) (lf 8389615731))) (node (node (lf 88859811120682653817520134) (lf 1144021519950659638) (lf 1153035866433257532) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 936823494854443016) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326221) (lf 1071944681774759950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 846777895753318456) (lf 4630683653)) (node (lf 1564839) (lf 94565516541976) (lf 1564839) (lf 1564839)) (node (lf 59928551710789) (lf 139650460008506) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542568) (lf 720654014831771656) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1006739465) (lf 3219847) (lf 7674701308757696561188) (lf 1006739465)) (node (lf 66524279136281) (lf 1144037459110920216) (lf 66524279136281) (lf 66524279136281)) (node (lf 123159329751244) (lf 927841587118587958) (lf 123159329751244) (lf 123159329751244)) (node (lf 1657386792527921232) (lf 8781496930589865377800) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 120957017735316) (lf 837764099630121004) (lf 7231970451485188653106) (lf 120957017735316)) (node (lf 12953575611) (lf 9371864810638310735902) (lf 12953575611) (lf 12953575611)) (node (lf 1007643) (lf 7600977402648716738632) (lf 1007643) (lf 1007643)) (node (lf 14020088509751603462204) (lf 1062942977795899404) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 31338833174537) (lf 1144021520621748288) (lf 1153049060707205182) (lf 31338833174537)) (node (lf 117111747289221) (lf 105564659515436) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 116009886548010) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 7010591488410552565774) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1062953976402378814) (lf 11208302727)) (node (lf 12953428137) (lf 864791188308672536) (lf 12953428137) (lf 12953428137)) (node (lf 130306960662733) (lf 13422788680) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 828750301493657608) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074131) (lf 107213658325016) (lf 6936777503711955402790) (lf 46730922074131)) (node (lf 34638710399019) (lf 6862963501421172195358) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002018649834406084) (lf 900822187572265018) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306045013) (lf 1153051256106614792) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8191210140627843104910) (lf 13422362659) (lf 8707709980683172020280) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 774711502937882664) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 927853681478058060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881518900173848766) (lf 1062952873400696844) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11342749833) (lf 112163273277516) (lf 9003074071839315427408) (lf 11342749833)) (node (lf 15503777927) (lf 7084387488397454164012) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 950360687853895722) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 8707800029585975410702) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 828752502127525924) (lf 155655)) (node (lf 15772115115) (lf 837756396002066456) (lf 15772115115) (lf 15772115115)) (node (lf 119311039013061) (lf 954857686519414828) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 1044951124778221630) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812293645844612) (lf 3244397) (lf 6272640672762163413028) (lf 900812293645844612)) (node (lf 31339772698647) (lf 105561438289944) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092566125265038) (lf 15033303136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307833036972) (lf 8560036922513145774088) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 31337759301641) (lf 13087522846) (lf 8781695105466144456742) (lf 31337759301641)) (node (lf 9224218816401005428890) (lf 139648580960286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728711) (lf 1144016568390189114) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 103364830920716) (lf 17114783927) (lf 17114783927))) (node (node (lf 10773348921001831055364) (lf 1597564) (lf 8560145037491505184828) (lf 10773348921001831055364)) (node (lf 12953559201) (lf 837761897721184296) (lf 12953559201) (lf 12953559201)) (node (lf 2089183) (lf 1144030862041284692) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 1071986461069115404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3178821) (lf 882798996190953514) (lf 1335443)) (node (lf 15906218155) (lf 954855485616750616) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 12214796342) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 87970057125896) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167751181) (lf 3228021) (lf 6936804524210208047140) (lf 5167751181)) (node (lf 135801968418983) (lf 1008919572671741976) (lf 135801968418983) (lf 135801968418983)) (node (lf 62128917192781) (lf 7600923349557583544374) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 7231952413996934955016) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579283) (lf 837761893560287267) (lf 8560145027595900534826) (lf 10671579283)) (node (lf 1564735) (lf 864777997390446622) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 927847083871420480) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 1062939679260966924) (lf 8523833403) (lf 8523833403))) (node (node (lf 100616656707719) (lf 954870335869190202) (lf 1153049060572987452) (lf 100616656707719)) (node (lf 46734143692805) (lf 9371873823335123632168) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005126304) (lf 140751649439752) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440913) (lf 7674584203072756809742) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 1062950677867495480) (lf 13221568645)) (node (lf 1958079) (lf 12482723864) (lf 1958079) (lf 1958079)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 6789041405042750504968) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1225023080049508360) (lf 3441021) (lf 8560226089090658467876) (lf 1225023080049508360)) (node (lf 66524279021593) (lf 139646433427480) (lf 66524279021593) (lf 66524279021593)) (node (lf 1745107) (lf 100063880544310) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1153025967338799112) (lf 7852679219) (lf 7852679219))) (node (node (lf 120958896832660) (lf 107213927448620) (lf 7674701316454277955634) (lf 120958896832660)) (node (lf 106115691372703) (lf 9371873817837565493278) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 927851481917931592) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 1044932977064558604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57728185999397) (lf 1008916280780783688) (lf 8560226106682844512324) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 116559775957036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 129756533358700) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 7010609502809062080526) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 936856485370658884) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 954863182198259736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1062963875027697860) (lf 123158993305676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 936836692550746120) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678253408260) (lf 1597464) (lf 1153022670817132582) (lf 1243039678253408260)) (node (lf 34638576115755) (lf 7822194193255813709854) (lf 34638576115755) (lf 34638576115755)) (node (lf 729159) (lf 7600977394952135344186) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 738668406630367244) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15100813471) (lf 13691543628) (lf 8707718987882426777656) (lf 15100813471)) (node (lf 1581121) (lf 109962437656616) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1008918475039309900) (lf 8389402717) (lf 8389402717)) (node (lf 17249059008) (lf 1044939574134423564) (lf 17249059008) (lf 17249059008))) (node (node (lf 128104447385737) (lf 116561319690324) (lf 9003074085033454960744) (lf 128104447385737)) (node (lf 57729796874309) (lf 837764096744439852) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 950373881993625642) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 8781695092272004923406) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1062939682751217700) (lf 1106053)) (node (lf 24741897609229) (lf 927828389891653656) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1144008871808729132) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 950373883738456132) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3211631) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 954873077803057176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412365) (lf 983152) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574827) (lf 6789167505832317108232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028832560988180) (lf 864777994370547742) (lf 1153019372550635562) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 7379535385880762466334) (lf 68723839311931) (lf 68723839311931)) (node (lf 1630359) (lf 7822320312737077985344) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 127554087092236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026915284316102818) (lf 900819985864507427) (lf 8560172059089269456956) (lf 1026915284316102818)) (node (lf 17248559289) (lf 7600923341861002149928) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 123153624727648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3383707) (lf 140753863868428) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1098971778305130538) (lf 872488965)) (node (lf 15906218149) (lf 11543085080) (lf 15906218149) (lf 15906218149)) (node (lf 5302214667) (lf 109963645616186) (lf 5302214667) (lf 5302214667)) (node (lf 62129453998121) (lf 828737101985054728) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301854223) (lf 3375481) (lf 7010609514903689986084) (lf 5301854223)) (node (lf 9076626847213796245654) (lf 1144027563506122776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223433) (lf 7822320307239519846454) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 8781478916191355863048) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627467) (lf 954870334661230632) (lf 1153029268155433002) (lf 12550627467)) (node (lf 35738356211743) (lf 7527172388865490616350) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 954868682172563520) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 936839987327189004) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503646887) (lf 107214866972730) (lf 1153052359107919932) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 92367030714408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 116012436029452) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 7010510423617259749390) (lf 3178773) (lf 3178773)))) (node (node (node (lf 882795696851320965) (lf 3391829) (lf 882808891795603516) (lf 882795696851320965)) (node (lf 16040583339) (lf 13825064984) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947140) (lf 12885917760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255299691) (lf 7674485120582419595272) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3383707) (lf 8707908128071660404772) (lf 1204243)) (node (lf 105565532897448) (lf 7527028273677414498334) (lf 105565532897448) (lf 105565532897448)) (node (lf 1744981) (lf 7527136375461634375738) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 8707800026287440527368) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 13087719478) (lf 8560226096787239862322) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 1008893186271871006) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056415) (lf 9371900862525073948744) (lf 2056415) (lf 2056415)) (node (lf 141304358985967) (lf 936849882931986444) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10920940896786378440712) (lf 1144024264971190307) (lf 9003074065242245660740) (lf 10920940896786378440712)) (node (lf 5302198343) (lf 11543740460) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 950352990869733412) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8707709957593427836942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795335) (lf 3514795) (lf 1044949473497514064) (lf 1677795335)) (node (lf 102816619585683) (lf 1144014369366392856) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695823) (lf 139651667968076) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 140748226887688) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 107214866432024) (lf 8560136018197622521894) (lf 1237015)) (node (lf 105016045559987) (lf 9371720695450234617886) (lf 105016045559987) (lf 105016045559987)) (node (lf 974931) (lf 9371864826031473524794) (lf 974931) (lf 974931)) (node (lf 134706416615636) (lf 855761998686830604) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 303139) (lf 14227767331) (lf 1153029269094957112) (lf 303139)) (node (lf 1441187619047702584) (lf 123156577386536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 1008919573745631310) (lf 15101305045) (lf 15101305045)) (node (lf 17248813248) (lf 936856480001851404) (lf 17248813248) (lf 17248813248))) (node (node (lf 128105521160329) (lf 123158389456992) (lf 1153052362329145452) (lf 128105521160329)) (node (lf 57729796874249) (lf 900814491527741484) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 1098994318964588586) (lf 15638241477) (lf 15638241477)) (node (lf 3260715) (lf 1153055654555844622) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 936839992696242214) (lf 1597573)) (node (lf 59926403964941) (lf 86869740339224) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 102266795671606) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 1062965524495695952) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3408241) (lf 6936741473815424745508) (lf 11476885643)) (node (lf 105015777091763) (lf 1144024264971190296) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843434569) (lf 17046683768) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 1153014972222357512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 954870333990141982) (lf 7010609518202224869418) (lf 1269787)) (node (lf 1423205656265465914) (lf 837756399626174494) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510288981) (lf 9371846814931498893376) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543862660726840) (lf 17181179916) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 100063611633699) (lf 1153029269363392572) (lf 1368103)) (node (lf 565315) (lf 900812292504485928) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 139646433460344) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 855771899660582926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 855781796473192498) (lf 1409392645)) (node (lf 1400999) (lf 918828887084204056) (lf 1400999) (lf 1400999)) (node (lf 15772278987) (lf 123157785346106) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 936823494652559368) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10671480967) (lf 3473785) (lf 8707709969688055742500) (lf 10671480967)) (node (lf 35737953558569) (lf 116556554731544) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085573325) (lf 7600977392753112088630) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 7231970428395444469768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894357) (lf 11543085091) (lf 1153049059365027882) (lf 12684894357)) (node (lf 69823216705591) (lf 9371846796239801221150) (lf 69823216705591) (lf 69823216705591)) (node (lf 680011) (lf 1144019866925006912) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 846770192460890124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1384489) (lf 1008913531800387648) (lf 8560226103384309628990) (lf 1384489)) (node (lf 125908377215173) (lf 1144006672785539112) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 122606285078542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 1153014972625010702) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 1071960076145508412) (lf 2617368583)) (node (lf 1071961176328683662) (lf 983064) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306155323595) (lf 116561655005256) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 7674512142180183867400) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 3506559) (lf 1153051257985663012) (lf 10403094675)) (node (lf 105565532897448) (lf 756691607138664478) (lf 105565532897448) (lf 105565532897448)) (node (lf 102762974726248130400632852) (lf 864793391090106426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 8707908112678497615880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014166282391) (lf 12885426211) (lf 7010609525898806263864) (lf 105014166282391)) (node (lf 12819325087) (lf 86869741076510) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 1144024264971583560) (lf 1728667) (lf 1728667)) (node (lf 140204578824383) (lf 855787287454646284) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11342766217) (lf 1008918477656555596) (lf 8707908152260916215888) (lf 11342766217)) (node (lf 15503794375) (lf 819749697698054188) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 140752454975524) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8560145012202737745934) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899151881) (lf 3228003) (lf 140751448309840) (lf 4899151881)) (node (lf 1089973376620322978) (lf 927843783054671896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644900102929432590) (lf 13825409102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 7231862342004387381256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080563219) (lf 123158389325848) (lf 1153024869840420902) (lf 2080563219)) (node (lf 138001394393259) (lf 109961766567966) (lf 138001394393259) (lf 138001394393259)) (node (lf 581655) (lf 9371873833230728282170) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 1071934784021839884) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351843) (lf 15033983072) (lf 1153035866164822072) (lf 1351843)) (node (lf 12953575613) (lf 139649252048936) (lf 12953575613) (lf 12953575613)) (node (lf 1810645) (lf 113257751642190) (lf 1810645) (lf 1810645)) (node (lf 3219847) (lf 1062963868517138444) (lf 3219847) (lf 3219847))) (node (node (lf 10994736881380184383522) (lf 13087244400) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527523827993837576) (lf 8265060173910305767468) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 140751649833016) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 7231970434992514236436) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 1153051256911921172) (lf 155653)) (node (lf 11611234443) (lf 756691601501437976) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 927836089292013612) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 140752455172156) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111941) (lf 3309929) (lf 140753327358060) (lf 110512261111941)) (node (lf 34638441930803) (lf 1144016568389681176) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092566125297862) (lf 14228062292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307833233612) (lf 6789149491433807593480) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282224791) (lf 139651063988248) (lf 8781587019075087368230) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 10604118046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 102262903799866) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 91270202834956) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773096719422698307588) (lf 1335416) (lf 1153055657374416952) (lf 10773096719422698307588)) (node (lf 12953559225) (lf 7600896320263237877800) (lf 12953559225) (lf 12953559225)) (node (lf 778271) (lf 1008922873085821012) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 1071984262045827084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3506497) (lf 828755800662409258) (lf 1204363)) (node (lf 11068532865973856010252) (lf 864783491727163416) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769480) (lf 116560447045686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 140751447777360) (lf 1908841) (lf 1908841))) (node (node (lf 42334217674763) (lf 3539313) (lf 8781415881189735350308) (lf 42334217674763)) (node (lf 135802505339063) (lf 112158508154904) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750395977) (lf 837769593765707830) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 1153019370268934152) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269907) (lf 107212987924510) (lf 8781496949281563050026) (lf 1269907)) (node (lf 12685107373) (lf 7527136360068471586846) (lf 12685107373) (lf 12685107373)) (node (lf 8120967257) (lf 9371864829330008408128) (lf 8120967257) (lf 8120967257)) (node (lf 8389615723) (lf 882795691481792524) (lf 8389615723) (lf 8389615723))) (node (node (lf 10847144912192639614982) (lf 900822190994817082) (lf 8707908141265799938108) (lf 10847144912192639614982)) (node (lf 1663171) (lf 8265069178910537269288) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 950373879711924232) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162383) (lf 1098966279539032078) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 855785095008075832) (lf 4630814725)) (node (lf 1368207) (lf 94566053412888) (lf 1368207) (lf 1368207)) (node (lf 42336231399437) (lf 109964048269376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 6051171642093026263048) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940877) (lf 3375485) (lf 1153025969217847332) (lf 5435940877)) (node (lf 35737953443865) (lf 8053981208) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159329751240) (lf 954863184077553718) (lf 123159329751240) (lf 123159329751240)) (node (lf 1990771) (lf 9002857859474782650376) (lf 1990771) (lf 1990771))) (node (node (lf 990895282853200020) (lf 918841537910636588) (lf 8560136024794692288562) (lf 990895282853200020)) (node (lf 106115691405471) (lf 8265069173412979130398) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 8265060189303468556360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 1071950177184858124) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999399) (lf 918844288233209928) (lf 1153051259730493502) (lf 57728185999399)) (node (lf 125907840311429) (lf 109962706092076) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 116011228725310) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 7674674275065304383502) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1071961175657136190) (lf 13355786375)) (node (lf 12886311080) (lf 900819985864507416) (lf 12886311080) (lf 12886311080)) (node (lf 130306960629957) (lf 139651399532616) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 846764700003172360) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074117) (lf 94568939094040) (lf 6936804525309719674918) (lf 46730922074117)) (node (lf 33539064487979) (lf 7379472335485979164702) (lf 33539064487979) (lf 33539064487979)) (node (lf 8117540287063797563540) (lf 900822188109135930) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936103172250681444) (lf 1153052355618258952) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 8191210140627843072142) (lf 13423108168) (lf 1153024871048380472) (lf 8191210140627843072142)) (node (lf 140200551833759) (lf 100066832859176) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 927853681746493516) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 1071960072789655564) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637749925) (lf 1144026468625399884) (lf 1153051260938453072) (lf 15637749925)) (node (lf 1646665) (lf 7379535393577343860780) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 950362886877184042) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 8781587005880947834894) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 846766900637040676) (lf 548875)) (node (lf 8633913990596238000266) (lf 864777994168942616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 1008900882047959084) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1062965523287736382) (lf 7449927719) (lf 7449927719))) (node (node (lf 109962438189190) (lf 3309933) (lf 6789149506826970382372) (lf 109962438189190)) (node (lf 65424767508519) (lf 1144019866924613656) (lf 65424767508519) (lf 65424767508519)) (node (lf 8781650092016033906830) (lf 15033368672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 8707610875103090622472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759285257) (lf 819744752982736926) (lf 1153049059096592422) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 819742001653530654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 1144016568390221882) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 104464342564876) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348923200854310916) (lf 17046986878) (lf 8707718990081450033212) (lf 10773348923200854310916)) (node (lf 17248559293) (lf 837761897989619752) (lf 17248559293) (lf 17248559293)) (node (lf 1826975) (lf 116556555026516) (lf 1826975) (lf 1826975)) (node (lf 3449251) (lf 1099008059235991564) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3195205) (lf 936842191719497770) (lf 1597587)) (node (lf 130303739125925) (lf 92367030124568) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 12214829110) (lf 7181279307) (lf 7181279307)) (node (lf 62129454227529) (lf 738665108095467528) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797121270128132100) (lf 3277173) (lf 7674674287159932289060) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 113257214492696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223437) (lf 864791192066850870) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 7674674271766769500168) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579275) (lf 837761894164414504) (lf 8707718980185845383210) (lf 10671579275)) (node (lf 35738356244535) (lf 864777997927317534) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 927847084408291392) (lf 8120901657) (lf 8120901657)) (node (lf 17114816755) (lf 1071946878649925644) (lf 17114816755) (lf 17114816755))) (node (node (lf 127005875314855) (lf 107214866874426) (lf 8781713131959281877052) (lf 127005875314855)) (node (lf 55531042086981) (lf 8265096200508301541416) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 116009885581324) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 8707601871202370748430) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 1098979474886524984) (lf 11074183301)) (node (lf 1958031) (lf 12885426200) (lf 1958031) (lf 1958031)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 6936615357632695353352) (lf 1925227) (lf 1925227))) (node (node (lf 149538950201356) (lf 3473789) (lf 8707800041680603316260) (lf 149538950201356)) (node (lf 11511308769138242404392) (lf 139646433460248) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728707) (lf 100063880609846) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 7674728314962298044424) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 8707718984583891894322) (lf 1302559)) (node (lf 140200686117047) (lf 954849990474891294) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 8265096218100487585864) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 140749434142732) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727112224777) (lf 109964249923656) (lf 8707800059272789360708) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 123156845821996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 134151156957267) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 7231970431693979353102) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1044942876427747396) (lf 13356032135)) (node (lf 11289920815357227327522) (lf 1008906378532012056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1062970472298815690) (lf 13691125836) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930667) (lf 1044923083607834632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295408787) (lf 107214597963800) (lf 7010609516003201613862) (lf 14295408787)) (node (lf 34638576050203) (lf 774706004842872862) (lf 34638576050203) (lf 34638576050203)) (node (lf 974937) (lf 918836586081779770) (lf 974937) (lf 974937)) (node (lf 16443654372) (lf 747675606019325964) (lf 16443654372) (lf 16443654372))) (node (node (lf 123708011454623) (lf 13691805772) (lf 8781505964177399201848) (lf 123708011454623)) (node (lf 35738356260921) (lf 112161460944936) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820749) (lf 112158508449868) (lf 6241820749) (lf 6241820749)) (node (lf 141304291655872) (lf 1062953972912341004) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 12416524425) (lf 116561319755860) (lf 1153051262549065832) (lf 12416524425)) (node (lf 44535120437257) (lf 837764097012875308) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1044951123436044330) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 9003056021156922195982) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 1071946882005975076) (lf 1138821)) (node (lf 59926403964965) (lf 954849988058529816) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 94566322470956) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 1062965523690389572) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3285391) (lf 8781397866791225835556) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 109958679560216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434573) (lf 1015920) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 6936741458422261956616) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84628054252196339615170568) (lf 900806791724818462) (lf 6936804527508742930474) (lf 84628054252196339615170568)) (node (lf 68723570860077) (lf 7527109338470707314718) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023575) (lf 900825486107148352) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 129753110380556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412490009117514285188) (lf 918841538581725238) (lf 8707746011679214305340) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 9371810772940340330536) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348696) (lf 123153624793184) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178761) (lf 738678309348737038) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 140748898172970) (lf 1409359877)) (node (lf 15906349229) (lf 819749693805658136) (lf 15906349229) (lf 15906349229)) (node (lf 13893214411) (lf 112162668904506) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 846751500762972168) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593097067773902854) (lf 3408249) (lf 7231970443788607258660) (lf 9961593097067773902854)) (node (lf 9076653869361651826838) (lf 1008922871206674456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7583965257) (lf 900819988549009462) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 9002839845076273135624) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805797013) (lf 107213658914856) (lf 8560226092389193351210) (lf 10805797013)) (node (lf 69823350956087) (lf 7822320294045380313118) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 1008911877969543232) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 1044926379994693644) (lf 16846250171) (lf 16846250171))) (node (node (lf 15503515783) (lf 900827140743299136) (lf 1153055657642852412) (lf 15503515783)) (node (lf 117111747322053) (lf 92367299149864) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 129756532932620) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 7674593210272011567118) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3424597) (lf 936852087324147772) (lf 1105927)) (node (lf 16040419471) (lf 14227767320) (lf 16040419471) (lf 16040419471)) (node (lf 100344237589254090412032012) (lf 139650862661696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1152999579059339272) (lf 7449960491) (lf 7449960491))) (node (node (lf 1543675923) (lf 3408255) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 105565532897448) (lf 7600815249972386922526) (lf 105565532897448) (lf 105565532897448)) (node (lf 64327135043605) (lf 7600923351756606799930) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 8781587002582412951560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777367054) (lf 12482723875) (lf 8707800049377184710706) (lf 10551960982613777367054)) (node (lf 12819325111) (lf 86869472575518) (lf 12819325111) (lf 12819325111)) (node (lf 1826971) (lf 1008916275210747976) (lf 1826971) (lf 1826971)) (node (lf 141304358985919) (lf 1062950674377408524) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10920940896786378424328) (lf 1144024269602144328) (lf 1153051260133146692) (lf 10920940896786378424328)) (node (lf 6912860231) (lf 139649520484396) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 950362886474530852) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 8781496933888400261134) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677795333) (lf 3539297) (lf 1062963872007028816) (lf 1677795333)) (node (lf 133603213631667) (lf 864793387331960856) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465414) (lf 116562057658446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 6125057697579801018376) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080579607) (lf 109964249595928) (lf 8707709970787567370278) (lf 2080579607)) (node (lf 103916399648939) (lf 100066161770526) (lf 103916399648939) (lf 103916399648939)) (node (lf 679959) (lf 927843785336537146) (lf 679959) (lf 679959)) (node (lf 16443539668) (lf 936826793187459084) (lf 16443539668) (lf 16443539668))) (node (node (lf 319523) (lf 14228676692) (lf 8560226100085774745656) (lf 319523)) (node (lf 175926223028284) (lf 11275206696) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305037) (lf 1008919574282502222) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1062957271447273484) (lf 3162371) (lf 3162371))) (node (node (lf 8560118005452542083208) (lf 123158389522528) (lf 1153055660864077932) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 900814491796176940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 140751649718314) (lf 15638241445) (lf 15638241445)) (node (lf 3309867) (lf 765699907515662356) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1044926383753330726) (lf 1138823)) (node (lf 33538124849165) (lf 1144001175226662936) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 105565330604086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1071972723750453328) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3441009) (lf 7010528450110397169700) (lf 13624500363)) (node (lf 101717107957927) (lf 927853678659469336) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436465225) (lf 17046683772) (lf 5436465225) (lf 5436465225)) (node (lf 69826438324303) (lf 6789203534629336137736) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080595987) (lf 1008913529518686238) (lf 7231970447087142141994) (lf 2080595987)) (node (lf 1423205656064114732) (lf 837756400163045406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 5973385289) (lf 7600977398250670227520) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 765702099425329164) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10846928731713944436742) (lf 100063611740214) (lf 8560226102284798001212) (lf 10846928731713944436742)) (node (lf 581699) (lf 900812292772921384) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 116009215262728) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178765) (lf 936836692953399310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 936846589766008882) (lf 2483134469)) (node (lf 1564843) (lf 927836086473162776) (lf 1564843) (lf 1564843)) (node (lf 13893197963) (lf 12483166266) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 1062924286097981448) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892706439) (lf 3506553) (lf 8781496945983028166692) (lf 13892706439)) (node (lf 35737953558553) (lf 1144030862041055256) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085573321) (lf 918834387863830582) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171752) (lf 7674692286165279014920) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14832378005) (lf 11544059948) (lf 1153051258388316202) (lf 14832378005)) (node (lf 69823216705567) (lf 7600977379558972555294) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 105561438748736) (lf 679963) (lf 679963)) (node (lf 14020088513050675347516) (lf 855777391849848844) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338833174565) (lf 107215269527616) (lf 8707800055974254477374) (lf 31338833174565)) (node (lf 117111478853765) (lf 1144006672785571880) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 950352989393338382) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 7674647253467540111374) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 140750106132540) (lf 4765048839)) (node (lf 1417385) (lf 1015832) (lf 1417385) (lf 1417385)) (node (lf 130305886871749) (lf 123158724870216) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 738678308946083848) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3539327) (lf 1153055656032239652) (lf 12013707411)) (node (lf 12886417576) (lf 9371702681051725103134) (lf 12886417576) (lf 12886417576)) (node (lf 119311307415701) (lf 864793391358541882) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415253) (lf 8781695088973470040072) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 105014166282383) (lf 12886237248) (lf 7231970454783723536440) (lf 105014166282383)) (node (lf 17114325179) (lf 1144001175227432990) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 1144024264971616328) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 882808885621522444) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15637749927) (lf 1008918479804039244) (lf 8781695128555888640080) (lf 15637749927)) (node (lf 13490512007) (lf 819749698234925100) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 950352991003951142) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 1153025967741452302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1062977066146562152) (lf 4899282953)) (node (lf 1089971177395601554) (lf 1008908577555300376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644899552838074382) (lf 13825441870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 7674584199774221926408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691241495) (lf 13087146008) (lf 7674701309857208188966) (lf 3691241495)) (node (lf 105015911276715) (lf 112160789856286) (lf 105015911276715) (lf 105015911276715)) (node (lf 974871) (lf 8265096210403906191418) (lf 974871) (lf 974871)) (node (lf 8121147495) (lf 140747017928716) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368227) (lf 917539) (lf 1153049060304551992) (lf 1368227)) (node (lf 12953575609) (lf 7084369471799921393704) (lf 12953575609) (lf 12953575609)) (node (lf 1810637) (lf 113258020077646) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 1071971067906097164) (lf 3227907) (lf 3227907))) (node (node (lf 10994736873683535806474) (lf 139651063988336) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 918828889500385324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 950373883201585212) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 8560136008302017871892) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 747687708834709540) (lf 548869)) (node (lf 15772000427) (lf 774706000279355416) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 927836089560449068) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 936853181668393022) (lf 7449944167) (lf 7449944167))) (node (node (lf 92368171745412) (lf 3342697) (lf 1099009161700474990) (lf 92368171745412)) (node (lf 31339772796967) (lf 927847081589604376) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191291231262545068174) (lf 14228095060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307833233580) (lf 6936723444023752441864) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282159239) (lf 10603487262) (lf 1153035864956862502) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 10604183582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023641) (lf 1144016568390123578) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 93469226123276) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348923201055662114) (lf 1597560) (lf 7231979464182001549372) (lf 10773348923201055662114)) (node (lf 106115557171361) (lf 7822257249148155150376) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843423) (lf 9371954912317672259668) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1099005860212703244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3522881) (lf 846770199171924010) (lf 1335435)) (node (lf 11611234469) (lf 918826688060915736) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 123157516910646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642343) (lf 140752455336016) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3020005381) (lf 3178869) (lf 1153014974101405732) (lf 3020005381)) (node (lf 105015642841239) (lf 1144026463994478616) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843418185) (lf 837769594302578742) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 6936804508817045258248) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 1144021518340046878) (lf 1153024870108856362) (lf 1269899)) (node (lf 12953559213) (lf 7600923336363444011038) (lf 12953559213) (lf 12953559213)) (node (lf 6510288921) (lf 7822347334334842257472) (lf 6510288921) (lf 6510288921)) (node (lf 8389615675) (lf 936838887815544844) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282306727) (lf 900827140340645946) (lf 8781695117560772362300) (lf 12282306727)) (node (lf 1613893) (lf 927833890268758056) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 936823495659749384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375377) (lf 140748226936846) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 936849888300892216) (lf 10000343173)) (node (lf 1958055) (lf 1144008871808172056) (lf 1958055) (lf 1958055)) (node (lf 59928551710733) (lf 112163071557696) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 6124958618387998687240) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940873) (lf 3391869) (lf 7674728330355460833316) (lf 5435940873)) (node (lf 66524816023593) (lf 8322416664) (lf 66524816023593) (lf 66524816023593)) (node (lf 123159329734856) (lf 1008906380142968886) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 1153024867827154952) (lf 7986913395) (lf 7986913395))) (node (node (lf 120958896832666) (lf 954870334929666092) (lf 8707709977384637136946) (lf 120958896832666)) (node (lf 140200686117051) (lf 927828392710619166) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827037) (lf 918844282663174216) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 140748897206284) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241161) (lf 927851487487967304) (lf 1153052359242137662) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 112161729380396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 116012436684880) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 9002839848374808018958) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1098982773421408318) (lf 10134610055)) (node (lf 1466419) (lf 918834384642424856) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 113263388508236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 855771899257929736) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243006692703223812) (lf 107213926793240) (lf 7674674288259443916838) (lf 1243006692703223812)) (node (lf 33539064422427) (lf 7527046288075924013086) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003002018649834406036) (lf 900822188377571386) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724918087124272316500) (lf 1153055654153191432) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8191210140077751713934) (lf 13423370312) (lf 7674701319752812838968) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 102265856147496) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 9371873843126332932172) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 140750105313292) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 101716168319113) (lf 1008919577168183374) (lf 1153052360450097232) (lf 101716168319113)) (node (lf 57729259987013) (lf 7527109346167288709164) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 950363986388828202) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 9002947934765865107470) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 936838893184614436) (lf 548883)) (node (lf 1417261) (lf 900806791724777496) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 94566053969964) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1071972722542493758) (lf 6912794663) (lf 6912794663))) (node (node (lf 109962438189188) (lf 3342701) (lf 6936723459416915230756) (lf 109962438189188)) (node (lf 34638307680295) (lf 918844280247222296) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712209) (lf 15033401440) (lf 1712209) (lf 1712209)) (node (lf 130307430383788) (lf 8781397851398063046664) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10330428896601853558792) (lf 878301993499017246) (lf 1153051258119880742) (lf 10330428896601853558792)) (node (lf 1548349) (lf 819742001921966110) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 7527172407557188288576) (lf 1728663) (lf 1728663)) (node (lf 66528440295481) (lf 107762877497356) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 95119098552453) (lf 17047249022) (lf 1153025970828460092) (lf 95119098552453)) (node (lf 141300197728417) (lf 9371783751342576058408) (lf 141300197728417) (lf 141300197728417)) (node (lf 1843297) (lf 1144030862041350228) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 140753326931980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1044928582776586282) (lf 7158066364012550996100)) (node (lf 130304812884139) (lf 92367298560024) (lf 130304812884139) (lf 130304812884139)) (node (lf 5167996939) (lf 139650191573046) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642313) (lf 747672307484426248) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3309941) (lf 8560118002699601379364) (lf 1171471)) (node (lf 9076653869361651925158) (lf 113257751363608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7583965261) (lf 864791192335286326) (lf 7583965261) (lf 7583965261)) (node (lf 17114718415) (lf 8560117987306438590472) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550660251) (lf 900827139132686376) (lf 1153025969620500522) (lf 12550660251)) (node (lf 35738356244511) (lf 864777998195752990) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 927847084676726848) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 140748494503948) (lf 17114816747) (lf 17114816747))) (node (node (lf 127004935774343) (lf 107214866939962) (lf 9003074060844199149628) (lf 127004935774343)) (node (lf 97926681079912863791333380) (lf 954855487496159272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 116011093688332) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 1153011674090078222) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 140749837697080) (lf 13221666949)) (node (lf 16040419495) (lf 13422362648) (lf 16040419495) (lf 16040419495)) (node (lf 51132458639373) (lf 12885819456) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 7010402333927667777544) (lf 7449976939) (lf 7449976939))) (node (node (lf 149538950201352) (lf 3506557) (lf 8781587017975575740452) (lf 149538950201352)) (node (lf 11511308765289750265880) (lf 92369580261406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990867) (lf 1144014369366933558) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 1153029265873731592) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 1144021519279570988) (lf 1153025970157371442) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 954849990743326750) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 954873079682203720) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 846777889042399244) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999369) (lf 109964249989192) (lf 1153035866970128452) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 11543642156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 134154579869812) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 7674692289463813898254) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 1062957274937262148) (lf 7305658333200028598407)) (node (lf 11289920813158002606098) (lf 100063074762776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1062970472097464516) (lf 13691191372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930661) (lf 1062937482117349384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14295408773) (lf 102258473984024) (lf 7231970444888118886438) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 774706005379743774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 729111) (lf 918836586618650682) (lf 729111) (lf 729111)) (node (lf 16443654356) (lf 765690004797243404) (lf 16443654356) (lf 16443654356))) (node (node (lf 15101075617) (lf 13825064995) (lf 1153025970560024632) (lf 15101075617)) (node (lf 1441187619047702584) (lf 113260972589096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 1144026463994773580) (lf 8389369941) (lf 8389369941)) (node (lf 141304291655872) (lf 1071961172301299724) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 15637881001) (lf 116561319788628) (lf 9003083092232709718120) (lf 15637881001)) (node (lf 57730333745221) (lf 9371783753541599313964) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1062965521945559082) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 1153049057485979662) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 140748495519780) (lf 1204357)) (node (lf 33538124898317) (lf 1008893184392282136) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311039013001) (lf 1144008871808794668) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 140751649931332) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3342703) (lf 1153012775078117412) (lf 11476787339)) (node (lf 93696104703966975552176150) (lf 109959216431128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5436465229) (lf 17046683760) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574823) (lf 7674611221371986198536) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330573028832560988168) (lf 900827138461597726) (lf 7674674290458467172394) (lf 10330573028832560988168)) (node (lf 68723839311917) (lf 7600896314765679738910) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076798002143725928598) (lf 900825486644019264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466164280) (lf 130852622024716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026913085091496068) (lf 954870335600754742) (lf 8781532987974186729532) (lf 1026913085091496068)) (node (lf 17248559265) (lf 7527172394363048755240) (lf 17248559265) (lf 17248559265)) (node (lf 1585320401457348688) (lf 1144037459111116896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 828750301896310798) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 828760198708920370) (lf 2483101701)) (node (lf 130304812884133) (lf 837764092583575576) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 113262180548666) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 855758700151930888) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10671480971) (lf 3424633) (lf 7674692301558441803812) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 116555749425176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584096337) (lf 900819989085880374) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 1153022668803866632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684894363) (lf 107213658980392) (lf 8707800044979138199594) (lf 12684894363)) (node (lf 69823350956063) (lf 900806794946347038) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 105561170247744) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 140748628738060) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 127005875298439) (lf 918841539252813888) (lf 7674728344649111994430) (lf 127005875298439)) (node (lf 125907840344261) (lf 1144006672785473576) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 17181597708) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 6936741461720796839950) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1044938478381236284) (lf 1006706695)) (node (lf 16040386703) (lf 15033171992) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114947084) (lf 112163608428616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 6789068426640514777096) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3441023) (lf 1153049058962374692) (lf 3422724115)) (node (lf 12886417590) (lf 756691606333358110) (lf 12886417590) (lf 12886417590)) (node (lf 102762974726248130400632900) (lf 7822284280641524072506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 9002947931467330224136) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615247) (lf 12483584058) (lf 1153035865762168882) (lf 88521357615247)) (node (lf 105015911309471) (lf 86869741010974) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 109959485194312) (lf 1728715) (lf 1728715)) (node (lf 141304358953151) (lf 1098979471933243404) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11342766245) (lf 927853686511222860) (lf 1153052359644790852) (lf 11342766245)) (node (lf 5302181895) (lf 6863008545114027376684) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 950373881590972452) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1153024868229808142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899020805) (lf 3162467) (lf 1071971071261786192) (lf 4899020805)) (node (lf 133602945163411) (lf 900822184887795736) (lf 133602945163411) (lf 133602945163411)) (node (lf 100948774286038799349235726) (lf 123159127523406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 6789140484234552836104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1677910023) (lf 112163272884248) (lf 8781496947082539794470) (lf 1677910023)) (node (lf 138001394393267) (lf 102265185058846) (lf 138001394393267) (lf 138001394393267)) (node (lf 778263) (lf 927843785873408058) (lf 778263) (lf 778263)) (node (lf 2023543) (lf 1044913185854963724) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 15033172003) (lf 8707800052675719594040) (lf 352291)) (node (lf 175926223028280) (lf 11275272232) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 1008919574550937678) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 140750642249740) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 123158389555296) (lf 1153055660998295662) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 9371846803936382615596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 140752455024682) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 936836693356052500) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1062940782262845478) (lf 1204359)) (node (lf 59927477723173) (lf 11274616856) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 109963377180726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 1098994321514725456) (lf 16577781927) (lf 16577781927))) (node (node (lf 909820593553129611) (lf 3457393) (lf 7674611236765148987428) (lf 909820593553129611)) (node (lf 101717107957911) (lf 1008918473160097816) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192783) (lf 7084387493895012302902) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 6936777487219280986120) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080595979) (lf 107212987826206) (lf 7674692304856976687146) (lf 2080595979)) (node (lf 1423205656265465900) (lf 837756400431480862) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 8120901717) (lf 918839884616663104) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 828752495148040204) (lf 2056315) (lf 2056315))) (node (node (lf 10847144912192706764834) (lf 107214598504502) (lf 8707800054874742849596) (lf 10847144912192706764834)) (node (lf 614467) (lf 7600977385056530694184) (lf 614467) (lf 614467)) (node (lf 123709622460577) (lf 950352988990685192) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 1044923084010487822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 1062947379332612146) (lf 4630618117)) (node (lf 1400975) (lf 954857684640038936) (lf 1400975) (lf 1400975)) (node (lf 8634004080183119200394) (lf 12483231802) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 1071931485486940168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892837519) (lf 3539321) (lf 9002857874867945439268) (lf 13892837519)) (node (lf 66524816023607) (lf 123153356161048) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085556937) (lf 8265069186607118663734) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171728) (lf 8560136001704948105224) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14832607393) (lf 11543273516) (lf 1153052357899960362) (lf 14832607393)) (node (lf 69823216672799) (lf 918821193455861790) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007691) (lf 1144019866925072448) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675216444) (lf 936842186350477324) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 22542605918217) (lf 107215269593152) (lf 8781587032269226901566) (lf 22542605918217)) (node (lf 125907571875973) (lf 100067101294636) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 140751649488910) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 1153019370671587342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 936853186835775550) (lf 9597689991)) (node (lf 1581229) (lf 17046683672) (lf 1581229) (lf 1581229)) (node (lf 121510062301381) (lf 13422690376) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 747685508200841224) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 107212987154456) (lf 6936741474914936373286) (lf 12013723795)) (node (lf 1531963) (lf 94568603549726) (lf 1531963) (lf 1531963)) (node (lf 134704738771093) (lf 9371810782835944980538) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867109) (lf 9003056017858387312648) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8191075032088930599054) (lf 12885450816) (lf 7674692312553558081592) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 94569274638376) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 8265069198701746569292) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 936852081955274764) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402121) (lf 112163273179212) (lf 1153049061915164752) (lf 128104447402121)) (node (lf 15503843527) (lf 819749698503360556) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 950373881725190182) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1153029266276384782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 140753058922600) (lf 40134926082057)) (node (lf 1089973376418857106) (lf 102262098051096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405666967755) (lf 139651802185806) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824868412175078228012) (lf 8560027915313891016712) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671546515) (lf 13087211544) (lf 1153025969352065062) (lf 10671546515)) (node (lf 102816351084699) (lf 113260301500446) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 954865383100809274) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 87970862497804) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400995) (lf 1335408) (lf 9003074058645175894072) (lf 1400995)) (node (lf 106115691389089) (lf 819747499480105000) (lf 106115691389089) (lf 106115691389089)) (node (lf 794719) (lf 113258020143182) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 1098992666072973324) (lf 3252619) (lf 3252619))) (node (node (lf 90068884532266470469812234) (lf 13087244408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 918828890037256236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 140750105501756) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 8707709960891962720276) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 765702107344224292) (lf 90119)) (node (lf 12550758539) (lf 10603446296) (lf 12550758539) (lf 12550758539)) (node (lf 114912455614601) (lf 8265096202707324796972) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 950373883335802942) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3178861) (lf 140753864228980) (lf 109960357789828)) (node (lf 34638441930791) (lf 1008911876090232856) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125297806) (lf 139652204838996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 7674593206973476683784) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 819742003734659206) (lf 10940039198) (lf 8707908129171172032550) (lf 819742003734659206)) (node (lf 9224227824150619963546) (lf 10604216350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777815) (lf 102262903865402) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 101165807632396) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 1335420) (lf 7674701321951836094524) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 8264979106917989695528) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827023) (lf 116556554960980) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 140753058463756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3547567) (lf 855777398426681386) (lf 1597579)) (node (lf 12684992683) (lf 927833887449874456) (lf 12684992683) (lf 12684992683)) (node (lf 1663051) (lf 12214730806) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 639585914816921608) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5167489029) (lf 3195253) (lf 6936777502612443775012) (lf 5167489029)) (node (lf 100617327796375) (lf 954876376337989656) (lf 100617327796375) (lf 100617327796375)) (node (lf 5436448841) (lf 837769594571014198) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 7010591485112017682440) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1532059) (lf 878301994170105896) (lf 7674701312056231444522) (lf 1532059)) (node (lf 105565801365676) (lf 7822284265248361283614) (lf 105565801365676) (lf 105565801365676)) (node (lf 8120901705) (lf 8265069192104676802624) (lf 8120901705) (lf 8120901705)) (node (lf 8523833459) (lf 1044925280483049484) (lf 8523833459) (lf 8523833459))) (node (node (lf 11342766215) (lf 918841538850160698) (lf 9003056046445689634876) (lf 11342766215)) (node (lf 46734412161093) (lf 927833890537193512) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 1004417075240370184) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408145) (lf 6936714440123032567822) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 1044936279357980728) (lf 11074084997)) (node (lf 1564815) (lf 12214255640) (lf 1564815) (lf 1564815)) (node (lf 59928820162629) (lf 113262583201856) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541313192) (lf 6272532570977943535624) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5435924489) (lf 3416479) (lf 1153029267752779812) (lf 5435924489)) (node (lf 66524816023577) (lf 8322482200) (lf 66524816023577) (lf 66524816023577)) (node (lf 696403) (lf 1008906380411404342) (lf 696403) (lf 696403)) (node (lf 8255348851) (lf 7674701293364533772296) (lf 8255348851) (lf 8255348851))) (node (node (lf 120958896783508) (lf 107213927350316) (lf 1153024870645727282) (lf 120958896783508)) (node (lf 12953575607) (lf 927828392979054622) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 918844283200045128) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 936846584397053964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31338833158153) (lf 954873085252239432) (lf 1153055657777070142) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 113261241024556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 122609506451536) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 1153022669206519822) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 140750240350270) (lf 13355835527)) (node (lf 63225878437907) (lf 927841584031383576) (lf 63225878437907) (lf 63225878437907)) (node (lf 990906280989769924) (lf 116561923440716) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224444023324234301610) (lf 882793497022201864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678052057092) (lf 1335320) (lf 8560118003799113007142) (lf 1243039678052057092)) (node (lf 67624059232299) (lf 7600833264370896437278) (lf 67624059232299) (lf 67624059232299)) (node (lf 9003002017000365523092) (lf 9371846811632964010042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936103172250566740) (lf 87970459795468) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12953329823) (lf 13690830883) (lf 8560145035292481929272) (lf 12953329823)) (node (lf 9371810785588751548574) (lf 105564391079976) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 1008918474234003532) (lf 6510321741) (lf 6510321741)) (node (lf 17249059040) (lf 936853181466918924) (lf 17249059040) (lf 17249059040))) (node (node (lf 128105521160357) (lf 1008922877850550356) (lf 1153055658985029712) (lf 128105521160357)) (node (lf 44535120453641) (lf 837764096207568940) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 950367284923760682) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 1153035863346249742) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1044925284241702948) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 918821190502694936) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906181) (lf 94566322405420) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 140751649882174) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3162479) (lf 7674593222366639472676) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 927851479636181016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535523156041) (lf 139653010145376) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1153012773199069192) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 864777994168983582) (lf 8707664936990316838954) (lf 10330573011789929414664)) (node (lf 35738222026797) (lf 7084387480700872769566) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 7600959383852160712768) (lf 2023623) (lf 2023623)) (node (lf 66528306077785) (lf 114359947362316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 774711505958748292) (lf 878304194132918326) (lf 7674728343549600366652) (lf 774711505958748292)) (node (lf 12953526433) (lf 7379562412976084877352) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738600517712) (lf 1144030862041382996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 140753461166092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1062942981286101034) (lf 1089541)) (node (lf 12684992677) (lf 1144006672784883736) (lf 12684992677) (lf 12684992677)) (node (lf 7181295691) (lf 105565599039546) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642281) (lf 765686706262343688) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2080497671) (lf 3252619) (lf 1153022670682914852) (lf 2080497671)) (node (lf 9076653869361651925142) (lf 113258019799064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62128917192777) (lf 9371810780636921724982) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 8707691939896383438856) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627475) (lf 918841537642201128) (lf 7674728333653995716650) (lf 12550627475)) (node (lf 69823350956091) (lf 9371810767442782191646) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 9371873836529263165504) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 846767993437601804) (lf 17114816699) (lf 17114816699))) (node (node (lf 12282290311) (lf 102265521143866) (lf 1153051259596275772) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 954855488301465640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 116011630624780) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 6936723447322287325198) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 855787294031331388) (lf 13221798021)) (node (lf 12819193999) (lf 13690830872) (lf 12819193999) (lf 12819193999)) (node (lf 59928551661581) (lf 12885884992) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 7231763262812585050120) (lf 7315742763) (lf 7315742763))) (node (node (lf 149538950184968) (lf 3359103) (lf 1153035864822644772) (lf 149538950184968)) (node (lf 106115288719529) (lf 7084306415907579953182) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728659) (lf 1144014369366966326) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 8560226073697495678984) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 12215148598) (lf 1153029268692303922) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 9371900839435329765406) (lf 17114341567) (lf 17114341567)) (node (lf 1827019) (lf 954873080487510088) (lf 1827019) (lf 1827019)) (node (lf 141304358985975) (lf 855785088431357964) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10920724715757726105608) (lf 109964250021960) (lf 1153049061109858372) (lf 10920724715757726105608)) (node (lf 1630279) (lf 11543707692) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 17181179987) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 8560136005003482988558) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3490145) (lf 140750643003460) (lf 1122313)) (node (lf 11289920815357025861650) (lf 100063880069144) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1062970472298815684) (lf 13691224140) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722662957) (lf 1098966279136378888) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 116558232961156) (lf 102259078152216) (lf 7674692302657953431590) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 774706005648179230) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 680007) (lf 918836586887086138) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 846754799297871884) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 123158188531870) (lf 13826023502) (lf 7674728341350577111096) (lf 123158188531870)) (node (lf 1441187619047702584) (lf 116559507521576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 954876378753957966) (lf 8389369933) (lf 8389369933)) (node (lf 141304291655872) (lf 140750239547404) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 15637749897) (lf 1144030866671910996) (lf 1153055660595642472) (lf 15637749897)) (node (lf 57729259970569) (lf 900814490990870572) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1071972721200316458) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 1153051256509267982) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 765703206855852070) (lf 1335429)) (node (lf 59927477723179) (lf 86869471903768) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 1144008871808827436) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1044951125986181200) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3375473) (lf 6789167521225479897124) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 109959484866584) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412361) (lf 1015928) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856897103) (lf 8560054936911655288840) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10330573028832560971784) (lf 918841536971112478) (lf 1153022671085568042) (lf 10330573028832560971784)) (node (lf 1423172670715281452) (lf 7822257243650597011486) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777753) (lf 900825486912454720) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 134151156957196) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026915284114751620) (lf 1008913531129298998) (lf 9002893916859104002108) (lf 1026915284114751620)) (node (lf 9445602264933595545760) (lf 7822320299542938452008) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 139646433460336) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 846764700405825550) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 846774597218435122) (lf 4630585349)) (node (lf 1062952877763674276) (lf 900814488306286616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 116560715481146) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 882780298318807048) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706443) (lf 3449251) (lf 8560136017098110894116) (lf 13892706443)) (node (lf 1515577) (lf 116556286296088) (lf 1515577) (lf 1515577)) (node (lf 114912858317001) (lf 900819989354315830) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 7010609499510527197192) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684845205) (lf 107213659013160) (lf 1153035865225297962) (lf 12684845205)) (node (lf 34638576148511) (lf 900806795214782494) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 105561438683200) (lf 761883) (lf 761883)) (node (lf 68727329366077) (lf 828755793682972684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 1153029269497610302) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 92367299215400) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 17181696012) (lf 876611) (lf 876611)) (node (lf 3293461) (lf 7674611224670521081870) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 1062952876890751036) (lf 2617319431)) (node (lf 16040583311) (lf 917528) (lf 16040583311) (lf 16040583311)) (node (lf 114912724082885) (lf 113263120072776) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 6936642379230459625480) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3473791) (lf 8781713118765142343716) (lf 10134659219)) (node (lf 12416630952) (lf 756691606870229022) (lf 12416630952) (lf 12416630952)) (node (lf 102762089264516544363790356) (lf 864793390553235514) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867123) (lf 1153035862943596552) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88521357582479) (lf 13087752250) (lf 1153051258925187122) (lf 88521357582479)) (node (lf 140200551866551) (lf 1144001175227334686) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 109959485259848) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 140749836845068) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416524455) (lf 954875284275494988) (lf 1153055658179723332) (lf 12416524455)) (node (lf 13893181639) (lf 7600878308063751618604) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1004417077119418404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 7674701296663068655630) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751668233) (lf 3195235) (lf 1098992669026058320) (lf 2751668233)) (node (lf 837769598262853778) (lf 918836583665713176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929465358) (lf 13825343566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429613) (lf 6936714436824497684488) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3691192343) (lf 116561319460888) (lf 9002857875967457067046) (lf 3691192343)) (node (lf 103916399583387) (lf 105563719991326) (lf 103916399583387) (lf 103916399583387)) (node (lf 974919) (lf 927843786141843514) (lf 974919) (lf 974919)) (node (lf 8121147507) (lf 1062927584632881164) (lf 8121147507) (lf 8121147507))) (node (node (lf 417827) (lf 15033720928) (lf 9002947957855609290808) (lf 417827)) (node (lf 175926223011896) (lf 11275305000) (lf 175926223011896) (lf 175926223011896)) (node (lf 14832804045) (lf 9371954909019137376334) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1044949469739221004) (lf 3195139) (lf 3195139))) (node (node (lf 10994520700901422022666) (lf 13087211632) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754491495030974873608) (lf 7600977387255553949740) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676933) (lf 140751649783858) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 1062937482922655764) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 140748629737510) (lf 1335431)) (node (lf 59926403915789) (lf 819747494782369816) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 112162400469046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 140751447679056) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020005387) (lf 3482023) (lf 8560054952304818077732) (lf 3020005387)) (node (lf 135802102669491) (lf 112157702848536) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510223439) (lf 7379535399074901999670) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573222) (lf 7674647250169005228040) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3959676955) (lf 107212987891742) (lf 8560136020396645777450) (lf 3959676955)) (node (lf 106115557187757) (lf 9371783745845017919518) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973385241) (lf 918839885153534016) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 846766893925957644) (lf 8523849851) (lf 8523849851))) (node (node (lf 10847144904496058220550) (lf 107214598537270) (lf 8781587031169715273788) (lf 10847144904496058220550)) (node (lf 1614019) (lf 918826690477129768) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 1004403881100640264) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293453) (lf 1062937482520002574) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 140749435043890) (lf 2483200005)) (node (lf 1958059) (lf 1008900880973791256) (lf 1958059) (lf 1958059)) (node (lf 1679437) (lf 12483264570) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 140746615259144) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 927828394254614662) (lf 3187075) (lf 1153024869706203172) (lf 927828394254614662)) (node (lf 31339772715033) (lf 123153624596504) (lf 31339772715033) (lf 31339772715033)) (node (lf 114912791199944) (lf 927841586313281590) (lf 114912791199944) (lf 114912791199944)) (node (lf 1657386792662138960) (lf 8707709954294892953608) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 103364831690900) (lf 13087637548) (lf 1153055656434892842) (lf 103364831690900)) (node (lf 11732696719620923932726) (lf 918821193724297246) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 614427) (lf 1144019866925105216) (lf 614427) (lf 614427)) (node (lf 14020088513050138345532) (lf 1044928579017981964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241189) (lf 107215269625920) (lf 1153035866567475262) (lf 57727112241189)) (node (lf 125908377247941) (lf 102266124582956) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 950352989795991572) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 6936804512115580141582) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1044939577892864062) (lf 10134560903)) (node (lf 1581225) (lf 837769590141796376) (lf 1581225) (lf 1581225)) (node (lf 130306155323589) (lf 13422755912) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 765699906710355976) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 92369915805720) (lf 1153014974235623462) (lf 1220629)) (node (lf 34638710399027) (lf 6715389548831227346974) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704470204565) (lf 7527172404258653405242) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 1153049057083326472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104918) (lf 13087801408) (lf 8560136028093227171896) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 7084324435803647606824) (lf 12819292319) (lf 12819292319)) (node (lf 2056347) (lf 927853680941187148) (lf 2056347) (lf 2056347)) (node (lf 9445881521099197104318) (lf 1044938474622779404) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416524453) (lf 112163273244748) (lf 8781713142954398154832) (lf 12416524453)) (node (lf 13893165191) (lf 9371765739143089799212) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 950357389318963242) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 8560226076996030562318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 1071986464424575084) (lf 79791760605869319544422404)) (node (lf 8929061901273685835922) (lf 102262634922008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 123159530176596) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 8781388844198808289288) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159251) (lf 10939760664) (lf 8560226090190170095654) (lf 12282159251)) (node (lf 138001260109995) (lf 116558836432926) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 954865383906115642) (lf 1777875) (lf 1777875)) (node (lf 8523800679) (lf 1044916484389896204) (lf 8523800679) (lf 8523800679))) (node (node (lf 1466531) (lf 1597552) (lf 1153051259327840312) (lf 1466531)) (node (lf 12953575585) (lf 7084387486198430908456) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 1144027563506499662) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 140751447654412) (lf 3260675) (lf 3260675))) (node (node (lf 10994736881380117200906) (lf 139651063988344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614661) (lf 918828890305691692) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 140751649865788) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 1153024868632461332) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p38444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e4342864b0cb63a541238e51012649ac3ef87790fda07fc18981fa81cb49c49418eab0386181c38885dd25423a7c14082871d8e0a249458e59063a18e41f188a70dce22943ba87dd01c90a260bc926c81cb49c49418eab0e2217749458e590386181c18e863907c6229c37388ad0f0a1edc4558781105e22a43be88130c6a0a2c144828725423a7c36a8da51b42368c07292b11d960e6402083ed07ca0ec427e885910b61e443c588671092235495586c7179219d476852b1873e013c2ff83c88d8f223c43a86070bba05cc6d285f90d0e192c32a865b0b723b4c74a86c724d61d1c350842908e94aae27385630ae216446c940e5a516396421f80e51d960e6402083b081cb49c49418eab050e3b1c9458e5902f2368c1cf804f0bfe0f2c2bb84e50a5a4aac76880e5255f173434252ab8d623b5c76992a787021d5c3b748a789a2134c765865f873e013c2ff83ca863b49c49418eab0e2217749458e5902f222043bc88a70dce134c765804f0cbd0c6611d8e9481cb3aec1408e3901ca0c6418e82dd042a09fc74a80230cb6082a072c0391d56070c303817305760394004819e8f673a1c0b9928b1cb249c49418eab254e06e40f18ecf0bba1c4430387b309a2134c765839f009e17fc1e583e30c724aa443f47b39d0e4a9c0f18ecf0c0e49c49418eab0e2217740dc86d5251639646d192ab1d960e7c02785ff0f6618e41f183cb079215dc272852d1dae39a41ca87708f6705cc43f88810eea1de43ee87b3084a000400480e6a5574a2c72c8041254e078c767860724e24a0c7558711037205cc95483990bba20a443f88a5076218d495886e6a54f4a2c72c927125063aac93f8ecb0732179c02084d3254e3b3c388860703864aac37392af0fba1dd4414887f076218d4958c43f0ce21a2476852af9d56070c30392ad82e60672955c1c30c0e05cc45292a98eea1f740ce52a7a4e24a960bc85f303214a8e45f87eaa54305cc9458e5924e24a0c75580d50d920a1413687f90eea20a445292a124fe3b2c1cc85e70082134c37283af0e220f8c3238ecea54349c49418eab050a05cc364928b1cb2035413687fb0ef21f7c0dc81e31d9e181c0ce528ba4e205e4025928b1da217e40cb529f8fbe4a7646087faa51738e4334804b24e24a0c0bc81970be617fc2fe8ecb08d2113c76a8eab1d9e1c44636446f9d96113c5e2846988de1524234527182f208c411782251da23aec71c8e95251649c476585ff04b6065294dd233028d4a6633e92978156222c3cfc8650f3d4a5629792938af21392948c039073e02440ba82e301aa07f43f587750f361ec405580e7087e13441e6528f8f3a4a36457882ca4e338e401e82311da2113c2f18399045e3aec1128e95251602443278175041a05e412d81950b7e17f476a87370cfa221c44487750efa1fac41681fd07620b7417184d31d3e49c472c528b8122193c0ba820d02f20054017804f00963b2c72c83990bc6113c055879b0f3a1dd43be87eb105a07f41d882dd05c6134c74f8ed525131b3413e528383be05e493f8ecb25060644942c04b1cb238e40178015073205e42df85d90be617e42fe8ecf1da23b5422784d3076220a441687750efa1f7443a879d250a3a54943c091043202aa942c23f047a08e47698e511d0e1934302805902e616e40d186c9050209ec74f528383be4a060bc818ea4ff05e402785ff032549f645787d4a4f7199404d820aa4f31b34179827ca4ef0bcc75d52758bfa49ce366827d002a065a938c0db04f949be3be88790b7149b6178827704f200542df81968d1b15c429685a48d131a242de868ca4d705d402c819ea4d31e94931c8d10f8935e62ae846696a72d4c0588d789a931b343774d41a4c635046a284951a91350625684a11a81499e8bc91a106d646fa932c17f0246049c13e52638966129c24d8d5ea3eb47d48f75261894a18b48ec525f94b2497603c8c5e9763015c303819e96c32d843188bf0975b2ecc5d886df175947d68f986b123e9496e31f81e30bda08da92cc12524af026c2b052558df21c64929c37524a322d445b881ea49f227c41b464995f22c143168b028c8f19242dd8646a49b1614264852d0a29492e00e8011249303bc0a052478b0a12e42198484a48b04840ae52438b0e4882844c17302e205d48445241881e100428a523f861248f639987310bad48ee0948165025704ac01644258c0e068220fc4250a06107a91cc39f09be17ec1e6523782f2197e2ff81968cbb197c32e8560a46b10e42b0865d091548ce0918125005948c6434922f918e2142916c12b013948ae4638868a45310ec245484d82f205ec0f9478d8f1a2132913c35906ca339a27ac4fb09ea1d1a912c58707ae10cc25b8484a447161425d922187ae122290fc3d70b0a12ec242521d8e5e1d7a90dc585097a15cc2d152198e5e1b4413e5217822a48563e288d10f710c0e3a387cd10e2236217bc2f70132082a180c3030abe0c02094c0fd02520592909c5ef0c7d4846096815ea41f26144c185d6a41b14ac1608716a4170cc490052098d6a1acc8d152078afa14642b28592a40b04840af520394b2313c15d8c28a40303ec0a751ff8afa12d42928596a3fb159c2be84ab23f714942c751f98096065a8fbc17505c207e2791c0db04f539e60b881869c6f39e401d80351c6d39e679180311cf1) (ReplayFast.packedGroup 6 0xa040728e7b02e211bc17e820d04523a5471c92df117e1df217ec46f25a23aec95480e51cf6368c6d392cb1d960bf474a820f1b4e368c95492d108de4b2c76582fd1d2a4bf414d8e8705323b1c75d828101ca39ec0b892df117e1f4496692c1a5824bd476742fd8bee0bf417f865b25161a2a965d2d11d764bf414d8e8705323b1c14080e51cf605c42f5804325963a5410792f70fa222fc96fc7dd0fd64b7a97bc0e5260239ea979c0e51cf6083c0b892f6a5974bf414d8e8725520a0498580e51cf6010c2f58171047e08f47698e510c1601640d187dd117e1f440c5446fa5a23aec97e829b1d0e0a6476392a904e20a7c14e828102fe039473d81711da2087496587d1117e1f743f592df1c723a54988846f05020e7c98a820725e54c5675d80e51cf63b4410e84df1daa4c4e39b8bd0a623039473d817125fa0a049688ebb1da2087496587d1117e1fac14d8e8705323b1c3ee92df1d2a0804954530f8b62068a979c0e51cf605c4026802d00a64bcc0d185f10c0e3b3a965c0e51cf64b2c9688ebb01ca39ec10e930d8bca4c0297cc399089e0ec2968d2a905ba4b441798e95261a38e40728e7b00764be2986d2a926171ecc71c5309a5461f4297bd1f725ee07da983c17f0da209ea418c86510611ece0728e7b0422086c3d953059b4a1f42981c7d1117e1fac0728e7b02e2092495c81f8a58303949608e7aa60305c40c552ff8bea1baa97ec2d525f7097c16b52f981ca39ec0b8818b0fa222fc3f581f903ee194c97bc0931da6092c72847758c9e02443ba877ca5eb07b416d52a9a5524bc61c88ed6a5530b5414d8e8705024ba40bf80e51cf605c4954827d25123b542f492f12596062a978c0e51cf605c43e888bf0fba4bc42e385bf03da1902954c2d505363a1c14f829d05024ba40728e7b02e2005401580d101b609d472c803f25ea3b5495486ef09a2039c3da88930fae4b440c552a981ca39ec0b885d90bde062c76787d10c0e06fc95452f581ca39ec01f81710bd2062c3e887d7117e224c3ee87b501ce13442698ecb25e617c497852f381ca39ec0b88da31b4e0f2c92092f19d9e181c0df819ca5df084471c52ed985e4bae19d8af6a5d308349738ebb07060c9a973c0e51cf64b9610d8e38a5c708f47698e510c164b8602c81a2a5bf0b840fc81f70b62001c0d152dd87b600b296dc09101554b661cc84d3075d4b5e3f788af0faa062a96ac7ef115e1f540c252d3803a09fa8fbc65323ed4b460728e7b0bd23b5436685d90dd54b3e0728e7b02e2060c966c0e51cf64b2e01d8e38a5931fac3ee81f903ee16c4003819ea587204c18b477d8122039473d8ec702e21df40fd81f70c9e0b8476882331d751df63e880e51cf600ec76381711b46369c3f7877d0ffa4b0c743818b030616bc2ec85e50bc217ac0dc81bb1da23b3c7658eab0466191c3208ebb0802103c2e385cb0c220b8428a92c91d3e0a3413552c9853a037413d52c78a5e1452961d2c31d9e18543e880e51cf600ec0b8818b03061764962c1b90c814b0e3e880e51cf600ec960c1710bc2062a035c06b036d48e60269238a57f1954342412f826204bc01652bd86820c0295dc7ef115249aa95cc6531da51dce3b9800ea56f05cc142826a8eef1ddc00752b58bf21a12959c173050e06740cd860b00b23b4c1298e50a55722bc44452a18732179c26983b0a3f305e48fc528b88c6116c2b047f9917e1fe2942c1150f1f1e3c3e152838ab611aa93cc7fd115e1fba0cac1790be6065293bc71116e949d60bc8194a4e7019c28a43cd873e0f32938c5fd032305e40c8526d82f249d2446c0db25111dd63ba87eb03f51e263c4888c9b4b22fc3ee4da182f2013c2ff8194915b183c32048ab887e02aa454c77d0fc1229e3fa87b78b721e2443e47b3a4ee3a523c8c64f03f11e2e34187858cae19642b047798bae00b40da85d7005a1c2c08282b2832f05e42fe86cd032e005413d46c78d9a1baa18ec7df031f23043f640e581ca0754938927f1d9605e40c89285031d0a2e11c8e9481cb4a2c72c927125063aac0bc8e8702e6039476a85fd05163b1c143831d1d7606440cb81b903c6004c00a804f1d9e38e430386c7033a1f7c3bc87ed0ff61b9c74a878124f23a7a3c0c0d504d11b9e04881ff0c96193c3428ed08d8f3b2c71c82dd25123a7c1748e950416196c3308ed108d23b4c22786b118d50c761458ec701ca3b542fe927102f20c7416e82df24e63a7a18ed2711d0e0a2c763831d1d2a4a0c755836b050e039476a85fd02e638e411f823d1da63944305805903461f743ba8811062e088476883ed8cb61a121f2c12706090c7693892831d560a2c763836b1d0e05cc1708e390122085418b81f705e34a8c408428b81ca3b5414582f0863305e40cb42f19da217f49388179032e013c71c8ecb08d2113c5e2821906310a2e0728ed50bfa3a1c0b9928b1cb249c49418eab02f20a2c75d837903220c9c0dc81e305ba0bc47678e9f0c0e035414282690ff61de43ef819c85170a2c11d8e95042a38e2145ce8701ca3b542fe817324e205e4342864b0caa196c7698e950c16091c728809303f61fb43bc87df24d606e40c840e59d0e49c49418eab0f660a1c76380e51d9e078c76b838104c50a26951879a81cb49c49508e9f05024a0c75582871d8e0a2475d81730c0e070c07287371da2)) (q (ReplayFast.packedGroup 6 0x1902002c5ed0d0d000e17e8ec705163a7c0728e7b02e2001476a85e90d92003416e82e91d2a08f411c823f1ca23a1c7698059051a182c0d187dd0fbe22fc46087d10ff609b4001818b031206ec9748eaa801b0a2c74f80051daa1b240728e7b0bd205c41348e9504d63a1c12282430c063b4c728809303fe1fbc45787d50ffa21e41378003001a062c2dc82130c0a3b449888ece84d709a474a828b1d3e001476a86c901ca39ec17e8ec702e20a3413587ff11261f8c3f886e71ca2092c76986530c161dd2373c09300b24c3c0ff426985163a7c0028ed50d92039473d82fd1d8e05c411e8239047e39447438ed3051a0164305826b253e068a002c0e51cf609a400285d90bca3b4437383ed84520fb2373c269000a0bf4763828b1d3e039473d8e9505d21fb472882431d0e224414687ef115e1b9a448c2fd1d8e0a2c74f82e901ca39ec134817125de07e2373c5af02e21b9a3f6c2fd0fda039473d8269000a178476785e51da202b498882588fdb09a400285ab05fa3b1c1458e9f01ca39ec0b8823f048a092c74a8e871ca20ba414680590126068c18e81fe84d30bf4763828b1d3e039473d81710c9616c43018e87051a2244769823f049609a474a8e511da20ba402c80930bea068c3ef88c10fda07dc5afc20d0d09224632586530c9a3a5476882290fc317d434246038472091495c8e94800b0bf4763828b1d3e001430187e1051a0a0c7438eab048a075c76986051d9e21f62f786408fc3180c17e8ec705163a7c0728e7b02e221f4769823f048a092c74a8e871ca20ba4303805901263b3c0ff85ef0fde22bc3f092c5033521f62d982fd1d8e0a2c74f80e51cf605c43058e870472090c74a8e5105d2024c0ff87ef115e1b9e3fe826a800b0bf4763828b1d3e039473d81710dce3b441348ed3000a21f440c87e70fea224474a823d047239447438059051a068a134c2fd1d8e0a2c74f80e51cf605c411f824504963a547438e5111220a3402c87ef1152068a002c6e71da20bf4763828b1d3e039473d800511821f4c3f687fb11223a5476b826905ba0b7c75d838b044e0c9a134c0e51cf609a410f8e3884d30a2c74f82fd1d8e08e4743828d01ca39ec0b882690006062a448c17105d2084c3c840059dae1f7c17e8ec701ca39ec0028ecf0bde224475582fb25be3a1a448c5ef03da1904212c5c70dd5001644886e71da2039473d81710d621a7c3a187eb1d7610940028043007e16e47658e590d8617ec26f86ee8fd70e2c3b447b38b9a1baa3bec1710311109617e8ec705163a7c0728e7b02e21df41078e95047a08e47288e8700b20a340df8425260a0622373d2cd01ca39ec3738ebb25ca1df61458e9f01ca39ec17e8ec705be05c40c587d1117e1f743f581f90efa3a54743823d051a4b8472846e78bea4b3417e8ec705163a7c0728e7b02e208cc342865b1d2a0ba471c821125ae1b9a3bac1a3000e07fa17ec0e51cf608ec74a92ef05fa22bc3f78b5e85fb0bf40dc80e51cf605c43f08241048e09247438e511da606ec02c860b1d56068c1bd82d385020b4a17ec7750f663aec11d8e9501ca39ec0b882fd05ba091c1248e511da6024c329860b257607fa3d9c23b1d2a039473d820f0f650bf617e87b384763a5407292f71cf50bf61068379064d0bee143860b25510a2e0728e7b1c7200ec17e828b02e2369c16e82fb0f663a5498181829b4f4b3c6d38e94a59f08ec1454da785160bf498a8ebb25ce369a964c0990ac1369e0728e7b0482091c9788e8696bf092495c80e51cf605c41238da685fb0a2c17e8eab01ca39ec0dd877584823a1a145c28b26161dd23bec23925e63a523bacb5f0efa1dd417e8eab17822d741628bce8efb0a2c16e80e51cf605c40dc877d1d2a4b3c74392e325914b3e0dc877d1d2a0a2c16e80e51cf605c40ed8ecf0bc20914769865325aa07e25f0c17f0d9e0aa496981b685170a2c5afce69072a3b5a145d3151d764b9c17e8eab1d8e0dac3ba8be105c23a5414581b90efb4b3c3e888bf0fba1df2145c2fd1d561dd4973836b01ca39ec5af8be103760b841458e86a62b1dd49598ed6a62317b496fc61503b61902959c38b064d06760b88807101222fc44987dd0fae06740cd85ab000206226d3d2cb1ca11df617e8da71d551dd63ba820d05fa3aac0728e7b02e21df49598e94911b05fc446477d841a0bf475580e51cf61df496f8e868efb039473d8ebb041a05c412182411ca23b1c04982e103ee1fac45f877d1c714b0632992ca8eeb4c4474392c11d2a09043ba5311a5823a5410682fd1d56039473d92df83764b7c97bc24725e339440c2c05902e24bc40cf85ab0b62061498492caa5e305c43ee87df117e23043e887ed030a16b496552df81ca39ec0dd820d02e23b1c14387751d764b7c971c8bf0fa24b3a3bac20d01ca39ec0b882331da21dd471c52d180ca145240ac89310294b2e04981faa583083417e8eab01ca39ec0b892b384523b4471c85e50076062c3e888bf0fba369a954c171037606726d3c0e51cf608e411d8e871d8e06ec9594da381de11be2bc814485fb4bc496892fd05363a1c14c8ec725520a0417e930b08de3a540728e7b02e2368c3e888bf0fba08fc9714da381ca39ec72c803f258111be0728e7b1cb200fc75d8171041e4b7c45f87d125810bf69688ebb25fa0a6c74382991d8e) (q (ReplayFast.packedGroup 6 0x1324271443d874610f21e3c39f078d0f261cf83c8890b161c242420b82fa082a243c587090d120e2c384828913161c244448b8b0e122a3b1c5890ec51d6e2c4875a8ebf16243af427d82fe09f213fc17f04fd09ee0bf827a84ef05fc13b427982fe09e2791c17f1e45058e2c58162a40b162c902415d8b1605720afc58b02bd05862c581608ebb16243ae47618b121d82955c53125554e0e1aa93828693059c1a4527b82fa49ea90dc531243504a62c58128a753129c9d453e38092119a9f0c0df02814f7e09093dd82060d7c0b2c58b02c94f6e0a6853f08e94f6600e80eea7af03dc8fdc5250afa045499991faa7ab14949429206a7a710cc2355285a50a21ca9e8d35d0e2d4f3e2e38640a78715a438f86f927854e7e2c383d70a294aae2c28573097a1692416d2ab105920d69cf8834a79b2334420c87110814b3641388cc9ca317cc321486f8b121cbc72847bd8afa4b34437886b10e222dc45d87bd274920de44f84f7106e0fea9d2c52b059201f431993a48b2715f42c953c38a464f0a9e5c2ad0e794e2e079938aa79314ac164807d0c664f1e08a82690e314f162b984b908c94f0e462873ca783160c079814e86df49441b753bfa66204529dec7d506e94eee06f931c8f8b13b43e253b990360dca9dbc8b710694ed6999810ca7671ef445b881f06e14e969d28114a6e316043949370919f23442c088cf0e8d1ff645787fca7631ca42c083390e021d1a72cce5909da13ac18153af899e145298ac6b908e619a498a53ad8a461ca419d8e58a7571bf438c53a78b164e9a9d4c63300f60e9c1fe426b8b160d8c13553a786ca057a910c58b017a488226bc4c709ad4e6e9cd8376a6df160c9b747c58b060dd440d881f11a222dc3e288b5029e4e9627d871897df18bc3198beea7470f441fd53a18d8222d49cfc8b711351e0e00788650f054cde2c19336a73b03cc088539180ee0452900c583067a48029b9c58926e53a360e68e809cff493c3df4857a72222e2413c87110ad1ebe41387ae908b3b6c73f81bf1d19045e4688844821b045c276810c8f871f0c2bf8477104e213a9cdc11127334cc440f44e189921382373c4c90dcd4e5e4399395904a0dda9c9c33306e14e4635f889d913e22729c7c62f0e31200640088d1271b206c1ba538b8e4a1be49c347ed8b061fb2462c717055b0ab446247dd865a03cc1b887dd1da14e26769881ca70f0cec181c58106054dee295937aa70b4d9c38b52c58b024b129c1c58b020604b40b253818c5a0fea145c58905154dfe219856085170d5c3b8828aa6fb109c2b053518afa15a438f9350a6f704449bcc2690e2d0ab646388b285570aac28982aca67f4cfc38943038606053a9bbc4c70dbe1362967c58b259d4dd61888370a6e70d5c14553718df20cbc962536f829e4db63ee8374a6d71f541b953698d621ce29b3d22f11654d9637c8e9e9b4f15f429185691b4d4a562649294901b231c406536391a220029b0c8b30e2d4d7e3529318a6bb4b84458485991a2216427e53198e061c1c2eb52a986624aa498c535ba5ce0dd2949c4c925254b562a092d4a5531f1418892a8a6b30cac1b29042904b209c41252d790361ee41b88111061a4b5a972c86f06224b929abc8d71097227c425535580f204529a9c57d0dfa1ca419c93518e8e4b8c2c9534f8c5a19c48d152118b160d74908534d8a4e18b438c53438b0a05a49a152d3a47a4b4a1a4c1210691163e29084af0b1d4d2e2668560a5a70d4c182830704e64b4a9a4c6150c854d1e258934580f2000a9a1c10306be48129a0c0b500594cfe27b83faa67b01e408753398b164ce299dc5210962164299cc34324214bc640d882311a221c43e2886f25e2053a99bd2cd01e621cc0a787cf904e1f3a401c8b710054cd6088933390d64cc645b87bca65f19c48f9532d8aea4c723f6c7ed029d4b969728370a657231c462873ea653206c41188d110e21f14437814f0a6e164a95cc33325724b7a3eac7d5119d4c9e2c5835924214c962c4835102be157c3ae53238b120d4490253218e5a1cac2eb47cd8f9a4b941b9531f8b121cbc1ae876289cb13242bb84e4a63b1324272531b8af6051a270c3b309c14c6607d8ed0a62f17b43425315884e11b2988c4c909c14c3e438886e800b1954002530b81b609da90ad215022102360798ed08117022c008808ca6071cbc19352f78c1e4bce2f68642a5e313b42c952ef8d4a1aa42eb52e98e4a0c4439e4e598b0239621a4c58b0692040c0af4e598b26219c46887c5119e396273dc51f098e39ea973c86f25cb21c441152e390ce4b8646888cea5bf160438083330e8d4b5e06f8142a5ab1604380833d0e8d4b4e10485d6a59f0d540819210a59b14942c952c58e8e4ae646792a991a2206c1b8522b87ae108a76ac8910e793b4e46388c49da3160c196811f029d3b2e448920690a722dc4294e9f8b021c7c3e087471d0f231446388d29cf71364088885190a2231c3dd4e59829e13ec3a34e5186b61d726d3c73d0b26224691588c490f302c406647ff90e21f323fdc86f10e222ea3f6c3710fbb1f143eac8d110351f0638f873c8d1b161434641878086061a3bac52f0af2138a373c5770766138a301c2c70a56045217ec61f0c3a1452145c72f04d71c243ae406b82f6187c03542699176062e43887c083131fe43e8400d8bda) (ReplayFast.packedGroup 6 0x20c41d654d98866535e12584828c7b18f41da841aa9a3004ca6854d58e5e0c1218bc83d1da60c5aa69c07729960b2445d818b022953462bd929aa99f1c7c37c87390e261ac43a254cd84be2d72a65c2c90c5e1c6aa42c0b1290a11da603c541023e301a3bfc119028d0c5e33887410e72150429e8725029a115418b808f015e1dfaa64c53f08a9531e1048306a98b02c40a654778af61582603ced3245e15b426a84d90e7a1ce402083170ce219b4409928d075928fe08f9476947b28fc51e8525180d28fe28f8519147d530e3388bc4a59701dc96554c1875a4c04353c8330fb51a8e35386a30bad52fe2fb83c8a7fb03ec9fe54bd91861ce2a5dd3670e2552e61d38f0ca96f1c9442e47878f0e22eaa46d48d029952d621b846ca9674c3c2c954b18d961baaa57c72f0ec507ce0d281f2a95b0f5c24154ab8a7a1152a54c8cd261e1652a53c55d08d552962fd83caa94702c40a85411a8221362a50c3cb0bee11aaa4fc165293b02d405c802ca9371c44824549987a2231aa4bc2730da5507e9db8875283d5256219848aa92717fc1e65491a0e240640df900ca91f212c436548d89f211d2a45c49126a54fa619b811f27d1522634c948788f211dc27c94858a7e0532a41c3d7098152061d286d5262151fe287848aa85f01e4a17547d86c6057a3e1c0f301621f0c088547ba70a1362a3cc0df286151de19d93c0a8eb1b44791547389aa4b369668738a8e303cc058810f28df4cc4a19546d8aea0512a35c51302bd51a6090946782060d7c0af546587a202c4a309432a8c7040c9225461a76e0fea3bfc8150efd50c629486d509ce0e941fe943107e9517e2ad846ca8bb012404353fd823e4ff2a2dc05d010d513638f86f92899516607988c78162231aa2bc36528ab1cbc3ae545390961f2aa28c71f0e89513e27d8716a89b1a643a2544b8c461082a24c4350bad511e29e8744a88b15042c05443840e0c1aa20c7b925ab498c9709201a5aa4802a1fc70906c21d7291dc52d247550f638f943b8df21d12a1cd42904d24eaaa1bc12d02c950d60228086a8671f2442488c6a86313e43888114a85f149431683fd07f613e427b810f09a61c4aa16c6f90b014eee36a93ba89031974240843ca7570b049d5542b886e119aa14c0f705820452a13c6f926a150961e88474a847217c440542180920f1aa0fc6df283b18b499f541b886a158291ac1052469506638f8738a46348c426a541790ce5056931814ca8274b8c2c95411a45e21a42c9483f874e135c228883f10a9503e05684768f1b1e34450540d8bde1094909538187a24e02a05c0fd0059502637c94078e3e1602a02c6710d79500e2928596a803141c92253ff8bf60f229b0d36709a91bce21984828ddb1bcc2df86ec9cf7147c36f856d09b239ec91784fb26c14ff6394833706054fee29f8474a7f3178473c53f78aca1b7c2c8923109b14fd63c18860a7e71c243ae53ef8be20f229edd3ef0e254e2e43a938b27b60e9436a84e68f631dcc3d853f18dbe48329ebd3d7022948de0279236a7af4cc49eb53ef89ee0fca9edc62d0e354f5e4358596a75b05349d4d2632727219c2cb538ba76e21d431683f309ee1c629a9c42908e54cee29e873ea65301341e45315834a0aaa97cc4590ac14bc634c8472a5970afc9eb52b3808a0124271525b80c6145291dc5710b4548d607f802c976315fc98a48d1a4b6191a463c57f27b523062be9328917f15f497848b78b1648ea45ac11f271522be08f93ac913f146c9d44895857a4e4a449c52326a5223e2c39234910b15f499d41878bd6061a43dc173259521de2f192f890e308cc959478182ee1e023c8c1c517611d1e0ba879082a3160c0a8419b82e6066a2cbc57d0b2d09b60bb826c84df05dc137419f82e6067a0d1c173034507ee0ba81fa83ef05d40fb41fd82ea07f20fcc17503f107fe0ba81fe875b0e641d643af87320eba1d8c399076111d62bf847489b3131c26c44d5898e13522cac57d0b2916062c08746829b160c0a641538b06054a3a4c5810e911d162c087448e9b16043a6447b8afe11ea23cc57f08f111ce2bf847288ef15fc23b418382e2060a2a1c8710a851e1e43887868f5b21c43d6483990e220e23bdc8af0ef5217e460885e8eef23043bb482b918220aa3e9c8c10fa520fe44f883e8f57227c3d544fd916e13f23f4c8b70fd121d645b88b490b7231c42d483d918e20f242ec8d110b9202e468880a9033206444a486590322212419c81910651e5e43287969013224c40447b591261ed22dcc8bf0b711dce45f877290c722fc44747a3917e1e8a2dcc8750b71218643d85b890bf21dc2dc454390c6150a42ec85f0a85216e430854289fb216c27e478790ba13f2007c787001d1dfe3bf800e8ef71dec00753ed8df24e1e394811f270d4fae30381a182e606822c7c57d0b1d4fa607d814f8b06053a2c8c57d0b214f9e36680dd053a09ea270c52f0aee13823a5c5810e95483637e920ca417160c905532382ce4c8a985c17f26151dd6264877497c318745f052a180824a82960c175258149162c59244a7cb17f46a4528982fe4a2290ec589243948a62c39228a43305fc90c43c5873e0f121e5c39f07951b4e26686d285ef05f417b419382f2064a0dbc17b036d16a62c285a88b4f16142d345a58b0a16922d1c5850b45139e26484e689c7)))) (q (q (ReplayFast.packedGroup 6 0x182c0cf56238cfe175ab10c0592c3f181c0cf561d8b2a165c29984e908e950be28c942eac37067cb0cc63710ca1f9ab0bc03b03050a4698481fa851f0a4427d828eac2b00d473c55a18c0a1784ad09613807639e2b08c0b1093e4ea40a8560f87a2125c23a560d817a4e0ab05c6550d0558261e7868f0915581e20885f100920f2aae3c5212b8d4ade2908596a1cf15e40a050918d924ada744c0490be210441e44e7d9d1242b484881c11cf93a2687381bb038e3a22873cead037a439ab02c89d10d9406e1f1863ea01f2dcc3168b6897df39ac80d81bd201d2d865ae8bef16c23032b01d603214a3d1410d9124ac07580c10a820f1e59580eafb90beabe757cc85a82111eb957ce10a820f1e49428688e8f3d043642727a0cf4121423ce41098f1ea1430864af94f419ec242e410891209e533ca410a821b21413ca67a0820f1e51580610c919cabff27cc31689c8926b188c0108019073e24cc49a8085084218b449655fd803e008498c518985c644b2894d12905d20b7c88f5129a3120b8c89455fb847e1d7aafcc4b90b4557de7b28211224957d6782820f1e0157ce10f9098abe330f419b8b04abdf420c10c9032abdb078494055eb8bf20642af4c01700324c62af3c5710a5a169aaf2c4ab096a2a7aaf1c73f061a552aaf0c5230b25552e0b3954aabbf1d7c3b087072641577628395db869a4812aecc5670b21575e2b384a90b21575629284b100f2165c9999428801f003c1d75423a84618daae9c04b09cd5746025804f09c5573e2bc9310aa4703ec37e8523067a548ca79d4f30b251ec601993c102a614ec08e811b00aa13f4073839b0f615466ad98c5ca77721d499893ba8dcf14bc27086e70daa037ca8c54c3ab9e19cca6155cf98de573633a8bd0ab9754dc43455c98af25582ae3c5690b2114e63e5884b0f92160c29c55c58a5618b403c81151cfe0ff229cc0b107a213f429c8474ab871ab490e55c18a5604429ddc52b27764832a8dc56f2a3556fe29e8472ab4f4aac60e53bba7760442a8dc71f0ce214b42b8868d091a10a4a2688d3107a3b4c22894810e71546637e9518870b0e14a8d534181fa569c902812102c203b40809340ab7b15e4adb55bb8dd617ec27155b98a96153418355b7824e0512adac43b005956ce29786e6ab631b0c13755af8b8a18fa0a4c57901da0522a3ac30728ea0c02ad6d23308dd04ae07e816302c2040409555aba6321d82ad3c5792b4d04fe09f854d029156a6392873ca6bf1d749af875eab4f04840a055a58e7202a4a5555a38a4a164a13cc5bf04f1568631b959f90ca1f6aacec1210af6050aacdc7292a0556660968160ab2f141c2888420ab2b178473c9593a60a067aac8c01504f5563e1298164ab1b1c049a854118aca5042ac5c7010525562635383acab0f1c5c156874081fb03f490255858242050aac1c7971105560623f84c0aaff1244abec42908ed55ee36a937aaaf3080418055778ab61d7aabac6990e9555ce07b80f315e5502e080940aa5e3129421483d125e155c628e852715214c963b29324a8d709843445325a8d6169c282850726491e1e3c38718a8d715342a5835128d60d443ae53858dbe4e12a90c6df210d0c7e344831f2a4155be33887250e7d55b605e8160a70b4e1426a556b90a21352ab4c123087a1582ab3c8b5190d55962af8140aac7048c0a15561824e0c840a145438a862332aafc6ed210d51c61e89470aabb1bf4a3d555b8416094caacc72d0ec5555e93e879caaab19e439f55538dbe31faaa3d5532a8e30b2aa9d55318820cdc584555386720cf457a5547aa8e3062aa8c0d7020d4f6600893d8aa9f012caa6c5fd0631552e0908144aa93004c01180eeaa8f0cec579553f8a4654fa90ac0f3242a4f02aa2c04d079951c603c9470aa8714d42c95541a5c61642a9fc51d0a562acaa9ec6130c221452a9dc55f028954e607781230289095e12b84849b032adc2928d8084af095c2415537907a1152a9ac4b708cd540ea818590aa6703dca98d33523f954be07b8110aa5b1be4a3d552b874e135a9e8c71f27a21602a94c7170ff71fec2c855278a5621d4998871909f60442a92c09303ed548e29b8535060554861a0951f84020c1aa8ec0b11fa9546e1c385a6a8f7147436f856d28f5546607b937aaa2f1edc3ed55158a62169a9aed20d26ba4ec2a89cc290dbe30aaa88c4d3236d543e39e830d0285543625a8594aa170cc407d88c106e1542609394d4aa0f0eec0768774a9df53bc20d5505a54607eaa81c8cf10cd54061648077021953fe36f8716a9fb3b4c3e346f184e61bc2a7dc013010d20fe28d883e801f20cc00754f980ee0332a7bc5e727e94ad632d92b4a9eb15242d1539185924e42a79d2d510cd53c67918146a9df01241e654ed8746158218bc317179953ae9f887fb240d53a603d80cca9cf1354a72c3a508cd50be2b28590862f2f040b68bcb14620c5c5e491ff10d64cc49db8875178650bc5e754e3869e1ab43b054e18a260592a17c4b5285d537e990875aa403235490054dd834a2d72a6dc11f06761ca472c51fb8df21c5a603c0df028d0c5e18b8bc8947b01dc16491fa862f2f4451e8a3117962f0490384b510ce21a4931816715ba0c5c36f8bce862f03cc9178939127a15b41f18c0709aa13640a6804101c202b40588317178e48945e2486190c2) (q (ReplayFast.packedGroup 6 0x32ce1a48cb31aaa53ac5494cb389a2148c2b38cb30dbe3322a99cc892e5e5ccc1a4970501be148ca998a56ae5f5cdcb9786d5252a5c3c6c35737ae5e5cd636f8c92ae5f148c1a497052e661bf438b972f11755cce1a48c26a9071084a41841eae2f5c5c62657318bee5512b97d30f2d4d5cb698795d909463172659ccc3246232cab53c4ab2bb11106769922f0ade147436f84d508825a9a918c4a3074e48c42c85717ae2e2c0ab95c5fd0dd55c5eb8b8c88ae531ab4b93c7630ab65c96243848b07ae1312aacd60b2ab21a0ab8bd71719255c8e461833b25c25022b90c5610cba5c4a92bc5890e5e495c1835717ae2e295ab8ec30d06420c94b8e8c3aae3f19e439d571d8ade1c94b8c873eae3710fc34486ed2e1e2f3433c9080ae3319e45e6571781e615bc29185932e2b21ac99893912e0d5c4e356843cae230b245b9570f8dbe3202b86c313231511062208738ab4b3b4c41e856f0cf25692b85d2b109cd5c262af8146ae0f097c5b9570594ae0b046135703a73a5c0699995a2adff1414283965e980f301c08756fd824e0c8c0a256fb855a1c52b7cc89d10414d8636f9360adef0b1c52656f581e64e1ab79c3110fb95bc69c4873aaddf0cd438f940911a6235c46d8ed3113a209439c86c10e220dd2b76c56f06225a2cb75d38906e55ba629884bb24555b9e82785a1230d5b9682185a122c9495619a88cf09da49523e2c11f065a1f14b6c53a1885202c40a6945308e91c669d08718ad875b0c82056e386225b86aad96dfa7120ddab68d26325c25b42b6ec0f3058e233ab6dc3350fda150496256d9823e0cb49b756c7ad8e4122b64d6c920ad52ae29a94aaadaf09f415a56d581d603b401648cf8df20cd41ba936f103615044675537885202c40a680cb0a6e54dc3d356d38ce21ceab68c3352d9f50b42a093c0ad9b0cbc9de9676ad970c441878bd0ad9346bc2d0919cad8f45fc2d09174ad8b14ac1638718ad8319d490f9223084e1a3c22a96c12d694f1e29593c6ad8745742d09162ad83210445056bfa08641041709022ad7b1c4cb5dc2ad0e715ae61ad872f22955ade62886df189155a6189955aa297049c191951ea25704940a2510fa21e44ac8a582e32315443eab4912105be443aab4c2e905c24512011c023099e55a2b5ac6750d795ace12282410ec555962a59564ad63049421d809cad5f0cd41978af4ad5b17c41e656ab8ee221ba8aad13722aa0b8c8d056a98ed2169ab53c4c70ad6216a38ac71509d61c6ab52c6f90d321d2c9ab957ca6c315ac28e862d074e4d8438d54b7823e52da966c51d2599243605b92289217242c486802c92432484491802cad470d64acc569f865e0c44b4f47419da61b7c9fb80df0e815a86384870304f55a7e37c856b0dbe3a7ab4ec53109761692b4dc6710cf22baa9c2c56f074e4e12ab7c5030b4954ae2b5952aaab715bcab74095812a556a9c8c52b2721532e29594caa87314aca1c40978a92025ab35c65b2cd5591e0bd9646ad3301140424d81aa7e36029d5c52b275550a6295942889bf17ec26f56978e3e4b7ab4ac60f001957e62b995f8ad27017caa855ed808e57b2ab8c52b2ae150ae2bd942aa8fb040ca3e418782e2061a43bc03d10ed59862969660a64b05ac99256778e520cbca164e598d3256fc3a4480f8e3e0cd472c480d85da203c40687ff11a659dab48c7cd02a156d6244848707be56d2b47c58f095e21b4b46c89d0d814b1e26492c6918b498c2c187251da2047c279885c8903158404bc09709011f0637c88c50f8159ee1cf85d30b8215e4b3d568b862255bab44c57b028925264a1894913c219d44fc497392e61b7c4c447418ade1d044a3c30d027d250e4a186710cf2251a4a1c9dd0ce6250ab43c57b2bfd53561908127068a53528f4c63f2be647a2b42c57b08d95a0e33886df23e55a06469967f9da61ce29e2c39f07464f12b3ec52d0ae24c42849c6df23dd3b6e7948f40908b3b6c42281c50396424ab3dc6eb262159e639a8560a59b1b7c96655ff873e0e8c236520f8b82174c2e785c9241d44260f081929fd31a640588fe8a1a723f431688f29db73b6c88481bd21a557ceaff89f0a14357cc8505677823e59d619d96738b0259c627d814ea94706047a0821d1e51275619d94a2938b275424884a3138927564ea8497138559be2bc84e2acdb040c159566b84521a1ab34c1070a29599e34283130ce64482b32c31904c249d29d1c2c72b8120d624c93a3106a1b02b31d60b0d06195c3ad52cd8ada4b3426c5405895a5012b30c57109c5597e0d283530565137e26f83ca8e771cec29a8740acbb19cc35e53f78a464fdab2dc5350a824cda5bdcb93159e0cf45bd565982fe05f418446678cce175a3c8c1730f21595e982877c83130624137520780c202126fad397240d36de6fa82111b6d595632981f8aca71b241375651a60a066ab1fc11f278107760ee963eac9f0cbc589564d8f2e1f62b25c5890b0a1db2b24c5530aa2547ab23c5c9036600b26dcc0b11b7159163f7860b2c87016445481a2ac831b2406a826cac7f185403081b6ac7b193c0fd53c781e64f1aa82c6532a0958ee326867a8113011404453fd8e024ff2b1cd3052c5158de2b494daac6b0cec5c9563380ae5892b18c287255958be04981faac5b015c0d0562b8ca607eab14c0592c49589e19a8b8cac4b) (ReplayFast.packedGroup 6 0xadc1c992fb26e63614560431f8ade037c3388ab30e4a2e1c38e8133087e1bb4ba5831f22f93536aa986cb06fa0e1433886ed17560e548f94cfb81b60aba5d5c43f28d51b2eaa983850ce21b2c840856f2aa6037c1c2837d1a9a19c45598725170e1b2c21f86892d723b6a5c3d53f19f629ec5c3937726ce532a559d2cd0e722acc5d588c910ea532aab4c1270e5e0c1a76dc767210d3536aa983850ce210fcab486cb8dda0df6aa9837d02da0e143388bad21022eb4264857901da16140b695e70eca1a34246825f0d9656f40b683850ce20974ba687b30ade3534b40833b028a04941058edb177d2eb621f884184ba1a22365c3850ce210fc1868321064a04dc39d8689119a21045d686cb21012eb6338856f0ac2109c22a8bad2d020cec0548bbea90717dc32c86829a9b1eccaa78145024a082c76d8bd2975b02a45e9488d859228c21bed5530af20e14338843f175a3534a41837d024e0e3c0a2437dae0a5c64446837d21055c161c79086911b5c6444691c3235e5dac8ab548382720c943449082a4c31ab4a574d4d87222eb6aa983850ce210fc5d694832e963534a3591f29a9b554c21f83850ce22eb4a41974b0372134491c971923a649841f18d4d21b20984aa75483a2fe5c648c14bad872a554c1c28671087e2eb4ba594832ad30984ab45483aaa62eb4ba583850ece5d5c384834b01da15e42648671087e48e426e967b24c25c14a4182ab056605fc44686cd24ca495c91a548383b2076ca415705ae961d9cbab834b0642223498a5261887e5c642628c5b281a4982ab4c68921014cfe39585609b13149c31684a5267d2eb68259553070a19c45d64d4d808617ac1d78cc390621f643be4bad887e5c6482443878b8a1a0a1c2c3852e1e0da4237973f02da421c5d6838506d211bcb9f83870aea05b43b297729813012c0774bad870a5cfc1b4846f0aea05b460483251b121d94a8a839704c20d2c84386df175a2ad46618d4d01e61bf49e44d899b120da4237816d181215d419295b69b135d741c28583192a30ecb8b8c8098130e14b9f836908de05b406f843f2eb61a24b8e8d890eca0e5c1a583452ad25c1436f8c09156a19e4160917eae0b10fc344918323e60b04743c6791481362606f838506d211bc0b6973f2eb65c742ba95b70ade5c1436f8c0919fa3a1c6c4571d887e1a242b783212e3a5c3c4669705104e1d949bb91f30cf23022bb9d5b72ee55db633c8c10ae7f0e143765569aad21c9465157118a0a141c15757058ade160cbae97110cf230445f3811f2e095c46bae92cd1b1233f419d9680aad3330c5ec867925993b6e33c8eda870b0da4237816d0aea14b4b8883852b6e55a2b8dc0f326f51ece2de87b2ae230974b885719aebe4bfab88c36908de05b421f97190d12412412f971114ad55a61b4846f02da579c3b297728d971b2c39a85bd2961554eb9f95532eda55a4b8d577980ba0212ab3c5832acd5cb6317900eaad355a40b6813eaacf1b7cb969567186d5a0638f9680aad305b42ba9561087e0c9434486712ad25c8e3b29082aad35ddc36f8c87179230dcb919568aeef19c4840577595760e9c54c571baeda554cb9f971b0aea05b41c381430abe097cab082d72ee64fce3b2834b27e50e1e12f8575087e0c941c283872e1e1a2429891f30c8e19e45b091eeae375db4aa9816d2e7e5c6ab82c33b2e095c6eb878a572e360984b88904aae0b3044b828c08aee7295c61d88b519295cdeb9b9048aee316f42e686e8aeb714742958ab4ae6f3fdc0858e6caaa75cdc1c7976d06d211bc338973f087e5d6caa9576f84621a22aa9d553230647cc34482612e955d6e1ca9736ae975d2c52a5757aeae295207fc2ab056603fc13e5737887e5cfc1b4846f0ce25db4bad97370d115db6b9f86ecaeb7554c840573faeb65cfabb2c0f329895d6e0b6975b027d5d76392871f1a095d6e0b6838b2bcd5cfe1b4846f0ce25d74bad843f2eca5cfc1c79082aed70b7c61c573f8af25d84341865b0cae5cfc093956106fa0c1abb4c7090ec152f639294b729795a06b409408aecb5d741b4846f0ce215e4264843f2eca5d7cbb086832e7e1bac32c8657024e4a4cbb3c5010ac15d9621f900322fe2954256810b23c63b84262840d0ee95cfe2bc975f2ec2582c34186eb0cae4a4c282875b2e7e2952baec3952eb95d8e366972aaec317d42fb84e6aebf16fc2e68682aebb04fcbadc36908de19c421f83250d125d661c5838921055d5e1608c24a96f160ca5b4d4b8a3a149c6a5575587b6108aba9c4912bb14cce07d91fd05824cccae057518bf20c62b5dd6bb0e2d5d3e12f8b78ae9b17f493a4d859cf63612ba5c2c916e15d262bc970ba52a5c2aba3c5f50dd148063e49200ae8b0f7c24557438af21582ba0c6f92de93a1e19d8e86ae7f323c45a8c38ae7b15e4addd5bb25255cee05d802cae7328c4b5c8a48ae6f0c9409f573580f2353ab97c079196d5c5e08f9716ae5b29245298a5d023e1c94b8bc33b2e0b11044699408aa671b7c61b54c98dbe308aa0cc72528313a1ea04871f1d0e50661899554a4631b7cad24cb3a9924f023fdc6df0cf25062251c67901521152237d717189a54cc6448c932e6632cc291816708de5c74b9688cc88df0484251846f2e1d128e090846f0a46159c55a8d4d241a128c3fd4cb38a46159c65997352461))) (q (ReplayFast.packedGroup 6 0x1d8c34786b9113220f4769873b0e7e1b54b5b853d282b5054b3e5361989a03cc6288c4326c21294bcd8c48a90311041918bc1189a19d4295876918a2310c629856f0e3e18b437c96bd0daa5adc29694812bcd5ebe0548f8caf5b1b5494a96b6af571be4b6d557d8d3255f4427884b0f9e235c0a68541287553be25d83d70a6253bcb7455c58bee17b420d53a1895a4e82a40c13925254e861d395c48f9303cc29580b12742053427b87c910ea4cc438b95c10daa037c949516590ea4edc38d948107e5110622091652f4e30fabd4c2c72f4b03ccbd257a7858e03ccb6c57a58dfa0cc4bd1c8032f43207c1ba579f8e120d843b156bb80f202c41e8946f0c0555ae3d580ccaacf0b1c29586f9066a559a911c671108d459622082c72de603cc2959165244630ec33884ad186e1b7c42394d3186a2d94b5d825b177d488e16396f30ade03cc2958c31186e01e41d386df2ad6180a8b2c441058e5bcc2b780f30aea1324296967b2f3e541cbd09165187630d433884ad0852211c36a9311252a0e9406f845127461e3c4215165858e5bcc25d8955187613c425686ad05aa30649118331048e4592bd0d7a108815e7e22082c72de603ccbcf84ad2f3630c2bd0c2c72de65b74620579f858e5bcc61d56c9895a02a433a8454ad8349a406556bb895a15bc05492312d821e9c05680ca906f4f1c41b87be89df160c277539f8f4e032a277c429016212549d0814d09de216c3e3444188823142278c7090aea16149cf83d70976041491a85a3246610ec2b0875109051106b6484f12d6e5aec079852b0b0630bc624811f0e4a11043e388b30f76053438d81150162188c0378079188e5e56b748c4289e313c4b5dc2c904b62d9a73fc52b00f218b4b5d86d526224a4c1d280df07fa39fc08756bb8e725af446684f710720fea278d7950aea14b42b780f3185e313408f84ad2f36310c27886d526224a541d280df2b821ee43dd9263107a053422880ad0162109c90f8c4689e31c9408f856f01e614ac39c96bb108e230c2788c4724c652dc0a684272f3b02b490f579bab8a09a4bccc3a50daa59f2a0ac3a508a1211e2b780f30a5602c442384f72d761c5c2a094151161211e05884290ade4e8423a85412cfe211a134c52b00f218b408a82690e295e563388c4cad9331445e097950cf20c9c21f8689189a12b4b6457978e120d843b05795862630babc9c71f0e4a3372bc8c6fd057a1c5abc7c5ed0c7d1fb615e80fb0fd950662b7941890070b1c43a933110064eac90693a30c060a4c14b86c901aa09bc94f8790af1b152cb84578bade20dc2bc4c6df0e795e1e2b783150cf20dc43f69785903a150499557838aba051abc0c7710eb95dae52a97812eae0c7c16a976b184a5e0c18f8c4b066203cc64697852d720d6c5e5831522b15e162b7830d06460dc43f68bcb103a150433c932aaf0725d418f8c4b191e5dfc646578194aa5dac18f8c4b12ea3234bbf828b191d5dfe16380f30a56160c37c83350e3e1604b6788d511b222c43dc87ff0e2e180c08886df0f615b3e93192e12d9d5df631684a50d7d5dee0928560aed70c7cbb557738b86175437540ff8e5603fa212c5bb084945f691a917caed7312c6468a5518725d4616396f2ae6b17042e986ea97b3332433c8bd8acf317042e48640870f16ec1c355538ba6173c1d196788b97170c2e5863ea7df17042e4863e9a9f1b7c6434d4d8b86172c3204bf38b06047c3928440973708a4344489f85660aac382827c870b01ec514431f863e35341c28a5b113e15d40b68b9b2a2a097c04586472ea218bc83e4baf8cea2fca5cdc89f0aea05b43b2838b0722097c5cd85312d3a16942468baf27de03cc9f686f90a56554a5d7cbbb0c5e0b2403b9047082e39825cdc43f2eba191cbb986f9175e5dac5cd862f0592411a5d7cbaf05925cd46a7862d278d554eaa98ba7171610a434c956101be1f0abb9cd8f2ed6356aa49c04f29255dae31683a720d55d761e3804d027d5d6e33a917e913f2b14079857502da097c6c38bb300ee4e443df924f0f56227c6aa85312d3a16946bd848d10f15d465cd974b80f239c2b9fc08b1ce15c8e1608c2aae3b16f42e28640ae2f012c93a57058cea1b02b46c0a90195559e38b88b124c64b84a2293c0aaa718bc03b93c6aa77105c32354cb824609faa35c04b2ea14de62de85bf0e694bee06d827c9a9b15e418f838502da353497d41138a564de408953ef94b60b245bb53778a5a4cb49ff9660a6cf19d4b6352fb82da579c3b28a5b01e630fc9f68c9a822714ac0798112a2fb0f6c9634bad8cb6082a5d5c3250d112e1e31691dc8563141428382b0870b323418fd553063e2eb45c3857502da35340b683850ce245f421f8689064a15d40b68bab25f6559ca9d93f297571b7c5298bab16de0b240b695670eca4132966d68d11952eae5d5816d070a19c48bed7232acd2eb618f9553175a2e1a76dd4830bee15843998682975b10fc076816d0d1a1b54b3e8d852bce1d942bc83850ce2097c5d6907b0c5e5cb4b4e8b792a362db26c2c40b27dd2e1eaa98a55070a19c412f8b710c5e03cc25693910d8222743df437d8bfe47e218fd55306fa2e1c18f4d4d864256da5c3c6ed02da0e143388bad21012ace0b690868d9714749bb431f86fa554c1c2867101be15bc3658d4d15661c9438f8b87063e) (q (ReplayFast.packedGroup 6 0x514c330444188820bd452d44f189aa2154917924f11664f6a220c2f509e22ebc278844105ea1a94367471b8c5e1c52367c6cf0e360b145288a53143a02c424a884304b628c238dcc7d14925bc466446a589e2110435285310ade0bd42ba83d709761c6c2d18769108e0af421f86ed1492295c52384ad0ce21c241ab91e12b8a5562911d2530e2d211e22096f10aea1a9429884bb0b461da42b7871b05ea5ce2421c0a924624e7a278c4410ade0bd427888470daa59f452883a518fa10a405884951492488c52e8a570ce2114442196b90f5e5a345185223816210a419a8bd911ae236442587ff0cc213e40a94d89a7120dc2423c84709e21a94298967b0992110417a85750b0a10fc63e8a49024e1cbc6c482bd14a2239c52b8a47016219c43848357290252bc191957d09021a2409c8f9e9b1315d426482f5088213c463e8a49024e1614423872f0ac210fc6c4835b1d0f1cbc92b83070ccb199421e4d89861a0c8c96e86711d0d31f62778a50908f110417a86cf94ba15bc91186ce89e31a94298967b2a0e132422082f50aea161421f969d097648ec63e86d5252a59f447381330ed2295c6c484f1095a19c416a96c7108e3b6c5244c7d8d4a12ec91d85312cf6541c264844105ea1da46c48c7d244719c452b4d898a620af447384f1148d31f62b7871b149231f4bc5831519935ae45184c7d86520cc4523870924c11c6e08f832d25d2230c93188c5084e5e740a846a588820bd43528a4d175e1c6c52b4bd9866a50225d7c6df14a513be05884290ade160c08f832d0e4a054427787c709e6216a352c2f50d4a2932423c32d2dd91a9626484410ade0bd42ba8585094e211c338862d2dde1a943608899107a1c6c36a8a492cfa049c1d28a5d08a21cbc9be471b894e19c431686c1113621d4450883911323b4c41e889724c6149c2b7873b0e72362438d8541295603041b58150908f0bd452b46cf866a5a02352c72506220cb42b796eb0e7d198624a84748883292c17ac66108820bd435284ad0d9e5ae416a88468d9f0bd435282c701e61104330872f024e1c241ab87630d1e5ae435686cf06ee0c349bb46cf895a206c4109263022e2274a4294052d6a3012352c2f50cc21b3c22086a5058e10fc16a96b906b61a245e680a91ea63d3c33c833119911a96397843f0e120d5c3b196b90d4a1ab45ec8baf29012f6616387bb179a5bc46494baf861a14c4163812701e615d42c284c92cf6158421e80252d7a55f2367c66105ea11045d782d50d9e12b4b5c8847858e10fc63e86892d8d1b3e423872f024e15d41ad950926f653c43678762908f0b1c3978127087e0c8c1ad8689108e1ab490e8c5d094e5b94b63833117b1211e25f8d41108e1eec3769366975f1cbc16381270e120d5c3b1868f244612b49bd830d06460ddc410889d2efa2ebc35e52238e5e1c241ab8763024e488c9bdc72f26ef08fc18352238e5e1c241ab8763024e10fc19186ad097e350442387bb0dda2f340548f7c98fb10fca61429d853a1452423c5750b0a1324296868d0ac204e4423932c975f19c45d748cf8dda412a423c6ed0f664ddc009843c8f9314b499647bbae1e324a330c84705ea0b1c22080f32e26233c2ba85310ed2168c25d848d058e31f43308c9b2f0e488a330c2c70aea14c43b485a3097631f4214848d2d5203cc33087c301be4e8c3dc87bb0f1e498c08b883d117a231c3e4948509ee14dc9bd96c50daa1ac4a0a571385ea0b1c07988cf19295bc618a867925bb5bc41bb46eb87424b72330c53109920b1c07981270aea1614186832302725c4c94a96610f660ee4a5886eb0ac21b341bb82c701e610fc40d881f24c621d499887150c06188c03796e9087a026c18583290cc2054c0588d7eaafb132409385750b0a4a54b3087b3084a0ee42eb94b10d9a1584185820708794e8625380ce908f0bd416380f3108e233c16384ad18c65e6c9d08c86908f110417a957d01e6049c42380df27461ee4b688c94ae3f0c54b8f57879a9e326aabec2f5061a55f2b89c2c70daa4a4cb5ec0df1cfe4e8aabec2c701e65eac63180790c0639fe99886b9903e0dda330d78717a50bd635c844105ea39fc21f8c4d0dda5adc256866105aa54dc9b3d04b22ee16848c14661824e1cbc2ba85850e120d5c9b98763060e19840a285a11c3a158492b97128d73110417a86b91cfe10fca408c4d05aa4d9ca9bc2c118354d9e256843f2d722f043449366a90315d4093872f0b0a13242b083a32a0e5964298870906ae13c43b19257060e198421e53618f4a033273fcc4d0d7215d429880f30ed2168c24684bb188e314c058957c8f87049c42346b9888203cc29587c30e5e31349b082c11886306c31684a50e120d5c62887630ce21a3c35c88a11136062c41c887500f2043c6c483fd01be5adc1d29660908f15d40a347c381e614ac2ba8c4d18a2310c629856f0ce218b425286f90e3e5af4b5b852d1cfd0bd622080f3087e0c8c5e08c4d0cea1a243e182b705920b045b38c1b095a02a41a981a505560bd4423979f0d1e1ab435e8c47112e498ca9b48478ed23e323e1d48108820c8c21f8c4d0d122f0433a852b2f621cbc62884ad2d8e0b54bcf86ad0d1e311c21488470f86037cbd657b18ed25ebaa40c44106462f046268675061a52043979361058231446218c1b0ade18b4252870906ae) (ReplayFast.packedGroup 6 0xc44b7b944e92a330cca94937c90170cb461992ab186230ec405868d0dda30dc25986df20ed202e24684b9186a3b4452447b18f62202c1b4835b0ee2419a405c9692556254436f880b0f621cbc2c4835b12d65c3ca648c592d521bf4929934c92d7370c2b986d51b9925a64a886df0daa202c3d8858901f20da460f8c67057a03ec264852d0ae259f40938edb149e0b549dd9049103e1cdc1b84963897216924a8c80b0f620d6c83297350dda10943d9868d091a254495584b92426417c4b4896318ba25aca57906326321ac42fa906092d318b4613924b18ed25461ad87b112a1202e4b48357101525a63d8835720ca1bb4346848d084a1c24a5786ad12d24aac909905f12d6411e316957292d7315c058824b1f3125a61ab87b120ca254607c8c6b2e324184b5c94c28f631cbc07c836906520cc43d889690daa0a2c60f94c912a2253c2bb96ab0a0a4c441df877126bd25a63d8833106d225a46128523270e5aac43586f510ea5af438b4969aa261ec6198872f0b1203e43d886d512d2307ca648573208d25a619487b110171cbc36a8709292e52bc36f80f9101625a4955896b0d5a49e45298c7325bb126476852798ae61cbc2c4904789923736346967d08ae049c2b049698daa25fc4be89690f7525ae4b1896518b225a69778857877e59f2405c709295e1ab439786d5292e1b7c4b4896b18ce4bbc346967d077212fa3d8c33125ba0f8c3d88c270c5a5af41b482d52096503482347b1a5ba0ca43d882c70e1252bc34786ad14ae18b4528849924f11ec609380f925ba0ca438494af10ae1ec418696888f630ca43978709295e049c07c92dd10ae15cc1f185890f621bb46e6880b0ac11ec61948709295e1ab409388570ae6149c1f183310d1a12340a080df2ae639fc9ce87b0aae7295c7688c7690af1a3c63586ad0c5a319424c88570e2a54a61638a4ea5bb0cc407c92dd2b4e307a96ec0f925ba0b1c52792ab2ded4b76194872f2a524aac62e914b17860c5433992dcaa530ca438494af0e5e03e463586ad18ca452ca6186890162092c7cf544f81620ddc40d881f24c621d435c814ca2fb541c8be96d4900b1bf407d8293100a4c3c3ff944ea9035e4445888bb24c64c3ca27d20b27b714dc2c953958dda156c2a594b1077e17d423253878ad2164a9a8c5692667148ca94527987a202c43c6c6bf0f1a11e2925c0b10a4e1bf419880fb0a72054a768c0f32d752a3e9ca88bc918b12842598a8e901710cc21b814b02823c5c9259435017e39bc0608fa28f630da43d894af0e121c1c16a8a63209618b490990468f6315c4093868d091a14b4347814506460ddc40f882122ca2274b2e8a368d7313b4a2742eda2ca1ae207cc0f927b60bb461f8c9b065a1be43949387285a13b446c930f2de25a9c64642ed81f24f6c2b796f105da047c196831f115e22fcb40842d858e2972176cc391882148c37c833526a103e69ed80f92de2323429185670b26219c931933281f315bc18f85230b26219c434926310163b4c07c856f2de20c7c291859310e62094435933127b61ec417682ef2ae60dd2177c30d0af20da4194948106d61c24bc0855f0286292406f939c85db4f6c2b7831f0a46164c439882505da55cc1b842eda7b65bc418f955918321c242b785230b2621a476995550e3a1cfc3388c3a81f3047c19683110e4a231476893e925d2506417682ef085610b407c86d704da49e40fd5573858e2922aaac3692ae54f6eaaa856f0f624f6c18f85230b26219c43492e1107a3b4c5ec81270af212acb898bd30646050c06f95bd14b95c4e33c80a929561102adec2c701e654c29edd3db061a56f43d853dbaaaa15bcb78831f0a46164c434883d0e5e16243d884c92ab2544c25581270af2158421384a327b55bc62c6831eaddf03cc0a656ed8ade1cfc29e8450aaab0b741b4831f0b1a148c2b3859310d6555437e833101f6200c52d51658c5a149c43a916509ee4d32ab9c3292f01555661595550ed6326c19a835320cd55562c6951386d20a2aa29c4a528a51ec618f85670a46164c43392630f62544c61b832d2c7e294aa89c31f0f621bb42b385230b26219c93183690b1a55cc999ca5b011a30fa3d8c6ed0ace148c2c9886b2662219c93183690b06544c642955505aa5aa482594c912e2294c37e833101ee50a43d89332ad530af461155558ace148c2c9886725c22f6437683690b1a55541458d4eaa271bb41b496a92a255b2615e96bd858e291ab54c58d2ae71b7c3b89086aa271bb416e85670a46164c435836902965aa416a96bd2096296ca8995730dfa0cc440156bd857a0b1c53756a98ace148c2c9886706d2163452d96d10516326aaaac3690b1a55548435681865a4dd2ae2c2bd06620dd2abec0df027d556629182bd2a155556145876aa9e3049c0a05481865a0cc460c52618e120d5c930539f874e4e7aa29c56b074e18b427854158646050a9edd6b917794e7e28e856b09a94df69be84ed2db14df6196937ca71310a4b644e879d0e15829bed6d909f6488a330c0b1085219829bdc62f08dd4db61918146a6cf1c241ab94aea46318bc16287c4999317dc1e244f18a4e13c263ecc7f0dbe323242ac3a7232d211e1a9914a888315bc18a9554863f0c7c220976a888b11143604843823e0cb49b681508d9f0cc4b7246a58a6212ec2d1466182a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa408f886b10ea21a476981170dce299c5378a63016215a4392814d09f213ec23c87130daa1b7c2708a688e274da438946e7823e148c25a859710ce498c373814d01622942373ca51069e1c2427c8523096a165c433811701624fc423c438d871a123424f84b10dce33cc6708a6d8d5a32fa373c523023e1b9c21986ad197e121c5498d55015a03cca0b93868dcf148c6bd8aab14da4e1a1c6c5230b2e21ac99886e72f1629f40798a7d0a460d3c3568cbf19c2575403c8ca3021e1c24bcf80df0ec2157c1c6931aaf17148c2cb886724c64fa43738c272f0f1ab41a7870919f932fe21984b729591b9e291859710ce045c93186e70e120d2c65f8a7d19e603cca4293f18d1e33f61ca8760997f148c2cb8a5714db047c433926301e605340588c768dcf21ac43a886724c629b453e8d0319464fc4aea82c119fa1b9c6704a6d823e4fa45369765197d5e0624f85670b22219c93181172f015e0e3569768a697175c91e934aaf0310a4bbfc0b129195df6bc18466aedb0da42378d6aaed7256c4af9232ae73156cbcf57199d9e43240de90fead1f0d84b5982b2a97718b4b475443a9761362900c12f288600b2426c2c1277648022e5c5cb10995c3e2fb83ccacb3049cb2c570394960b245b356f184264092535c2bd058e29aab68c36f2699137e02684dead830c7c51c56bd895e165ab13c8190fcd4ffe196962689c7138c9ff931ca9170f4495b8867022e522aa59d4b310455aee0259280ad530b141638a1cad4f03ec1988152ad0305fc0bd82b4aba3092cbcf52558c5e4952ae0d6050d7d56f6196833519cd2a3618f8a8cab4f0b5482655738daa1f22ab7d6d5252955660bf817d06015556025974caa270c7c690550f8bee17d4988484f909e1f3c0a654ff8bee1a12a73c31f188952860e59014a92f171434242f78cb60bda9f1c57b0aba4f8c91954818aba0512a29c5d10d09513e079921702994fb639294c3178a4b46189873e80cf019c96853378ad24cda9edd4b7084e11aa9c2c5692e054df628e94fea65b1b7ca29532b8a4e4e1296ed2cd0e754b5e28e856d0dbe5e4415692e8a5530c740ff527981e603ec5375253a942119a925c33101f64dba90ac1ed20bd484e93480cca4175b040a850658ada1b7c97450478b8200b2768c70906c25e0274fc5052525373606f95268b5f19c4bb6426f84de16bc98049d5823e27526e5c31506e5370e2f5930097631a3c9b34bafa65620725cac4512f321ce2028c3bb2566574402847cd8f9a053a4a8d2ef2f3d0bbe0d2870906c20aca07cc95105de326c07c8c8d14b625d629183350df203ccb68965b12d7219c9ed830281f3254452d895101f231bc9558c610a4e0bbc2b98c9b066a0b1c07996d127da30fc09392d692a325ac4a88bd911b24c3c4b889752efe29524b8c523270d25464a8896a8d9715b4365495197b2234c769922f066a1be417780f906d22e544a889710ada1b7c3658e9f25d2559c06f830d1492049c98d497192e25dfc5294b9592ce5dfc527496b85de03e41b48c71172a1dac647896b0a464e1c435933114ba0b1c07986032b8201e406f95b318c52e56177836912a21da44b5c6ed1a9e421a4a8c7692bcd202e413842729cd201628485608f8b0dbc38a4787876656cca15917c884b15b497443e787ce35143198b9e87cf18bc3168b9485df0bbc2128c2b057a0f9c64683310a46201413295590f8a30fc186835b2a110f9e1778425185603ec15e86fd01f231bc1b4858325563184293880b0d1a32142638c9314b60b543169439208a0f9c3c3480b891a12e49258c7a8f8b0cb408f830d027e037c52d82c7242910961b4842505de544c61f832d10151ec616387dc884b0bbc2128c3f01f231bc9558c61192618b452d82c70f89109617780f918de4aac3848357295e296c21286ad18f5109663092dd19250bbe07c87b1084a0bbc6e18951175e0c44392896b184a53246d34baf987230dc60c85230dbe52024a8c57712a25d444b58a4692a330e460c8523270e5564433830d24c6482c08c814485df0bbc3768bb12ea20cb45d7895097630bbc37687b1084a1c2461c8c370a4615a49c386df10d248bc76984d901be2ec4aaa89509763152c38e855f2a1d0bbe177832d084a2ec2177c42505de2ec61b4880b8ee20d8483342ef8f62109461c8523270e21b444e886b2662219c08b80f910161c241b483292aaa1c7439582ef1b4e1b542708c3112aa255c61c85770ee230ec3b0862d095e1a3c35692ef186a0efc1e88bb0901730ccba88a4e884b1ec407c880b084a370c6e686ed1b961b7ca648c372d524aa26e5d2ab210e41946e587570e1e3b442c18c3b186230d460c862d0a4e0f4437e82bd01f61e1a6e6d2ab0d1a123425c8dcd1da3047c188896b12d230826e6cc31186a492c60c4dc39866307c4b5c2bd255110963d8842512d61b7c61b975114a525ae07c87b110161094376895186c24192387c573097255bc379442581f21ec4405868d2bce14b42b8848d084a1b54996967d01be013438792ab0972115c22f84c90b120da41b090610e6e413c19381370ac21d4483189510d62417c12d864692a355cc62e470f9866361408f836120be1c3c3889215149d1096346848d01f21ec44058951255612e4212496981625a42212c7b106c24194212921320be411c6188c57023e) (ReplayFast.packedGroup 6 0x58fa04bc55d012d352e2918d4aa907116ca41552b8a3654aa9ddc2c12775579625086be926b0e8449a54d38a56534aa0fc51b283d4a4610a9290901f15a44074539893614e2ad6c1492b59526624d9498aaf715bcb4554ffa9fe119aa9bca3d187953cea3f8760a9db13dc3a654e5823e4b8493187292ce953260588c78a91b46f48dd86b123715216276884ea8f314dc2ca484f8162213c23b54598d5a505a1cdc0b1093e51642ca832910ce1d8c93181170d1e0e6a27ac15102a6150427a52b789624adaa2cc49f0b2a4dfc433541d824e0c8c98d46ab8d56122aa0bc35b295d4fee93192e10e921d2c2a0967091830cd440d882311824b84987954309e94fc606d8c08a66b4cd48ff4b9780f22e5a9f6c71f0e7d2e6603c8b98a7c7133c266827aa7af28f464b4e598e9613dc72c53d5a61e4e1a9e4d225049632fa965c4332e890afe03b82be8e0312d4965433d8a6e4f02181c52501e60cf438094f32cb614dc18153ad80f231629c2c5252709301e0a5858d02de28f452c938b10d64cc40798321024e15ec292825f180e2dd29c5c52523fe4e1c6494c0780ee301a15fc2bf02294dfe08b92630162054c0a884f927f54db60798152a6d314949c352d181be4a524a8c70906c25a044a851fdaa6e292a4b5d65b01e6148c37c96cf12d545c68b883ef22f532ce931883d196537360608ec89b0f452c5e04d7b8dbe1c6a6b5c4370139357e26594ec8e370b1438d4d558dea1e1a67ec0df173d33ce23684690866130a675c5c10ba61bba670c433090d328e25a859697e71a3cb2e4bb391820dd25cfc12726d92df607993a296d31c942b493871557224439f4a79a99230aa279c4f3263520be3da882e900b10cc402848a94df1c9433992d0947b053c2c6814b02dd23be18a8376916b59ec297896488eb161c9bf438d893e02c408b92630a8214f4a46414f871a295c079838d0a46053cb8a9386829f0e340a780f30df21634bb6825f176601dc16493c927aa35544768d86829f0e340a78c94877312c403c93d6871b0e341dc8523096a165c436889d04be287431786c10ce6097451843b994b60e361c68569029e12d40798a3d0a464e1c4359331276e21d44348ed310ce4b8453788b5299e1b7c53c857911de11d41dc825f16d10ee619085790daa148c9c3886d113a541c297929509c24c4406f83b9270a1c44b3286c10cd2530c100823694f3097c5b74a6f8ad212d40798a3d2e9d23be03c8a9328f2043a476d5b309c2037cabd48178a4618b4b5e84af10d637349c546e7816e5cea279c57b0aba11b2222c50f00d90e6e373839a885f20ac44043d5a70e21b41a2c89d2809053e0a781270e5e0d141908307072a57ea1cdc49f29090e4e0589486871b47fc19fc86b266203cc9c8825f16ed053e291858d0b060e3419f839b023e0f54af2859710ce21a4439886d24c61ebc44e93e9102e0d3c0a78aa314de159c356979f0e121c74b938761015a0e4c0a680f109e60bbc42d8a2d0c5e1114065414f8a4657942cb886724c64fa41a7858d11da163429195e50b2e21a44339263029e03c4769881727d2047c0a88329085e293c5f9955b061a291c384968111d2294c356979f016e02ec2bc96d52e11053e9f4811f029e053419488ed815a10ba40bc36908de2a7a217c42f148d0f561cd811f067e0e342c680f307aa205c9f4963f029a0ca4bb691ff10d64cc4079939111da097c5be48ed815a10ba40bd26310ce47f48ff8d6a87ab03cc1c683690a4616349c3886b26624e441ea846f04be2e7a1eac39b023e03cc291938710ce498c0a6886b266215a44348ed310da227441e933706520cfc1c6858d096a0f52217c7092e510f56056939107aa556c338830d280a1a3cb93850f09161524213855d08aa030460343d596d609849f6439b949230fc0798523102e4e1a19fc38d06d2148c2c6833f023e0e6c2378d5f153e127c05880f327590e6e08f8523096a165c433926307360f54557978115450f5608f80f3029a02c463d439b8a4612d42cb886724c621ac9988869023e0e6c2918a512f02293a1cdced3023e03cc9c8814d01623194a0c8b6d04b62f1a19fc3690b1a0cfc2378cea867f30fc29184b50b2e21a4769883d10ce045c931874306d215a419f88ed11de29dc53c86712f0210a421788c7290a150408e811b08aa0f541e986930e72029c36b86dd27e90cfe29184b50b2e21ac998856910ea21a47698867022e498c3a18369067e02c461a433f81e605342a0833f0e7219c46749459290a13dc389433f81e6053408d811d02a61b5c36e8c3528b252141cd83d507a61a4c19f4a9380f25072373c4f908f10e36373838d149129a633986c0871b0e343738523096a165c079881790d64cc49c8847584be2d9219fc95324de4fd440b807328520cfa217c0b10ad2148c25a859710d621d44348ed310ce045c27c84fb01f611d423c853f0a7a10bc34b96110e260cfc36b86dd24de205a373c34f0a460e3425a859710ce498c08f86e701e605340568a6908661ab4245850f19f929a653486e694fb4f8c0a34a698a4612d42cb886724c6047c079814d016221ac998939104be2db2373c523096a165c433926327d2291cbc3858d0dce0f8c2618a510c5a148c25a859710d64edc43381170af602c41e8960f07e6109ca7246e78a4612d42cb886724c6)) (q (ReplayFast.packedGroup 6 0x53c23d9c5fd041a1eca6a3d7491a8d5c2e83d83ef20d9351e10680a90af25c2c8fc85ff262214bc55080791a8d5d26ba49865841a619402591f90be617e494081df29356196025820d043240c48fc85f3250240b40ef87112045526e840949b20f5618ec31902f042a415ac31c22104324092c30d08730bf41f4388904c8f671ecc345482f905e03a2c2ec3e3010d616e368827c906f03cc29582c70c5a12cc03c883726a9200e37e8802adcf5b9c8c657b7af6e4d529bac51d0dbe4dd49289790b0b314c4c2bc7692fc94eee07b93baa7f70cd49fd53578f9e236c3e5884b01621a649ab54f58a6212eca7a94acb0ab17ac1d786a78d4e061ac29c33527f64e32c28c0bd18e9613e2758114b09b0b1cb66584ba86a0502ae9c04f2ba5032603c849b01916126a058514b04f0cd4c135847866a539418893b8b08b047c18887ccb0870f4424d8478894710a42515445a88a50ba642c5650ad23212c20c2bd26e94f4628e86df0df24f42bf4d21106ba1cbcbf4583f858e458aabbc12d0ac14e669cc810ca9e755dca7954318ae612e42334109a862037c086810f0e220422c1ec0ad0d5a5faac1dc87526f95e8699897a0a42f03cc1619216b073047c99b578782da5e1aaa5c3212a955f1e2bd97c6adfb15ecb7e58378af6520423646c78bfa1b1c180583582fe05ec155568b8bbe5a2ac19c12d0e5e0d7418340078c16194c00345b19b4a4a8c93585b110f560c60f68642b05f60bc84781c52e3160be0c081cb2e31198619a80f30cc13a5689783ef1d2938de01b8e36b05b28f418f582b8bda1a0a402c5870af62012c14c365017a1d8c2ad855f091614440b253658ada1b7c9b258278e3e0c549b5942ca76b4ed42c952c9a4f6196c964820ab04b0c4418a8be8994b0cc41968ca4b047193cbfb80910521608633a9080a0c70c4464b5061a0c21ac4831581f81620cb408f9690b03b2c1c1888af4b037555c05558198076605e32780910156605614481fab02705fc0be830aab0f133413e547b824251f24a3c56b0a3a19c436f947b2b0e037c4a343f388a21ac41f9581184b60c9a044c0610111603e6278c45063e2bdaa0ac12728295dae48480f92ed56036b908b06b01725cc4c2528fa51e02aac04c63118bd525e2dd9496aee35dc43f05807ad6e313ab90c6df15fd1eee3dd8c908cbb16243a89720887b197423e843ca48318449208646a413601c904919b0d624672c03d19f234a1adc8d5521780ee147c90b963eb00b46cc38891a8a983010ca60580383c64a92c00c4a107255ffe01985dd07de134c1d7842f885e18e2bfec0352c5a4c1473c57d583be5f52bfdc22f2bd95fe602281eb2ef15fde2f2821f2c255fd6bfa90cb0bc64312bfac5eb0bca472abf9c69909421c7ca02889726a7045c970935309ee1d12aa5c5752a95258e2b98962afe34f5446657ef91225762406c729023e0cec40657ed817a10f2a13c523284d52cea598372a4ab0b1492a541ba836175abf5c4b919c15fa6289977509021d8abf3c169259d4ae639492b8afcb15d40b485a6afc70d8cbf057c181e65f02be5c5690a4a52ccbe55445af5a219a460ca3d01f122fe40d88c1117e4b842759444afc3040cb8a57c586be5f12b5ec521095e1b04450930f2d79044607b82c102214ae615d92b8afbf1be416392c4add7035c07754e1a9c21d8a95dd6eb2af521861cc8860972f4aec43d41898b5a16d40c493008ccf132c26685550aae199a1c2c38500ee2e5a1c2c38515215f76327962eafb7102c1e253e78c8e17bc9f386cd0c8254f429786eeafb3083434357d7a04e413c16f82e9204909be3f7927d0ffa09babeac22f0321409e16f82e3204d58e632781fc9e8358e43be4f298466098a78dcf411e52088410b8f1aafa71accb1d57d18bc21df2be7c1bb0ef9001e0cf800703f546f682d837920cd418e8de90630b424712be6c55f02c95f2e15d9374aa5f0aeca9757c98a62168a9aac52926a95cfe03c973eaf8f0c94aa5556d869a55b2be2c103017a5f0e0908164af83047c3e657bf9d8a0fbc8cc572d80861f4c41581870cea0eb2b52c4390915572e24996a495ab1a64bd64ad195b22b543388ad0ab1f15bc21484910ce2572c2ca545586ba04b4a2a921d0a26563a81ad04320460ba481a504782f2411c93a500fae5a403c3198c5caf7b177c3c883ad2f7720ac3ef57b983d60212bdbc4ed09f20fea084c52909f204241fd40518a5e0142bdac58b0242357abd9d7b125c659dabd8c5230b2d5eb608b92e126ad5e7636f9566af3714ac1638716af17037cab957878eca579abc0c65b0cae0c1abbfc04703295dd60908160aedb0da4b649202ae9f045c931977eae77159c2558594a90b5dd4552547982420c840a254478e121d8a9abc47908ee13dca23474d90ce4b84b3b886b0df203dc199880288f7127c1c9886728f252120a8c15302a213e427d853f0a8211ec9ab874cae4f15d40b685a6ae2b05a490257098062176c227968b87de0eb2b40c33326d65a5a9bac32b26e959d69cb950cace31d941cb56658dbe369ab2dc11f065a054227ac33525c2498c27a4cf999f20cec1968d2e99f3334c19a8cf8ac23337434c8cd68727045c9318392a90b16542cb8533290957ee2b48594a90f02c4931811726fe0ca43b0868f290d5546032955094df15a453753a9a752) (q (ReplayFast.packedGroup 6 0xaecbd08114a67b0ccc602938ca5d70b0407b86fd06665b34bd152d98dfa0af49a692512b89305e07992d50576305a927c423083e0edc37548bb87a2126434c95bf287522e603c862d09664d3445c88bb249e062cbdb528182d22b72900d65924013c1608182ee9cb31c24b47484d81e6213260bc7b926a9304e19992d505764e32607d4e527712ffe2508bfe95cf2b9cb194c05a5c2045c34c84a11cb12ffe19a815097d7124c338871f27da1a645eed3531185150e2a1955a82a31a649ab80b102a12bbe18893708a7702f4b514481978628c45e6853b25561a2429885750b4a1234b4e8bc509022ffc5e08c0517d62f74a348aef05ea304a5f5c5750b4a123415d83751036207c9bf8aef0242304c99880f727c24e8a240d2ab0aea2f145e085850b1a0ca46078f05182e304c18f8aef024251ecbba815f17ba1434289832b17d61cbc24094ae9e0b0ccc19a8bdd28d22bba607c531255615d45e286890b4a12345ffc67104c606e45e08bff0502069480e8c01209207b40ef81eb20f6404473686070bc25ff2600c2c7179d2ffe5e082d52d8e0b1c15d8bda97f74dac3a44bf7a60a1e42573d3052c291b8637086d9284514ee5e192ab178a2b9c992857506925a7429d8c171826303c602954b1e0a572c0568ae9869a5dd229dcbcd264a2ba429d8c1495d34c945e98575178e1c7c338856f289a234c76995e295cf14c49558bf715de2b942ba97270ade5a745768aeb2d361d945738af12a36513438f8ae911a61b7cb3f4bf78a624aac9408bff0aea5c9cb4e85a517fa2fec3b28bf7091a3004058944d26ae235c4259488a50314c42c685752e4e0c7cb4e8765182a304c606853bafe6300a29cc53909fa14eca6250318a524cf2816c3632ed140a6058849b07a203cca379354a04b126ca3250178a5201e4a324ff38ada3fca809c0372d15401e9d993549fe7146c26c4f178ab2051278ac04501dd3c4602683c69e1b149415fc0f7057d3c165ee833917d53c0e0b3834d26810e4e058839326c13bf603b811f289d3b9eb658bbe96d705b4af346878caa1a1a217c40b30610646aa6842f04323c040c8842f043258b47864ab7821600cc03f48638c0a18dc55b887e832310bc10c954d1e02064421782191e221dce10698028323553421782191e0206441f78b6b085e0864bfd8e28832310bc5b58f051fe6178c10c864f0cd208343b992812ff6064478b8011009638a42dd8efd008220a46d292a310c61e447818241048a090c0db8f0b1e2a3b9ca3186b10c0a1a7c0498f1903fe0e2c19792ea9fe710bc10c954d1e012dbe0e28b6e9e0b10bc10c954d1e0a00dc780821903c238a2782cf050c0e10bc10c90072a9a3c14303860520253c16782842f0432401caa68ff31e0a3e4c12190049fe706e47f9842f043255349358f0303aa3c02809d005048a404a803c1d51e053fce2f187df30ce1f9a782c1b916de10bc10c954d1c5207847804b6f8c0e0fbc01b85e32f7a1e4433a961896d719a4c31442f885e408cb2990292ba655348038669041a1dcc0ef90310bc60f8c94081910022012c0238f050b7617cc7f98e5f089e40b4269804110521fe48188b6b038a405c0db8281053659048104b6b96d613845b7442faa9a401c106842f2502064402580470be63fcc72f902d039a042c50e442faa9a401c33487732a9a401c217902503c640b481887370e22325a217c1b92ca640a42f1954d200e19a4106877330065fec0ea9031205a397c388842f1e09010602092d8aca75534803962d841a48daae9d54d200e0834ae992372051574e334954d200e58b4ae981df03c640b472f83ef20461dcc818871118bd574eaa69007041a574cc01902caba75534803820d2d7658b472f954d200e083493f902907de3fcc782844f250249c481884d318b231542bb95d2ac5b5534803961b841a57b2417d2a10082134c417554d8426087c7825349acae067a836c1bf0c0e0164b0d503d83b64d227fbd3ff15991e6606a96528ee70834938954f2a9a06e4017804f008e61a4ba4980303aa077c3cc902f1fee41b4b85907b2e6e40740ba80910732181c02b807f0f2636943b9962d01aa0a040cb903c8f3308647f99029205a408c80b83ef2e12042c02b88330f3201fac34c1b9041a3bf47898f0d1c52600c0ea81df0bc63c447818f0707de181c02b810b0f2b01fc3ca879930cf20ac43283ad0cea18dac31d8631e123c1410b8f12b0cb401c808821720155bc6b788495095631d2b78cc69093e3192af7d5ef043a5bc2af7d02f041e415aac1c1eb05b51ece10687b32bde0844ac147b38f6608346a395ed2e9339b410c8e5ea213011c88455efa00e083410c9748a97f0124a5f47b3841a1eccaf7821904225d263449010abdf1ecc10690072b07087c344902ea9e353c4803821b204953c610a82112015526e31c958300fd1ece3d98d47841a1a2255bcda50f211ece3d986ed30c60834c018d470bb217fca4d8ab703be0e0c16d549b841a600c018804b30ca4a040dc81d5085e086483d906d2e1640743038639110220ac05483ac885f40bc8169029202e5c241f78607085d2ade0378ab69a8f0834c01986300de47e4bea8319009e2ade55b82191fe640c4816902302161c4452c4ab7a9364204b9b906d1fee134c55b47b3841a351caa787b330c657bc1c583270af2) (ReplayFast.packedGroup 6 0x26323fdc54b122a15ec3fd89c113c625bc90785232ea621ac43a88691da6280440b97912e3e26844a6835522951fee2bd85630a96483c291896f0df223ac4da89b7137e1244ba9871f10d2540c76983290ff6361a475d20f0df2158c2a5852312de23ac4f689d70e3e1244ba9950310d20ca4769914b08822512475d20f0ac6152c09688eb259e0d549c1813d047a0c1a475c5230b2621ac43a8917133e56fc475491790ce4b84b4b874d12011f163e289c6922b163448a85130ee2515a48ac72f2a9a1634908813d30661dc4a2a415189420542485c0a91ef123ce15d933c91bb225cb2e471385ae255a23dc72f0b120e8c265812728ed0b5e16b920e884b1b7c4f3438d81de04fa16bc97f12de23cc24e82d7147a148c212811f02960e8401380212f62219c434886b24c653947698875017e23744858903016236e423d838d298a5d3c3848f9b01e213ec299890109864b1c38986df11ed242e24e97b110ce498ca7b48dda7d22372479c42512f12376a7b88ea91af235c31686331265235e4e5862f1259212e47b86df1201205e4f786df14011f2e4f486df13f11f1636f89ce884b1094394d5e502da25bc2e785c919d6602c84387650d5e42144bf869913190f9e9d197e485af109416e84cb05ae16142ba83e7264a1f2a1f3c42505ae57944b785cf0ba617242e0891d1232248c37486df07ce24549f7862d23de1d9435789250d3247b21f3c16d25561f1216bc909084a097c2e085c90c82109416b881706a24c8c39482dd0056174c1a4827f06d20e7c00c8021010a565c26195ef1a820f9c8dc91d922a20b7c4a4832523350f9e1f3937b1269205e2e785c10d065f1c34242d7884a0d2440b82d7084a172440b85c10c821ca42e981670ece59ec3749860902f097c2124729884a059caee4425a41e257c4b78425023e0cb44b483112f4e2402212c729084a51a448447c5922e24742e785d30b82579449186e90d06246436f9776884b10943e28531241e0e7c1d08169102e168420d841d03de59e240bd21b122e24742e785d30b82579449186e90d065a0c48c47c58f8a25e2394d20f12be25bc39480b12cb6498c40d811f065a25a418895c5133d1ca63e2920f084a257c00c802b004e00843948c271216265c0b492ab11d6264c16396e3133d1ca64bf895f084a483c3e2832b057a1bf44b783750942207c43a93310e52205c4fa884b26fa145cb3d89e6902f0af429881692fca4aacc2c85752f6a05a42e785c10ea21d4c341904320c2485416c4729873e0e8448d853111ba4eac39494288f8b483c4af896f102e127c291859710e6209446b82c711e61f144cf48f3862215a4be595e291af23acc208900902f205c480920f0a46257c4b7849f0b2e219c93197b3011a242408188170b1a0d7cbe18a010ee2092cbb44817a41e257c212856906221c941cf89711b4e21a436a86df1da6205c39f89e90cd25904163967490971bf41cf9841103e21d4bc8937d0daa279c40bc52f2b9d1f1619583748e5301bca2545218e520cbc34c8bfa88f30c7c4ed43f3893a50bc43593b710d220f42b2852107a210a41d383f3291510964c285d30b8211e44af87710f8a1ba49f784252be627d484989e6884b174c2e0847912de257c3b887c5084a1ba49f78817139e18b4c0591ee902f25bc4af84790f8a109424e8d4b0ad216444348ed330164ba2212c9cb13ee27c44fc89e9092e50bc36f842510d11f164bf896f0f8a27cc4e689fd093a571c39283110ad221a4769957b0e7e277c33485772bfd1f164748579058e25e440b89648a871c942bf84290a8511e62c282dd099615d43e284790f970484aa944798f8a257c4b78479123a27dc4fd967711b21ffc4ea44798f8a257c4b787cb139a27fc48f83d10932586434c88d7109602c423c47cb8f8a257c4b787cb122a2494b3b869911ae227482747cb92be173c2e487c50d5e4fbc4b788f30f9618b44b78027004202fc7f4890291e7274cb3b88d90ffe28fc47947c592ca257c9f780190042021c76e816928d257941b2899d120223f447d88f711d60c4486986df057a0cac3e2499d80f239ac732832b184e18b44ce4edd8032008404393ef12de174c01385c1017e57943748feb0f96247c491891d123201e431686df1db91f2e04687cb0f56126c03c88789fd7174c2e086e927de240447e88dd11f623dc05890d30dbe3faab47c07b00055a2e08197c29dfb14ac1648efcad0b14bcb3d567facc2553cb3e5653856e0bbaaf2c52d2cf5413e31695e4a0730d8c13581032f99409e8279027207153b60588729094253b2a7bc11f2ec9528e01e94f69e37528c78d54ed8f9e236c3e5884b0d320ceca76847885130a24b1e5619865e5862b20c39f074655ecb4288f4ac331ca434c8748abdf0e7c1d1857b08c9578eb3a8c26abc30b0c1bb55d38e5e572e2c28575024e357aadfc2c70df24df2212ced3084955362c5812d1abd552e0f4977eaa3757bcc3254898aae154428a546f865a3412a32c5730b45405e0799016a8c71e1498b544f844a4422a26c1e52e9950b632986a09e233c440a052e38e5250b497195e0a8774e1c2759406a8471494ac647b782e6182c3db427984f249d21d5c3ab27e94ee624e869928894e8e283834d2e294e3607b934ca6c30aec15e8a42a6af5be435e48039006207a9a6c0790a52)))) (q (q (ReplayFast.packedGroup 6 0x16ae1c78dc0855f133426486ee850715642a3814683bb2f3c36f8bc8801300246a18dc0801307746f180091bb609046f2836b0ab2155c183850d048605946dd85090aaa09142458def0a165acc1418b25165e1a645944283816233e2136cde506d60adc285850d1bbe0abc16f8283193907766e0826d1b3a361c6df80091bb60adc26481d9071207746f581c90dda37ac93b8df083bb0764122817b0ab2155c264850d0c2a581c0ee82431e5239646f38667048217bc6f281651be2134c6248aff066a321a136cdab018236ec00482431bb5002600484c904da17ac2f08de71bd6581c3e98daa84db002412381bb04da16ac6f380431b763d046f78249001116ae3ed8865001206ec0c08dab1a9616ac6f1821b0fa6133426496071bd6181c31a8de91a8a0f8c31b86390d6e1c446f697471be135162aa84c90a8e351231acde3099210341e394a508be37c46f68237262516ae6d58d4b0fb6219400481bb099216ac6dc8d9d2c0e1034a108deb294a117c3038df11bda1c4431a86b1049237ba6dcc5b30011361e09c8dc09a97002402487d39b3a16ce06082471b7516ae6d581bb1bd216cc02485aa8b6737a46d587db10ca155426485470b6637ac30387d307c6351692983c68fa718dc31c86b70d6a1c446f68def1be217d411992be8b671324b0385ab818e3672136c26d037613242d940098376132400487df0fa616ac2d9c5e50bd237b46f88dab2c2e0834bb845ab80121f7c3e9826daf9e066601d8daa8013379414381bb099200243fc87d103324fac0d08deb0b565f3c02180351bce581c6ce41998376132400080572f9e5f446ce85eb1bd6581c6f340099bca0a1c0dd92ad1bca0a1c0dd85b30332377c13680090335066628582b70a1a066415993e29a870e546f94ceb89fe5d9a574c57b08d52a4e77680c51e7927fe2278e1093df0b0c5ba49e78896384a4f1c4b1096a35124ebc4c92e8527562bd925293a712b425a8d42938f271c7ba91cd0896474a4e3c9c723c611247c649c7888e113c7bf49c590ea4cc49d247d586ea1f543a449c1960260b464546ef8bde1bba4dcccf309892686503831f14b1060e01a81832c9a01fa4cec60b2ff9265e2d681fc863b066c18e8746932b194cb19831d03f5264e2ba9514931f15a429195412879263636f939e92ff02b4be1497987de0eba45fc335117d25ce01b97bc92df17acb9643b98a520ee247bc04311ed04462958110894715bc25148498a5221224b2c04330a9249e0138926923f17ac48f422b84564ad24abc2330d1119960378e368083179c02040978aaa025a17bc047289908b611682f68137026c332494da78a053a4a2c52715251de6c1a8778926b1474a2149338a4a54c2498c4ad2e09132e2659552925b04c492b483f8ad620fa493c02529a12496292939c92475aa4b81491f80860ec248dd24b06ea14dc411930f2a1924660d882b2922f042c03f49158af615e41e6490381224a3a47bc5eb2b12061a47ad0ad038a422a478c6b3230123ae75a81bd215d23862c585610a1a057a46ac5e52c29205e11e8ae88947125425147fb965a2c9c36f8b2a8e5316fc9e74713a422144c98f44798d5a60a2212c3650d5a02f4a7998290e9e53821c6c42513e9053e0a7881685af3f842d08fee829f1c4c16b814b241e25bc01380210e520e3405f897908f6053c05887671f490e363898127241e25bc1d184cb08f20e342bc967b0a0214bc2b089c50e5e262429185690b22219c08b92e10ff626321c6d20f05ae11e4389814f06420064015838c88f31ca416b8479241d212624d9470902f1c4c16b814b241e25bc2e980270b8200844248817137e26e4ae595e50e5e1ba44db86df017e02c43b48ff0902f21244bc884905ae483c18f82d70e26572c397920f2bca235416b814b241e25bc0138021017e238440b8903304e239240bc2c70ba61704374839f00320e8401080b120525b744f1881713a63f1429884bd2f721072470ca012dba240246ac323024e0064015897301de4c6c4f1956711e92126470920f05ae212446a858d0e26052c4b78027004226fc2b48a3d017e25c4058849f10d23e9441e876b094611ec4da48e185ae230490748d591822f02424d20f0b1a1c4c16b814b12de009c0108a3d017e02c47d296b90ed51fee4b288bb12fd0d0e298972685af0b5c4ab834312f224243fd81690a0e04b400c802b0aea59ec92447fb921205a499389088c8b212446a88ba868724243fd920f05ae23ac1a188f1134a0d24aea898e8687059c99c85072cf60d0cacc92cf11d6008400c80870b1a483c4b785c90b82097c121825d0c8a238446b84c3093e064cb8c48e19262249c47094eb126d23ae475920f2d0a25ca475d6850e26483c4b78167064223ac48088f7122a23d4248957d27ed2456480959d01be127c9fb48eb8692483c4b788eb132a27b437e82c10ad2127c99948eb8e26059c90783210a4655f4a0847fb92121c4c4af87fb122a483c4b7967b0af214bc47586f90a46127c2cb886b10ea4cc4474967b0a5e15e41cf82c72f361b5427380df021a01e44b248eb8a46280448189d3270e0b1c24b83b900f221ac27d93b7266204249a847fb8ff623ac4af8989241e1be44b7891711ee127c163897326a1245eaa6871d241e1b7c2b486f90a46164ca138da710d60dacc1d48eb922a) (q (ReplayFast.packedGroup 6 0x13ecb6252cd8a5601e49c052c789ee5182962c23f1bcd4af62538002a56b5c9426052778ab61574182516b8a4645aa93ac11f06764cda92bc54b0ab6119a924c48b029d485621986ad28fe505a908c49d2f59483e2458511286d47b6a2a9832a2d74d6c65151698aea05a42d45147a5be0aec9de5143858601dc1b992c5103e13ec27593be8947128c9e68440a25344a48a190b704423c9a8a1c21d043e3d7a894cf8121a2086c8d14b95837e3a0a41dc6990e3e15bc338842926a620ec4618b94a1a7026c2b04dc18b865dcc6e0491f8ae611d2353c6a7123d42b60be817f2579424e2c5827b04ee4f8c3689576a1173b1485f81cb2351421629293b4a09f248c90149ef924629644f78c4e9abf053c2c38d5ea087140c2828620a06f0374083502f87420e8c241814ea04f17ac7a042758baa1c1401682750da540862e3870b2dad04aea4e812a9fd706448174fe98a4616427e2d5f118513ca609383069dbb1aa438394169cbb396c0df8e5c9cb312e42d44e37896a1b02077d5e701dd386644b86bc9c270c049838306976b2e845da8671177537ce02592fb0b7e49d255ad0272fae2ad417090209be315d42d44def8b761714ad547598ab61d642454ded8ed216a26f5c5692af612a4a544de98aee52d26f3c72f061537962b6871f058e378e37c86df27964df26f0c3731036208c6efd2e1261e50ea6edd36b281120b62f18db9105a19f2585cca516160cac58d424d849a4d845ed4dd38ee248726e8c10306be527a6e0d67d26521f226dfce7f022936ee358963a9b73178c01e83ac9b5717e4118910908be08c432f927f03c6108a6cec5e1039639e26c5c211042a374a6c3c091037a08444ca4d8183223c4c81782112021352e15085149a8b17cc0f186429a8717cc0f18640846b17e411a91f899e7145cadd8d812a7e146428f8abc993b3adc74982e91d392fde395872d25de56aa55ad7d7206d27fe8c689ff228d28a635b917e93ff0ba489249e789525fbcaad429985323a124b9d50f0d05245e8b486b122d51e4e16782ee8ddf224439c46678a4614646c545b396aa12cc59b44d3992e10be1638a5a85330a6487843858a5a56ea1bed12922850acea7f86888533072c846426f899e561a136c4b927a5098633892cd2af506860d089ff1c3109462f897da849b0b1c9b08a3283cf0b2c40487e283cb142c286824d04a20aca0d0c44913cd06662f493008313062413781fc832f4c043e892a303ed00fe02381e5010900ce0f38194801300246e884cd099e00fc6ce8033045e36ac6f1819703be09846f0819904fa16cc1364199807e36740048dd1006636ac11785590aae16cc183419780123744019822f0ab2155c26684cf032e066413e827b05320c1a0ccc0091ba200cc1178de31bbe155c2ac8309032e08c46f68dab0aaa151c6d08de708da113c619819905be31141bd8de48333151c2aa8da108da0c4463741978012374401982311bda08bc6f181971be21cdc5bb80091ba200cc1188de1007e36740bc81c1039a376c6f586150be60914333419780123744019822f0ab2151caaa8146806700246e8819924e200fc6ce80091ba20664aa78dbf006606e40ea81df03c6376c6f08deb00ae181c1be8de707de245c3c98da503420a0414281971bbd0df600492371ba1066601f80091ba237c40cc838503be078c6f08deb0e220df46f58d9d0a1213fc6f3842107de317a1c2c0092d7637420ccc0091ba215642a381991bc20e146f585f32faa051a1c2cdbf001237440cc8de103be49fc6f384d30a1213fc01f8623084236742648384833300fc6ce8dbf006600246e884c9021606640dc81d503c6376c6f580570c0e177438897ff1bce197c1f1949a833300fc6ce810b001237442ab855509921424285927f1bce134c51481c11bb6090c12296b31bde122c55d8ab50d322a9a01fc0091ba257b40048dd1007e15642a3822f028d00fe02384c9099e03ba004c4c9099e10bc0048f151b7d00266e086ef1b7600fc0cc8deb0012376c0df860700b2564c6a14009885e00246f081eb01160e3c0cc850909fe481c024841b0ab2143412081651a8a05ba377cdc1001237842ab850b048e0e3c12587630ed237ca157c0492e1d07c62f081bf0c0e18da0ccc42f033208340048de1099207c4b038de7008617ac3778dbf055e37c498087d9106216ac02046ef92e610ba2d5c3e3011510be6ce842f1bd232746ce82431bb606f401a8bf6885f367401a842f0486376c0de8bf6885f00246f085ab1a9600246f081ed0dde066410685550a12151c6c38dc1085e379c6dc83e3098a130c245860f25e633ca6dcc5590aaa142428688f7087e05bc26081650492122a217c5550a12102c2f8842f0986183c2454d879b3a06f46ed86ef0aae142cb59876f1be5352e6ce86ef001237842ab850b1a9637cc1c8876f1b5616cc3b14d4b8dde00246f085590a1a352c6e0838f02de09240b24d4b9bd6367401a81cb17ef350c3e88da517ed35162d08df28ddf36743778de9018e36aa377c6ef1be5350e0cc820d1cf217a42f08df1055e37aa64ec0c51b752fde12582431bde58cc6ed46ef8b4237020ccc19903721bbc131419983321bbc0048de117ee37ac13181eb03ae367431a8dda97ef07b413149738992133c78a47d387de25ca377c0090b56378231acbf72fa1) (ReplayFast.packedGroup 6 0x32823eac11f0faa4ca41b08a648fab03ccc224543953a15d46fe8e010faa2ca42778b23165a2c3c50591af0ade12b4392955b2342230c2ce87fb0232150c42e8f65164a110c25d9199164217dc1e4807900923b123fdcb2909de46bc6ff8e030f164f342fa87fb23651f5654e8c45063e34d42ba87d51a760ca46fe8a611516336419b978319552a2e6a084bf234129863528cd90ade047c2a18d2a8fab34ec8c68cd92ab6230c931963f27d20d8453042eb9a6e2704175905a8cd715bc9f644ef964619c459642eb89de46bc344820d0faa0bac572918c85d746bc5cd91250d1208342ba8dfd04b61f548c682eb01163b143358a8b16220cbc56d807728ad2c46a5a8b1095172e3c505466b8cd64ffcade833500fa515a335cb8f15160cec53942eb8a621a942d1848d0cd655345988b410ade2d4c5a48b1f05d6150a5a9cbeb065e2c525a0d64f16812cc65918b2f2fe62c92335c66b19f210a45d08b5316612e869ff833528ae5784058807726f52d4e2b797930e7e230ca5b935319b913be2778ae5231a08ec3ea8b19a24a08647b24ae59632335ca378d3889df2b942774b31974234fa572cd1d0cea19ccaa944ef89de1f548c68ae504b62cc2572cbd10ce219ac5724b3181163b145a98b310ce22cdc03c8a1896632cc403c8a0e96a719ac3388ba1193519ae6c88d23065a33c2277c5750d4a19ac277918d0476091c3ea91251faa083468e8a9f0426098c85f81df307e2d4a277cb1919f235b466b8d391a0a13bc6cb4b1996522d5c1978b1899af0cd419d8cd69adb36446b6466b8aea1a94335944d266619c4339954b0faa4632a26c263041a1f548c6954b0ce255ac5688b59165a513450c556b863e2e846cc554b98e23644589832f164519ae335954b26674ccc68e86752aa731c46778c0f167d552e338867318e2096c18b8bfd14725b74572466b84c619ac10687d5231a552caa6cb1d165a0cbc5ad554b974234fc6858acb1b1e485c5da4ba186760cd466d47d586ce08ec124824704820a0489291b11faa43e4b2292c08cd7098c10686710cd6319c5d08b1315a22cec5918b41141e1c9434c82c3065e1f525d0cba11b2246341b38249048e0904aa5828123623f5487c87ef0d2a590a5d0cd23154a33c490b8ba0aa9708ec12391252c5e3f526c8c3350676334269bc9c1181705b482d4bf997f23644ae68d68953b05bc82d49c1a0b627046344a15953a285418f8abc97f334dc605867117f14abe2df92ae8cc7198c39a535399ae334ca24849326a5378e38f8cd51bc63362aa0ccd519b21b7c66d53b39e9a42a41089112a017415c9d9900a9a6f19cc33c8d669a430cec1a39066958b543c9e249198e16246254fcd21158a19e454f4d218ce619d45514d1d9a3a19cc33a8d209a3b34dc33c8d1ca24742ec7b18211224554fe3388c44aa6315cc119826c971f01e403b8b8e84d322e427d8268a8935844669485790ae5122a93c391071e416a41dc4931075547e25986beaa07552c7624d1f9a6a19c468f54ff8c465b1296ec65300ae1a7e305819f2c4e1a7a8b2c4b322c9484634c9210a2d70af48b546bf8c5a1afa911c6fd057a488a547c7b70fcd0dbe15e836f2f2113c636f862d096613c41d284650cd24b72162c2c5151e1c6aa68c66d10c122ee37e82bd0e2f2a3c38b46bf8d321afc44b811725c222ea44ac333112a200e07b8802a4a30dc4928979aa98b01e403d8a2ea96b01e403d8a2097d715bc5f554a9837a5ff221ec55508795296c068b04a93740bcada548f86d227ba6ddc5db1b753c5e10998229b730e443b849798bbe25e2127c5471e2d0256127809486171cbc1854d9d806a3672493c44f1b71149e00d8926812f153c04b41098a4e0422a45d7512f5151fe1f1973e928b12cc4a24863838a218a21ec549087951e60b39478a0db17848365217865a485a80bc49b202d51de41b8ce4a8e30b1c503504186d20b54b649040855701e424d8002835706ac155546195964dc4540545795060cb450d4131826210dc9a5544d858e18bcaf0881f10ea549cbc58714a89730c4ba88af8a88748dcb3f543ba51659f2a12c12d2fd15086c178002a6bf4dcc32e936688f31c2423c4ee38d323b8a247c429091d332e56382bb199549261d083a324912fde5fb935ea8370cb43e654118ce220f4769845127ef5e64b69491b85760cc448d448f891e50929f1c3612f3e60d49774ccf8662333a8a3c333228d4d162599344a79f01dc16181148b2b48f4a0d449189221654abf53cd8992543c3c54595a91e16529e5c52925994f163c28684a77f2bb45a284a316794ef652184a315414ed619783351635303e19a8c0ea767087c7844e1989421a646028e18a74712e4379539f825a0d64a8f5381847a449281ec5ed20794deeab58820a6d71a04b1153618ae609b273fc2bb1cfe54ba9a8c12904f54cde38483632cd9058e1b2816301fa053c095416386ca11e405e851302c54c7e99b931ea6771dc43b0521d86ba487299cd457266f0d74289943686170d74096830a9dab3b549c352ef8d5a053c977533384b62f42994c33101f61f32989c26b0abe51f2966c2bb276654ba816c0790936033265fc0f32db521be3b8902c88ef1af444b8899022e3b4c99d84768d4721bc28294648c7b32fc1eb863d0d4519162598645276e4b32983c62f2722))) (q (ReplayFast.packedGroup 6 0x18368d7860d2a063d940f8843f0062249c0f18225254918368d781f1087e42fc7b2803b0c1a249ec0b912485130a24055460da35e18347628f6503de08f47ea80c32a764682343c1ef2a75183685f85e523621a1c892860d006a17941218cc48d0f179411c860da1f206f4573447f8002067a0f4c41703d1112620b84c485d712ac4f1429192de1f7a0f8c291233207c42fb84490c1a0a448cc84491d1246a458d840d234207c42fb83e31eca42fc175820d04221a1c89291b1047a1ad47ea823920da43e2175c2912332112474491a9163610348d0804905d617847b2803b162e11fc3ce927d1cf207240df916321f20184bdc447f895602aa224c291233211240f88231246d11260f890bf1eca3b1422480c708fe4682224d0bf194a3b120f8c29123322c6c1f18449081a3a240f881e11b4119ee048864f1ffe19ec01c929683e346a48d791a10d6e3d9485f81f121f2030c59141f1837e07c4acf97f6889346bc14891991eca2c6c2248ec507c60bac2c689272342102c8d485db153a3f54ac091b10d62218c87c81d51b412a760608f64924f2cc47b24449a17e087c76283e305d6163459891a1081646a484580c11faa56048d886b12b410a461488ba1089246bc3d0c5f90c1b08c4884444985222e8458d83e31eca2c4422491a1082e46a4b0d89271062222c2f182eb0b1a20cc6dd808f236256047ea444988920864892823d01863f52224c9271062222c2f188332fa6024404791b10c1a4492148cf6516362e843d091af217e0a441088b9b22490a467b28b1b17421e848d78b17217e17ac1f182eb0b1a20cc22491a1082e46a45cd9125195646c466b8291037e2a72148c6530522061a66bd1b10bd63d9401e8cc59faa4b043f7927d260132aeac082451faa43e40df8ca78b621f440c34833807a4a3c1d647a1a17e00f41f18b11124e087c41987a1162e02aa5d0cba12ede2e847628f65007a2c6c1f191af0bc6113c49388311066220c3d08ca7041a0864892823921f2600c8d481c50c0e030431b8fd50d62094c8d84ca7818202ac7ea809127012e867628f6516360f8c85f8ba1235e031c8d0847f194b08448928c0b847a2a360608fd488ff2c5c175858d08fe46a46ce87d1254603047ea9581047a46c4b15912488ff0bac2c685ed2cd6449406084c11faa11fc5464ba1a17e3b14227821f11ee06f487c8b5381822c8e1218fd483d3183c0f48e5096372c8c7b282eb0b1a13148d08b1b13c52c5e048808f162d2cc60638ec496473b147b282eb0b1a131458fc0c723412c6e2258449235e52fc8cc4b17a7023f52588c44b089e4684560c40d23312a7612190f8951b090c8d88d8721f11f560df91a88c1b094c7ea4495850e4faa175c49505d618343ea8c0b04c51f561009125041a15d409382dd1bfe380c3ea82310f0a3d940a390bf012207dc3f7927d151a3b1404596990a6201842d190f9082e10348d49199037e061a546c2dd040244941068f65012207dc3f7927d046242fc6ce982b23511f56892820d235e1d1c3f787f324fa4a343cf87d507c608dc7b289271b4246623eac20d01163b143ea90bf0bca00d498047d5841a4ac47b29199012200c422780aa8c1b1254175825f0c1a096c5e086891a3a46ba306ca8d037215d409382dd1bfe380c12d8689235e2a748c687d50c1a1cbc74347d5a31a096c34491af151a570c306c60d0faa2b048b147d58502077c3ea8b0fa17e2c2e10f8f6495832af419a842d19312af6a388b04953b091c124824104763f548d890f9224a194cb148093255129deb7b8c5e938329dc506460d86d20b54bb69162892b2704175860d2c1a12523eac1eb03be07b40eb8ec5217e46a487c85e10c0e52a2306c2eb13821f5424a812706b202f410081291c25016e306805b033d29ae5358abd057633123fdc20d04c50bae17587fb151b05a482d47fb892a0bac546862518965f1454e87fb1a02331495c8d948ff729ac3fd4a9d94f62af45608a6b26e118960908424892b13048d086251ace12546b84625898246842568624951b059c82d466189ee1982545c0f3063e0b1cbd58c7094ef2a3454a4a619a2a40a46954a0b823e506a3fdc2d522c50bae82d82eb02da09743eac68917f246ba31acd69063e364a312c4c11aba12848d045438dbe5bea1a2d57b29fa0232175c2eb20b62a742a187d516062bec31a8b07068a19c48d78689041a12b4bb790bf0c4a2824130862f04b6280a312c171095a15bc33882c706ee207440f8821107a3b4c43a9331113a5bb4b69873f260e1b041cc85eb030e1b5c39186252a2d0d161948b1b161655ecbb488cb0d1e0d1231acafb153a1fec50c8373103e21d49988b59058e4c1c8b18ad903ae07ac0ef81ed21f23b1485f91a900e618d23fdc6710ade0dcc40e8ed32af65b4c39f8b1b0dbe14f42569411162d1f562ba87d5063e282c3fd832d18751fee61d918d14ae1f7415d87fa94171f545058a61065a341a530d18d14c22a0425680f306e6206c9bf8cf70d4a33941b0934d194d298608f87cd06c249e2505ca0b06520cb465287092ed212b434786ad280a33d4a438896941715bc33892bb14fe03cc1b997850f991fee1b08c268fab1fec3ea8aa32f8233ba3fdc329065a0cc465097690d5a092ca8e8ce88fab46343ea8a7701e6091c7ea80b119d21a941b08cdf269a) (q (ReplayFast.packedGroup 6 0x296c64986ed195e0c8c5e886891c062cfcc0698209cff05a45838e038b1a380a68cc2c70c5a01e425997b68b670f3c27b94ff08450bb6505830d05da16cc681c35d02d25dd4125871296ab324c583883718c116ce2178a5b06ee206c6498b07106e31849318a6d18f602c4c0096a70d1e4d9c61542ed941610bc2b98369061a34641768169024251ec955814105aa037c07685b30a5623fe7308e7f2e5d16ce47f816285db3464296842f0ae60c342d992ab0d1a258c2468a811a061ec45aa82ed166d2a065408a19303e2aba2d9cd19061a168409c87c92b66503452d8d030f622d5459b85b300f218b47674d039a0651dc58e4d19941615cc1868d1902d20484a3d92ab028255c406f8de386d20b54376842f209629e473f8a5a9a330c3452d8caf987e1ec45834a0b86d21da24c6c0f3141522ce68c86df131a48bc42988b3119248346f78caf259e5e4a66ad5131659234e469980706525f8460d82c126ba378c668856b19a93e5e5448d171a5a01e47cb42ab98860aac6234fb580f2310a7cbc49b1cd13d663e38ed318da11045e74ef98df2293c529932b14993a1e5278a532d3e292266dc42f19b539ee76984409ca31c7c56e8afb09462bf2709cb071c070c7c63746f78ade319a33bc2c711de207c9988875103a3b4c917852b0dbe15b473d937d1bde1ae439d971f09aa038c37d86f70e464d5433b88609c030b1c73d80e30ada1b7c29583771b5a1c5c40e881f0df61bdc9178ed310ea13546f7971f0e2a177c1f7872310c137fe21794609a470cd46ed4cdba6e230fa469d4090e3e234c7698def18912a0e597831f1a4529c659696f519b50dbe1948abb0dbe41941b78a8306aa29c26fec57502d25c5428385a49bdf15b4bc44dbb8aea05a4a0085a49b5b14ac16380f31b7d367618f8a8b18e22f645514d959cda396c10f8e289b2301dc03d8a9497332e645154d8b9b163ea23e0c56d0dbe14743e04d8b81823c926b6cd6d1fc6031c77c4d6d818a03047bd48638bb6218a549ca930182031c7db43eb87d635b26b8cfb504223e9a6b4cd691c6525e601b897881bb037413b4d6da3363aec1f7918e9ad33a4c1088e769a8b3cbc7af8e330fa63d6a6a0c57b2ef934e600d94fa9a6f005413b4a7d8af629f23d0d3190f4134560048d8b1b59341685b8f5f0422447a67cd0b1223208447ac4cf1a9e23c2266bccd71cc51a7e326869e888b144c2224ce9a23a58047ae4cdf87c6131266bcf0901823e5a662c05f24b532ae7318f09018e414a652c54b2505302e2a5945e8a9b1534a534ba19d263afc10c8e32973701e450e49d38966274a598c37f2a352c6e58d8b3122be06ec85b43eb87d646441f88eb896a7024441943eb87d20fac75e4b319636070c0df90a8963f5aec1c7813e85332c7c14c4b239fa23bbc10f8fa6836f5e5c1208def036d2c7e58f81bf038a39da58fd0b71d7a06f48784b1ba1e242340e490e29633467485a821f1eb92c5e2c59848961f502c9224ae7a8160592560d7bb07612a7617f86d104fd2a369d185032bf119ee05f867b24e525be28585570eb51e8631094de8cf7019405f460d82b605ba003d2a3000d0f261f184be8513181430590f083e30f8c1e44031806219ec3d08ec503e23d9458781f1087e1834018867b04621e8476298032352091414490f88cf7183401890bf0cf606e412290f9037e5a548d44927842225ba33dd0bf006218340f8843f0cf63b1454e91251eca00ec108896f0f3a49f473c81870bc246648d481ef08224bda33dc67b2342031c7b2467ba17e00c40f8843f08be46647b285eb153a4494108896f2aae5852018c1f1087e46bc01891a90bb63d945738a8d0372249c7628ac1234211a435b85ff24fe513cb8b820d0cf64492560c60d124e3b1454681b903e246bc7b2843f049608fc7ea9125011e0864b1e87f30f3e4a1c01e8ac101152a3630691af006246a47b2824521f2181c12290f904963f5411f91250c9e08645cb49279eca249c5464b1191521e42493c24b0c190a263e99198806346bc30681f10c1e3d945738d45124e183411f9125043202440f8843f00620a22573c1f11eca46bc21f90bf043e2a74c0c9124953b08fc30649279d8a07a420884689117010c493460d83e210fc306888b0f423b1454e91a915ce43e47b287d323322c3e22f8b1e95cf183444587a11d8a2d4c7b24a9d8c1a222c1189802911742fc4458a9d1faa08f4afb4a9da17e2a748d48ae721f206fc2f091b11eca00ec7a04ae7a17e222c11c95f6953b222c85f95f7047a3f547b280c101863b1434391a093c725bcaab9612911742fc8d881f1087e222c30690bf03e210fc11e8fd51eca2c5c01d80ab0f3a249c8cc845f01864682493d27d1b85222e7b29125162e221e329981512dd18363068887041a57b458791ae9113010c7a048878c1a46bc4438b1890c70fc443148879d8a302c7b2460da36246bc0f8843f0c1a46a46dd888711124a8c946892711163b140f0804713c6449496097791fa9278e0f0944f044a17f42ff91b323324a84b5d8ffe911746c40f8843f1b76222c3cf88871b4a278c3c890f893c707c421f8239224a3d9404880310155249e8d881f1087e36ec44392a31b4a42fc493912525823f5412190f9037e001a4b7c03b25b5249e0f8843f1b76222493e90bf047243e40df97f71ec9) (ReplayFast.packedGroup 6 0x1aec25984a10c46311c2ca96e91a190b1604d838b084e0c8c5e087eb024e13bc339872f0aea1614336852d28861a34458848d2d8e0b54ae882c48cdb109c09385750282026c1c5832317821fac2778673061a601caa493d90e76232c44e866d017e1ab46f388ce8cdb29fc33682d526ce1a3cb2e80c5018638a2277c5750b1a34ec5968a8919aa4aac532870f1f2d109e3f5838b013613bc2d0859f026a04e4193858d301e292c62784272b66258412d82da8c7b18f421984cd267d109e2c28c2f10e213243e4966f2e7a1b549ca870304d2275c945891f1642109c21b8d0f023e19ec25080b10e2a3f82438d80704d2310a277c38b09de604416d466db00e1bb47d144ef8716026c2c684ef1a762a245c78cd489df0e2c04d8327041a292c68b8a7f10e2089c11780ad119e1a3424696c70ce219b42778d1f19a23bf4783900913c6408a68bc09b0716292c5c7d2ab0716026c1938a7f10e2096c1258647171e3abc75686b11d61150e2a18dee99d719cc70c4a83950634f2673c5bd2b5d307e830905e97631a646234baf959e58d45bf42c59b2a0b147894ac5848e29fe7308f0701823e52532d2ab0972345c8148d2c92f7128462348ffa2ea3abc0638f5291631324562484f91fe285a38ac4a12e9e22c435c87150d62213a4b6ced31bdd25a66228a4b25563ed2467d807119d2586c0386ed1d6645dc0638f5492a7094cacc412b81fa04aa489c07916692416056921491ff2b2419d8a7e91774d9c9c1868f281d13c62b684f08f9b19cc6e587cd0a6e5e12391c6711da64fdc67546fb8dbe319a367cb351666244c33b464996722634673426d8b0a10cc13682b30caa23fc3c245b38e3e0cd407987cd06e614dc5d74477954a5a049a18a64858b03047cf409b81360da4186876912f60b142d081690272192423b8a070a3a292408f832d12d25a44c1e8a508a3b0da452c8769061a0c8c397859514a2128405885b3149a56cc3768a530dbe147445d8fe52ba2291a2d9c0b1094218b496c83d10f1a2ec45234477813625ec16285a10c9204e40b4830d08ee10fc47082c706ee207440f8ed3276e4cc468c944b2b6616cc57a906515fd16ce1638377103e4edc9988d1910ea2074769922f0a561ec46d68953186e01cc2b686df1bde4df439d84d50e461c8437d94d088ef026c4bd82c50b42192409c81690b3e0c8c2ca809b061a11dc1638377103e21d436795b30b66258456e89050cee2bfa4b0c2c706ee206c08b926301e6258425088c692c325b45e38e0118e51b3e1638377103e4edc9988d19103a3b4c5e189610ce619dc39d957318b111de04d83690ed20c345e78b0518f219cc25080b10006497cad98c830ada11dc347936706b65db416a86cf1851192609c81690c92281c52c982d149d19262c6830d0c920c8c22c82c706ee20747698967063e556c57a496798665d4457d46498d12530c3248377103a3b4c39d86d50f920774176896718da19dc633464998020b1c1768c6c858b25ec1b4809b0ed215d418682c50c920484a3e976d183e4aac0a080df1bc629645248a47149a0cac37e96d09bc70da416a976d06ee207c730933124be01e40888c1c983f0da404d830d12f60b1432481210ed251f4bb68c1f1b13293c5248a472ab60cac6c44c1f86d2026c186897b058a1924090876928fa0b54bb6857512af0c341bb881f12ae4cc482481410ce2037c6368111183d366e3768e612096497c36f93ac8c9337246cd92ab0c922386582898d1879192607c82c715f219244704d9b88b203e41638afb0d4f5b8457a445998da0be6582834518790b161b487691a060da43b4872f0646049c4bd85750b0a0c346e482f925561c3c6f18d9b0ac210dc0a082c50dda4f6473780bf294a390407c94c8858b10fc268868d2886115c22c8e5b2cfa399c6ca86d50d4e0b145e74dc9940e03e452c42f9864625eca6186891b9239b409385750b0a378c1f1969d09020be43d9c7b31e25379e9b382d49bc7497c07c807915f125ee1b4809b0ed20c34648897b14ae0b1c6f1816902722c0cc1687b118d630ec1918bcd0b2a19dc63b8c81205254626f1ca5719220b1c295830d01f22c0c090947d1a06309c61d832b0dfa4b3492880df17f5360621b80be9ac75dcc09081690aea0504076816299d720f476996ec85f30be48694595824e15d42c284b908664f4c23382b3073e17442ca470f886612e44b1870f1bda1d446754bfb8daa1f243dd466b8ce219aa220c71f16062f3419a837317f6206c40e868f24c64b847699407088213ec6358153015a02c4bf58c769a973b4c3354caf89424dfa607c35b1bcd2d565828c0f18792b569da8c05168a303c67a490b90421eac40d8ad52d1a358a04dc09b192d165621993d308ce4abca4b82b30bee165432a88ff8a121bca470c0791cc239ac0f6864685470a8c6a5489b91361b02176c4ad0cea242a04dc3690ed20bb473f809a812f0484397835d0e26238404b977481370da404d947b05aa0484217830d14b614ac2ba87dd16aa050406f88fe96ab0da42c285750992509419381210a624f342d2848d1cc25b1c03b8227045e3c1c8118f1720111f76a3d852b02420c349f08de28137296c5aa830d14b615d42c285312d3a32bc3ee81270e5e0c8c9e689d717a2510c04d8d808fbb10bc2c68b07063e1f746774caf861a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17542e684572cf64d2a3a2c7450e9d057604d97e50a0e04840b4815f048e05722cac09b243616543d687b31a262ca40f98d290a3a34d20f9c09b03e51ece04d85850f6620ecaf3852d026a04e4b3787c908ae0efca5889d69077026c90d8c91058e1bb43dd918305b6317403c81eb1dc91f769b986ed0f760b54bb691828f6715cc04d921b0b5204e462e807919220b1c91d8bfb0dda3b948c181eb01151a8e04d86a28e1b3d5c8bc80c31f8d126e058849b290e1c32367cb370d9e2b8a3d6cc950b2a0c34649871f189a11041918ae52fbe32423a7cbf5167235446ac89d11c011d1638f8a7718be1f04bef833516651c363d2902c8def2d6c6cc851d1afd18f669d8d2d0a3a2cb22cac09b02d25f94296857f8f76557a29cc0f3206114761e8849b0afe14ac07980b12052405ca19870d0a71098e15d80f70656401a0f9c6ad1519058e03c84b31dad04de2598377117218b4963881e8227517423340cf80c6491a04dc09b019e0e2c525409b819e0e2c2c6811304c6033c1c5813703e62bdc2ba852d01364acc0b488710d1a1034b3e977302c507ce09b80cf071607cc57b838b0a3a15d404d8113019e05a4438969d18a6311441d8c4683e70e2c0678c4c826f044c28e80cf071604dc6268af702d251ec1628c4f1892311460d86fd128d04de28e8113026e033c2ba838b01360c3457b8c4502d221c46f6969d091a3134338847317820c8cbc98c53188e1cfc5d88bdc826f15b437b4113819e15d41c5809b00de16143b4884f03e614b4959967b0fba021ca2d801f00c621e492386f50e9e1c243838703058a5cf453080df026e044c4eb86d510ad07ce067838b189e026c037838b019e14744278c4d300e0c342ca863d185e31246218725096607cc6f7463d8a3a0e2c42780cf300e026c62685950dda1da435c85750b0a0c3429892ab097a04d462480f329a614ac4ad895f185e2d9c31e8745010219a465287b28b2b1474067838b013601bc18683230b2a2f04339873b119a1eb44058c46909f026c35c80cf07162bda3eed5b302724aaa136c4b90aea09b23c3d4f724d2202a35cc57502d24aac438451d8716033c62843938b0a1e1a067c0cf14b216343ee83930e2a033e1c9884f0fba026c037830d0a3a1ae4067832311c1033e186809b00de1f7442783930a3a1ae463680cf179d1fae58286b9858e36b41bb881d103e21d4998860315f61ae425687232e41033e25680a9019e1e9c41e8ed32e2514763ee809b00de0c344ab4393909e1f741c58393140e296452d80f90b4204e428e8327149248c412d8a1c8727213c3ee87eb013601bc186895714ca238458283230b2a03cc5e78c790f9a12841c983310d1e4d9c6144a65858e36b41bb881f10ea4edc9988d190c06043457c86b901be56ccb904957992e36b4583484f8fba026c037830d160632446d68a568fbb026c2ba81690fd621c429892ab28f60e2c53282d528f65db404b8121061a1f744ab8d888fbb51ecbb6830d14b630ac64b8377109e1f72532c5750fd605a404d88712556025ca3d838b184e0b54bb69359187528fe6388b09063e32624b4c743066a0cbc5728b41162a2fac58e496184065ac23c3c4bd0f0d09b609a826c923f0cd438f8dcb10364b842c084fb0f9a110247fce7b103921e602f8063249921c609088710042612a438c121309634e4008801f00ba2c3a427d3bb103d202e25088788f672bdc62384a1016238747f28d810ac11d26b918a5a855733fc55c9741169907cea0f88c881ff15bca95883f10a614f4464873e813703fc04d838b189903fe07f81690716026c2c681f3301d098ea738c4e844f1ab4b9c848283e71fac07f8139026a05a42cf85a10716089c15b809b061a0b1415583230b2a4d9c5e0868f15ee1d24a2187c92b66098ca0681f28e93601c62886730e76230cc008c46855715d45258af70e921324b3787c92b660efca58847505551d266288c4f0a5630bc6248725098e15b46f787450cd24f6c46147458e4a131c2b686df1bde52f440588cc8a67314c976853310e111ce629897b08e503fe04d838b044e03fca3482c481ff0e2c04d8c4d0e920c8c427838b044e0adc04d858d0fd61d14162953f04661c247368f1301823e7c123824301fe57423a4c84f0d12026c1c58bc11a3a089c3f58bc126060b14bcf823f0f651d1666a8d3a8a675e4c5d892ed0e9223643ff8533164a28fc6694533985e53dc57b44738e3e19cc5d8965d112e226408b92e11da61d149f684f70a6615b42398d2490e334fc59681511a59213e955843f0716089c04d884f0ed20b14626947b149614ac57b8c4312d203cc259862d1cd2409425c8c46909f0e2c04d8c4e8e2b281c18f8a4e8e1f286c18f8aa48cdb5b0450244ef95862b245218ac7155a213c6754427949a2974a8f8a50858b47f490142278716026c626838b0136314416287eb02d251ec090838b0aea026c2c282d5119e14b4346848d044e4f34a9f96c6844f0b140b4809b07161faca3d82d51a060c9c467868d024216146b187c92cfa4c2c22b822713ae1d4c81a8c2e858b0e2c04d8c4d058a04e42cf85a101360e2c2138c5101360e2c1918bc1024e1fac2ba85850ce613bc3e4973d11621b3447f82d526ce0d5c96244ef81360e2c1918bc10ce61fac186980712c21cec16a88cb26ce2274347965d280a) (ReplayFast.packedGroup 6 0xdcc46192e128120ca4b8a8afe86e715bc38f93ed0e7a19e40ee42ab81365c9c283832102da576c155426d83e6163418f815301361bb413686df156509b604d816d2e4e141caed8b0683e7057463881f302ba054c04d816d06421bb4633952115465d0467741f382a61bb40b6809b03e66034843415386e6313c1b98a4b06e609b417a809b085e0dcc13682f502ba026c2c6830d07ce054c5418d3f2fca05a429888b287cf15d459397e502d214c4438974b1a21054e0a9837304da0bd40ae830d18a2234c57b437387ce0dcc52c444180f24e821b9c3e719320f9c0a9815d01360c341b98b550aea05a4438925d1ce10dce2ba85310d4a5f94648896906e62b5440d43e782a60f9c2ba815d013616342208c71063e286cbf28169024214b42988f11290a41ba220c15d0136163422084772fca1c5223bc52d1d0d11061868dfe87cf054c0ae809b061a0f9caf38169058e16345458b0926e22bd21f3c6ed0b1a2a2c220847707ce353c2a1908688ef14c4bf28b0888830b1c9b88cdb1bca30da1f3c57516b6356c0b488712e95054e0a98c4f02a6026c0ae858d04da0c7c1f3842fabce05a457b43e78b1a603cb5b86ed02d2421a136c15d1889054e1368a59013605740a9832304da325c18683e70d1210bc6388c150b5e5eba217c57509de10bc63c86710d4a16cc48987ea885f2ff448f8b3c87cf3244136c32302ba026c186826d07ce1a242178a5d0b1a376c19a84410ce2420c0b48714888311dc507442f858e0ddc40e8ed3085e31c425696d30e46353a217c2c706ee207476981370aea126c33586a518a90f9e52b858d15160f9c63886890b5e14cc5ab43e785ba225422097e7184d09b6191815d013616341868bd1085e0ddc40d92e11b3a1a241368a19153e14ca136c3e7061a16340ae842f06ee206c9708d9d0aea054c04d813704da35fc3528d5a84db0c8c0ae8689085e2f4404d92eb04da0b54bad8cba885b23fc477415382ba026c1868323085a054c344858d09e2128c63885af063e420c2a1c169161113c6344858d17a210bc1bb881b25c236742788c7116b619d4299c169210513c6410889d094211c434c933d12165ad40568b3f270632ea216c32302ba026c2168153992e326438f93bd0e3e11c427793bf01e602c419a8f5902a513bebf281690a0e4c9a216c32302ba026c2c6830d07ce128c638842d063e2c240b497e72b4d128e238858d0936128cbf297e70a5a14c4bb68ef889471c7c33698270946283a24dc71f0b1a2a2cbef83291ca25f94283971487cf05742c6830d085e0ddc40d92e11b3a365c52d830d085e0b7404d889504da0b545868169209909b6bf38b0683e7026c1f3415d8ae6026c0ae816d0b5212e490d81f304da295c52d8a590136579c3768a4d14a618b436f91ef084f097c323426da64a026c0b695e72e4e14141368427160a317c24d8c78884f1bb484394a50dbe31cc24d8c5884db4c9464b8b0718c2147463d41f38ae6026c0ae816d0b5212e4b938507064a0c8490d81f314ae576c21384ee83e715cc04d815d02da16a425c921b01365c9c283816d2bce0c94190857f2bb6026caf386ed061a421ca5281f303ba19cc8de83832eb2525cbc79861187a0cec6ac825f28fd07ce8de81f306761bdc6ad41f399ca341c28e8cf682bb0574525815d14b2026c90d815d0a6609b427881f3149a2314186862d0b2a2a042a18a5125b218b41e880b10f1a1a3cc0f979714bd150e2788a090a861d3c50945438e4a0c3455e85428b2b026c9b986a30dda5db416a9183294a4b6453c44f181365f940b481210a0e4e9a1b7ca97152a298c53a92d7152109b6299815d0136486c186836f0b2a1924278826d0d722ab2136c573013612e42d4953104d91ae65578d23156113c62b98a171432284425c8433247613c4509464995322a5c5068d2315291656250809b243616543248a1b0d7e285a324cbff14b9165654c8bff14190dbe299815d01360c348b497e502d2048425c85070a2e14b40af832906de2ab45578ab126ca2a9a1b7c30d06520dcc194881b103a30147698acb06de2b22299c15d14ad11ce1b08bf682bb05742ca809b2436192403c84b30a6611cc3a786ed300e3b94045863d26e6604231ed2fd058a460a299c5730136486c25c843324763b5c233804913a911ce04d859502ba1ae4324863d0a660c341918bc108e61a8e2b9809b2bce1a8c09c8731070918f62598079243634ec31e8b2d1a7e18b425c95f90df250e49e38ed70a0a141c5388cad056e597c04546498136192235cc09b2fca14b435c815d0d9e01e437698071dc91b3e04d815d0c93486c62142ad8dbe15b49be82ad2b510576324815d0b2a026c18681370e8a2c1409b80f3131a1b3c901937318791d3e2b9809b2bce1a8c09c872b07091d161868137160a03cc4c68c970d9e32643a2832318791d1648f8c008d9f01e42948dbe826f01e429482c7026d1a8e04d85852476579c29681350272275c22b966e8c930c3404d921b02ba19241918af9131a30c2324c09b2436057453b86490ae6161418683272606049c9b986a305aa41346fc81390b3a158422b835b2cde45b43678331183919260ae809b24360c3457c864906461d12324c98d0c925b7467147458136486c63085730b0a0c3419381270e8a48ecaf3852d02720e14b3785bf0b8e)) (q (ReplayFast.packedGroup 6 0x609419593cb148515c65e881370d9655744298bd5119241921c0cbcb17a205b4bc3876507010e4e188898c87233fc439b8fee87031bb40ee908684d30aec1ba41a98ae639620b5cbd126ca04de5e48137090205a40d48adc826f05acbc38a31178214b42b88bd1058e0e0431684b3026e09a48b2873711350e065e0807902d60f8c0d48aeb0ae2025c0b488711a063b9c731416b979a06a4296816b140a615c47288e31e0505ae0d4838107221be445c82c7178205ac56e439182d22bc21c0d5e70ed20e041f18dc10a5a59ec0d48f0315b90e062968963029e579c3b481a9178e19144a58f0315e106a6296858d07262f0418f816d2f0e12040d48bc512c60e04316839100f21474a1c8bd687232914a8f8a3a87030e4c5e081a92f0e14b42b88a411822213461341a987262f040b6848107c614b4b9381a916ba022c3238b61111a01ec1c88eac83530e4c5e082cf02da12041f1852d2e4e59ec2b880970e0603ac07695b7028a04940d4801f286a172a0d4c2cf005a48d40d48381113d1c0e04b813e87271fb44e980f90a5a1634b3d831f0e06252c6388a4501e60b1c4968bdf07262fd441b8c10872723b437a8392925b274c07c87ed0e06291416382dd2f491c0e093852d0ae2025c2c2872f06b60c1c18288b1125a2504381823f282d25067918384925b15c404b84c906b624b43979659024e3b74296967b26be4b4c9b983bf0b4211a23f6c7ed17a2163418f852d2cf616144a08a3517ca03cc1638be7106e2f8ca4584bd11da35545ea47ed97a2163418f852d2cf6274c188811f2ea20cb43f68a451472238c519870906c229041c98689096628da4e9d6dd14611b3e1ae86ce93a353e45ae499d9036208c08b930f2c39264e76f81bd2215257e4af800292d31ad435990d1220e06f476c49678d621acc8ee495fa26e433c88291e51b0e3dfa299cc990a662c124abcdb71bb1254e4a98ee904423eaa4a9c21d04363bda4a3c947043a086c78949479e0208848084945886a11aa24ec523093a48449c94925a9e23c62446c88d179d247e11f8913a9e257d4678490b847e08f49244909a02a420c10f8f1892071c7c27145438ad21c7c2a1873891ff241c484802c91c31524a4048d3a9da58fa278cc770d4a3172253c52b09e10bae17584a6919b484c9b644a793a6354c2538d6689fb1bfc27e9450918b1384b9a84c90e1216242bd84e1076656cc8be8133086e37a42b0872b25fd1dee07180e10ef5230e8748e8f038e425245fcc9b18560c0c58348b3a19e45e40dd9104912b19c437795d691230204baa485190a214441ef88b690a348a4245855d15cd1826428903089fb182427e487983763a0242bd0d522f6071c76f484f812e59c241dc4b329d120b62b494db14b90afea2082be8fd7149403b928523fd11be2378c6a84ef4c2cab1827684f334dc13c43398672508a3eed18922991c3e3878ac889b3147c26c46358c6a2d423d9cf8d0e6e3e423d6d70112491e362bc94788ebb403c5ba980919211d3e29280f3250a568a257c6550d5d0fee25a807b0c6212bcb0483fa8e8b52243b1473d86aa55622c7d1bf05c244da257c58f095e18c4ae0434d8706549a095c34d02550a16826903f050a407a399ce3f1eae07347c3473191da3172391c5050e0656ea38ad43d299e1a5434886dd0dae49ba389cf871eae1c447c846f7b00a458a367c71312a660ca0aec56902b91afe04b96c28d735b248fe42c5aeda0b12098c02502611a8e10c89028d13025cb7344918ace124213ac5d304e919b66d594928c93113c416463d837a26721c2c571070916ce05e814f293916be39994c68b2b14bc9dd4533866a14ca2bfd4132761150e4618ddf119914ce40d88bf24c64b8429b85352ce513c6164938e80fb18c403e81d089df3b2c53744e38ad23b52239c56909c504d62398135029d138ebf895a8897f01e408444abae762244b9d84ab10d220f4b8944a3a5ce23ba24dc5690322057223ec2c711dd11de1b1968a88b31b54968443d80f212c408443e7871640ca1b9c3890716421a0aecaab12e1054e259807910ea4edc99881091289026e1b286ad017a53ca04bc09702ba026c0b68df102a65c9c282834329c612fa1b7cc670dbe31b209ac6ad2f2d025e04b85750136054c0ae8585099248ecaf3852d02d204d409c973d2cde1734381872b0eb61d742b0847d087a008c00d801309c60ffc9268361020d025e04b836f02ba324464b8c4f14b20dcc22c436f812e0dbc1b9c6ed0136054c9b9847702ba0c8c344809b02a64dcc16a976d0fba530c8bf436f813616340ae8e130dda0c9c1f3831f294a2c0c338823323e5025e2ba809b02a605a41b9899310e20b5404b920324be3ad204bc57502ba05a40a980970136264c438837306de126a23bd8070c790dbe23b836e89370b5416288ce88ef5b24ba58a5b148e29249ba8a5286df0b5462196f718c2366c1b7442faea229321f3cc6d188a31bc4b38a4e86e705a49894325a6ae0dda155d38326a109b67668e3f089e3b820f9c1bf1d1d054e0a9809b16d609b40f9815302ba0c946368bcf190602a433c816d01360d0c0ae8f13199252e462f426d992e07ce15581f302a6026c2c6826d1576363c2ba816d06860c7c6a78d510dda2d3c03c88711dc90aae0f9815301361634186826d2e4e0c9418f85070556) (q (ReplayFast.packedGroup 6 0x1bec4ef41f9921611ec3b885c107f6173c3418595071a15942e986e9096a5434435887310da21d441287af113a172c106825b0c6619c4a028deb1c6e44ec3478653249207e412180ad0fde443458880cc8c67277c6338d7b125d172e25a80c9128612ac53488ef23e61c444ef459587f611ec2e085cf13c21a0c3b8859504b603244a497ae8b2b0e341fd89e113f2199caeb886b10ea27f449b980b0e350fee2e785c12d0e1a1421f8019074615ec1fd9253091a602c4c285d30b821ba42e4863f08f61dc48f78f91071a159429188d70b2206e4434922f1da616544dd89f913d2272c8328ff319fa26aa2cac39f23ae177c106862d106623dc04890db044a44fa2b2c5650ad227b21c6c5952d0e11ec4f9838d0ba6170437487710b2a173c2e48685045208cc1fd88d12be647ba2cac9db13e60e344fa847b0ba6170437485cf13e21a0c3b8932e88f711ec24089f3071a09742e985c10dd2053c2e785c90b2a1a14af784b723d1165623d848113e60e3412e80c90ba6170437485cf13b61a2c0548f8a890327d412e80c90ce627c223dc25d0b9e1704342898908f61d9c28c8943090114662e785c10d0a5a1a24bc62d0f89123e3e589f688f709742e785c10d0a2624064814f091e57bc23d848d096e125c33989f713d226aca178725062625b443444978ad2125c4fb89e913561f2ca1787250ddd125e24b89eb09de26b224bc5690a4616444348ed314de52ec4d2448f84ba173c2e08685003226244a18481071608da240c5d30b821ba4c0591f2877341ac2d091ce846f0ee411b4431824205a419343fb829e0e7c1d1857b2a690fd638f91468773097c0c94327812e51b2134d6b9019108de485813683bb053c1cf83a3286104de11b8f1b019309a4064830d026e28c45df8bcf0a4a0c9c5e08bd10e4a4e1c239815d10d61b540ee887526622f34a6184e117864e94a664327819209a41b4832686970ddc24f899c84d304dc0648bd10ad20c845e0830d14623004b3a8bcc82d7049c39785791abe0d74c09832126825aac09c8722819328c40648bd302d60d5c134428faad208fc9b3416b977e09a41478bc1077204dc2928bd1270e21ac9db886724c605ac07994f7023e0fd40a680ad026e2f442b48709069616346018c0d2e52097c536843316ba0fec5f843f581e604dc292828f17822f449c3886b26624e44a66428f977e0a3c09b852517a23004149d2e5270d0a3e147832d177d0a3e1478add077204dc134852517a24e1c1888873104a0a4c1bb428f84d203245f68ae1051e0a4e15b82c329ba4cda147c28f10e620947738376851f04dc29283f484d309a45e08bbd051e0a4c218833106562b82218c269177a0a3c1498bc1026e10c415d80f7026e14945d942938772049c09b858d04d20a3c0b78bbd17820d6ca84826509021bd45e882bb01ee04dc292938710ce21ac9b19331052654bc19880df15da439ca758bc889030ee4397812706b60c1c11f94ae851f0ee4147983328aa09a409b858d0ee10a3e1348bc1177a04dc5e897cb177d05de0b98177051d10c657097cb17a10fd69c38bd0862f15e49dd426986d204dc29283f504d2059c18b8adf0af22f4457693872baa21ac2ca8ae287eb04dc2408268877303245e9426997a22f3c09b8525270e21ac998813f01be04445de40c987ea04dc5e780c9178225d451840c9826e0fd45e786f904d203245e48a3101e65d045df95c901be10c4b8d893307721b545e284e1178510c644694cc86e30cd41b8426984d2172a084c52500f212c495b886b10ea4edc998810923f50fd656e8269946209a40648bc912760ea60b381212ada053c781426997a22f045e782c70df204dc29280c9179215e4a13938715de0ccc435893f12762ef45df8875276e4cc49c197c5016a5e6c05c8bc70daa127cab784bf1785093629291470e9a550a064c0c907520fd4967824d178204dc28c85650b26219c970826914665a5c5e8426981920ea41fa92cf04d10fd656e824d1782032407c8bce87a30d4c48c92d2819328c40648269826e09345e08bbd0a3215942c98873104a0ccc13440c981920ea609b85190aca164c43392e1049a2f045df9677179d03262e597c50c6628c49c180ad026e14642b2859310e61ebc4359331276e219c08b824d17822f1c5e1893d12720324247849707a2583c03c843107ea0ea460080ab26aa42143ce80f50ef518ce5188bc707c64e0c0568137093e09345e08137277214642b2859310e61ebc4358875288a1a6c34e893d12722f3c37c96c52f3627440dc86e08b9704dc56e8481947a2f3a164c5190aca2252126c1370aca2f3c37c8a312b4621ac43a825f17a22d74164937c82d70d2456e413797962f440b58bc102da12045e781370dbe15b42e580df049a1be449a86332999172e5e5816b178215c60b6870282d705ac5e743818492526a07ec0fd0b665dd2126c24d17a505ae1268bd314620b1c5e58bd1026e5e740b5952d27a2037c194833307022b84bf08bd4870315d404b81272502050a0b5cbd1065e0c440b5424d94622f2c04b8571049a0d5e093872f06ae4ddc9b3424d97962f445e7813707022f0412685cb2ea22efa2e5c2c715c20c44b6f90648ae32f2c5e88bcf07022f041268add29162ef2126c57517a2025c681812102d251ec2408143049a037c2b88be917b6) (ReplayFast.packedGroup 6 0x26c0438c890aea0cd4a0396f511b230ec3ff835326da309c0588c1709e109360438c89012e05b42ba8a572b6e30ec0ee8c952e8232420eec08719120774626876504662c0c64897270686295c2828c5d0a3a538c63b41dd84662c0c0ee8a568467021c2188c8883bb026c1ad83611876309c15d96f31925053604d8a571926053464a8c912ea20d6c61d414d8e86282a04dc087191215d404d80970b0a295c0a68c95066a324c6e580c9046630ec093824d1c1e46340ee91c70e6e470c132941d0f92400476d95111901099652b833501e6021c64480df04ca31dc3528c5d20621ee4b678c9083bb295c0a681dd1929099619a8087191202c4424936d18ba1f3c90d88db18d61984a03424d829a282a119c71f066a0c4440693fd2de6450c1328c27056e4c545b941dd8daa559c648414fa29603220a6c14d1926295c04d81dd029e30ea0eed7511921053e397914b1b9603220a6cc9314ae026c1968c3b2d72324423e80c88137021c644809701360ca40a68c4d029e32540ee816916060cc41968c27051e30ea0eec14d189a021c6448c9103ba03e406f80b9160507760438c89013605346268a570652207c998811116fa309cbf08b02829f021c6448333066a309c9a18b02829b026c0438c8902da15d404b8431064e56dc581855f18760cec19b8c9527e6309a04dc087191215d404d80971036498c05c8b0314ae1dfc9e040b98aea025c0b495848137295c04d8c4d1922037c40f93312a025c1a04dca5701be021c644809b08622c0a04dc81f26622df46484087992200640438c9501362c0c0a68c4d14ae14944be82c7049a309c08197c506be5f0c63b80b9016a127c2cb886b10ea4edc99891fb0daa1eec2bc956f097e3172043ca57029a3134648814f1606021cbd38c3a829f05346268a5719220b1c292857d0242109463b849f0b2e219c435936310ea4cc40a78c2701ee044490694290dfa57549d58f0d01be1b540388c5d0bba4a5464084c710b20f4c31b887f1b4a1fe40cf8295052e0cac3cc414f992605342c6870906c24cec3568c770d1e32446268a570a4a15a446093870ee20a2c581886710d240e461d81171da602b4974984309221b543dd8c5d09c231aa0a6cc93029a2c0cb998a5706d2324407b858d08de0b04a7586fd2baa1cc4640414d94ae021c61d811f01e6149412e80c9192615a49c3886710d2498c769814d29ee50640568c7718d6489412f8c5d16e61ef4648409b810e30ec19d8c9112d6295a043c087192a026c649832106d216346488767147a11bca13857b065255841cb80df056e4e1452b4087992615a404d83690b1a1cbca6a8c91147a11bc2bd956101b65a84043409b989a230464840878736516463b402b8436427a013cc6518f20c7c57e40218646032200cc09b2bca17040158027130a026c2e487712cf614bc00c82eb0c7e13144e78b8713f1006604d839f003217242e080210a2e14bc04382eb0c7e13148ee91cd1dae40bcaf983ef0d1e270c1ea89ca8057009c04d814f2bca00ac0b780bd013615dc0a780272bca00ac0b797b5024259ec2838587074205943ac8359099500ae04d85192d0e15dc013898500320084119814502425daa013c02704ba026c00c85cf0b921704010967b2bca120447c852f1392021c342863f2be601e476c402791d2077404d8579073e0064015802700420b3c4359331071a5cd427380df0a7223fa1c6c8b501350b3e167897113090b3e04d967b0a5e273c95b809b2cf614bc4e789010a0e261400c802b004e0084433886b071a267c1a48921138a24dc16783a30f2628021d1d4e52dfe26c21c6c09b2cf614bc4e789012baa26120fcc31308e5077604d967b0a0e15e42e785d30f1a4c8c39a97b48137053c04d81dd003200842ba86a5010e17042e4863f03f2123c1d183b900f20e3476f849713f90ee60ee814f013615d435287c513990e360fc83a3091e12cc03c838c8747212c47e438d83f2053c04d81dd003200842ba86a5010e025c2e785c11dae3b1425c87370d063b820fcc14f0136077400c80210aea1a9404385c10b9218fc0fc80970ba61ba41cf91ef1dca475c8d983ef139a273c46b825b862a08de12d80c883bb08dc2e085cf03ba1a0a11bc237071a4fba11bc1f906d21da404d894d012e174c2e086e9029e53bc11b83a3139627344e786710f8a574c8d6831113490e8e04d894d03f20da43b48237073e574c1d189fd13da27e431683a7094a0ee48e443a383f2026c04b839f07460c441fd8671269e464c1d389ea87f7026c04b85d30b821ba41cf89e9091e21521d1c9ab135a4cb44d442378b82026c0a794ef03f2025c2e986e913c2172c4ef89dd138618b48d383112ba6269a0fcc09b029e0e7c2e785c103f226fc4f6825d019208dc34589e113f2252405482ed1ee612ec1d389ce846f026c2e785c10d0a25320fcc1f90136025c2e080190b9e07744da8683046d07760ee809a83f310fc04d80970b8200642e78683071a07e411bc25d046d0e3604d814f074612ec90f824b205d07e64de89b713664cb44dd409b88f6026c4df89bd136e1b7c1fd89b50ba6170437485cf0d061dc499789ba813716541fd838d0aca11ec2e985c10dd2053c1cf85cf0d061dc40fc89f713d2123c4ee85231182475c8f984470b222474435809b10ea27ecadf88fa8b97)))) (q (q (ReplayFast.packedGroup 6 0x314c4608b0880b7148c18687430212016c1a59387284e21cc19a8825157a0dda084c32104ba148c1868109140e2c1c57a897116d207e443586790daa52949db933115f615e4270843d15f1042619086f9021230fcb7a8a5a82130c8412e8523061a15a438f8971115e138c0ae886b14921b54a998679276e4cc42bc8c3309c210f4618405b8df21d0c291857d012e0c34628895d12b22bdc525876b0ad21c7c0798a3d2b460c0c6e784e302ba219c4358c1b02121b5c36e92e110b24cc4826945109fa4e44491864d10be06943ef805b203d0426084830d069a314457b8a4b24ea30ba084d2fd06420b6c15b81b900420c8404b830d051606941a9813d149631446278c4b18a6066c38f87c105e609c462481090e7a126a084c579024e00a424095070212310a09ec09706420a2c15b8021061a04f46478a551916323438f87c10df214ac63f8cbf16024e0cbe280ad18ea10b4477871718d2208436a84e10f5640b462d413d812e0c8414581a5056e0084186813d06961c1464c8b050a660dc2382c30d11822c2438f815d094719cc04d434b960e326c52d8975192d04f618693832f8a02b409e834b18f504f6a348139027a025c1a980210e0a09cc67984a3270d1c1609c813d0206025c18682b506ee1c144118cf327a9066e04b832105161dac140830d18a2313c6258c530f824f0c62486d5033651a408181391d3e0ad20cdc321012e312c628856914960b7457b873d270a40fc80f87810e9e015c94f819a8e7b0084190830d149631446298af70ad2301cad18c4510d219e46a546378bb6181c0e286368b2f1b04b0285968e63025c5358c4a8e3722fc52d450182425a22106c20d0a011c0e10692be8647083419140c992c2032237dd5790191097612e80c88ddf0834a4b46e9841a2c7a002c20d00091b9e1068bf88dc30834957448f891e0322365c20d27891a769cf80c88d370834964468b841a4c5a159c20d05651a161068bac8d030834a31467f841a5aea333c20d24e11986a0a80c88c875bf4064463f841a1f82319d41d0191175e5cf80c88bab0834a3545d3ac9203222e8c20d2985173e10695ea812b083404a45cb841a553a2e4c20d23f11706106927a8b2b083493645918cfe0322118c231019106360c680c88633083418c422f845e0322112c225019108a611480c8840b08140644203840603220c9c20d0325082e106820a8acb1a04064453987a64a4a28ec8470191146640083332b151406b5d813e89e33b1474c82151c7d13be6c88b9887a3458438891a2800f3694003401980320f42273c0190dcd137600c88508257006409541b7803206da265c0190f41131e00c8a7c898b0064aef449780322c5a248c01915cd123e00c936a890300646e8447d8032527a23dc01917ed11be00c940a87f7006490043e7803225421eac01926950f4e00c96d48773006491a412f803204ba1d1c0192b590e8600c9340873f006498c439b80324c821c6c01925350e2600c92328707006491e4379803222da1b9c019247d0d7e00c85d6805b006401643438a46353c0fc8c4086770c4c5b243238b86514a185ce2b037638b2147cb19051e08741108f2485d7215c17581c903963ad2175ce8d215d080610080c8849b08fc09b4131803215ec098423587c6190a116c5f51a91057e00c8029183230b419d8f0315e5021e12e808704be57aa043c15f010e0974957974707160e2406480970616196c98b837330be320c6458c9709de0c8461e415f84ba4abc126857702be5d841758685246e196c185415f849a15dc264837907160e2412e92af019208d411683230a02141c26e946302be0c8497d971106f20e2c1c4906706e6617c7e24323aa1e22c4342865b12ad08b611a822d06170e2c1c4825d01923c6480a821107cd0bae2bb92ff09cd0b3e46188eb038221e214bd0a304363d0a149c293217e3cb411090d885270a4c58591ae852708741494295a02a083c819409981325a22149c21b1f190a3e865821b1ef10a164a3900a84cb414c1108f0e849b2eac12e809b29865d62109cdd51bae15820a6c4a1095a12d46ae4029805205344ad41dd824e09320a6c26512aa084c4c5832f03ba239c292814d0526261a109c26512aa07741428213120d0a1614281dc8427084c4a788e72f96261a132c1dd04ca241c142c8c1130509964c381dd02fa05fc185898b11ce1c7c292938710ce21cc970882525be253c39e8355064660d406482b711dd09360be817f181d08ce9cb8ca283bb07744bb42138e1205ec0bf836302060ad20eec1dd012e08cc10988e7130e25544c183112ea2241c0b4947b208108ce397965883bb00a40ee895a842700a44ad41dd92ee262c0ee890713065b7447341dd91ce4d0c4a792eb130505364c182c711cd00a60a6838b00321744014814d0706005c01285c30baa0de43bc894f071205ec0bf8284829b053412e80c90ba205f40bc85c30d0a2cc20a6d0ad12aa097406485d102fa05e42e1817f029a077417082e9214e084c342910e83bb42b44aa809b04ba03242e885c3130e1a14339970c829b42b44aa809b130e097406485d102fa170cb33409b813608cc58140879902021c644809b1606295c0ee8c95192602e4b998c9101be0b04a96409b94ae077464a814d19221be404d8c92829b09340a68c4c8137077464a824d189a) (q (ReplayFast.packedGroup 6 0x55d40288d730a4a147c0458141081a1dd46c1414181161a3c1b494ad244215242ae816f02810146347808b069a022c2ba80b916962d14028977924850d3620684bb2cc235ba1a5c0f3066a0dd49b7881b103e15049709331309e160209ec21102790d0e10889e2836f09140db431783be0c5a19fc1c309290b5636882d48673010c6e140c9816e0322139c3532ab20e0c18285af04e60d7a192c17f0d9a0d7a190c3150f9906de0bd81b6862f1ba412e430d81e60cd4161837526de206c40f854125c24cc42c084eb279d0bce18a8c4e85ab0bfc33142d39d8a3b9439b8ee0855b01ec95e428b85a6068a138c653012607fa089d0531e1e086c80640cf8ae60f8c21984b9268a044c02e80ce84c7202c3d29263022e52620fcc0450771069689a8f3d089e44ba0cdc10301b906461cd876282d70fbc1f48eaa82bf184c247415d89a25d1a09ec03b0122249c3ce879b24fa4a8c73c85ad03f504e623092f8825b1c2415a4111895a026a084c39f282d021e11e823b2ee9016ec0084a111b9008602d80971916016c04b808718960084580816f01f1008604b805b0212614402d8097191a025c02d80871896026c52a8109015a04b441087ab205a316c0108c39103a3b4cabd8c69061a1484647802919161dc408890652626231463f412d80b6025c0438c4b14aa0c3409683768043026c04b805b010e312c0108c8d0ce6128452a830d19161dc416383250d1e1a6490e8c8e82230c3402d8097010e312c52a8c2506561cc41b6881f2662098c62d852b0dfa0ab4088922308b231fa096c2c71915042602d8097010e312c52a830d0136042409c93df184a1cc407b812d00de04f461c8021191a19cc477881d103e3b4c998873b26aa045436a8c5b0a3e4a5463f413d80b6025c0438c4b061a04f2096c05b012e021c62593df184a1cc4186812d02ba30e409ec32b06da207c998813c82bb016c04b80871896295404d93df184a03dc398830d00423234339968111de323c40f882106ba4c7c998889d286e1a3c9aa85072cba1aec62d862302bd04b602d809702ba04b461c415d80b6025c0438c4b061a4e0c6468c252d02323c3b89338825b025c02d93df184a016c04b808718960a04195815d19165b34096415f80b6025c24684a1245631d20aec2d51f8203047a7413d812e016c52a94291915042602d8097010e312cbba924502063094186832901361cc41b6881b25c2042461c881d1da604f4634957b191904f604b805b010e312c92280f114aa040c398830d2eea0ca404d836d103e4cc49aa8c5b184a489463a88f3025b0d946474109812e016c0438c4b06ba3234b4b8c8e810f025c02d80871919016e0ae8271189e09c40ae805b18a60c34628871f1b4e601c08482f30279016e138815d00b6025c0c8813d025a10946238c51093e57ec435887502be05acb55828b18921bd4162937c832309c40ae83168213052c0ae810882bf09c4627815d8642016e1a5805b187e021e12e830d010d016e1a5825d061a016c64b8087813619cc1a680872eb1016e02d834b02be04f41a4816706a24c8c97e881701ba05743a4903482bf0d2c0ae8a5b067e4e2a0aec34b0a46066c12e405b86960974186815d034a064402d8c991936148c4b88b6908e621ac33c86d51a9e4edc9988c7109c215e4631843d1059016e0c8834b02ba06940af815d00b506460ae8c3d00b631020afd637192d05761a5834902ba30f464b8c9918520ce452c415d8696059c12e830d02be30fc620871f032205720afc34b04ba00a40af8c9b07520d0a0afc34b0692148c12e83a125c6224c0af8c2b14f207e21d0c34b00520ea4642434b84e230bc1a5813d04e2313c1868c510e4a0e84629966505e631221d0c271189e3144291830d12e211cc43586d5300e4edc99883a1188612c42bc84bf14950e862bc8a4b0a5e4a549dd813928f6306a1a5c271062f313c0a58108860714949d44271860604f41388369012e0c5c1a58331066a30a41458c98869709c464b830d0ad252cc2928a58862f09c464b8303027a30f4196983914b10c0e1818271061a320c18b82b71be90c5e18b836906960b14782948e869709c41818c83061a37d2181c27114b2149418b830d06ca0d2c08197c306e20adc181437184864cda1a5c271062e025c0b58c3d14b230a4be58c96862f0c5c138830d069630f464c832f1bc10d2e1388c96862f09c464b827119321c7c2b4802104e20c3452c936910d23b4c251873e84e30c341388523060708cc04d4271858e0c5c52e827114920cbca138a5a84e30b1c181831714ba523c1b482c5056e0c3401092cf14b612ac09c8271149e5bfc36a86df09ca294a18bc30306d20b140819653291d0c0e460813c85e700a41d48a4b0a4a0c3438f938710d6138c9db93310daa0bcc60d958d06520e8409c92951886575462742f38daa00a41d48a4b0af20484a3397c50272311c94a849f188612fc6274191902e0642138c523120504f60d28097027a2c020d2c0971602281c292832115ea0974583819b861a128c5b4413d960a0426084805b0a46025c1868c51160e326c52d82c72a161ec4615828b187d04260848a07149628f46e4410980b604244b8886b266204f457b8a3d01e64e445b39811012e0a2cb5582d518360b142828317119d04f64b88873104a0c3416383768213) (ReplayFast.packedGroup 6 0xaae1558e7d09a62e5473a44d3839623d21b4ceaf1d52113c718435787de44e217ccee123a647ac7c6910d09da13aa0f2c1cd23d5025e0258032804f025c9a1843f0b1a079418f8a07157a009a0f2d34314b2026c21f81e5004f009c2134097a686026c04b858d06d20d5c17c831f303a2af435342f981360be452c4369960e0c7c64b4027812e0d5c04d81e526860da43b4843f0b1a28fc2ba809b09a62c1437c88b915f21a9401397f3160d134e04d858d30a60c7c5ff834b0d1e31e4a7a925e83cb4d0c2ba84ad087e025c15b948f058e2af428b835303ca326419a8689046e0c5426941e5824e180c9b39373040e079432e4517a6862af41638c3d0726134a27fd52918d9109e077858d147e19fc1ba881b09fe539421344ff960a5b3457a442794925b7461e43c3813612d4259897b2f2a312a147c021051d0e2e010838a8753555c980435d804244a2127d539027d05b62fa8494828b333c5ad40ef812e05b4127857501de09742c2813f028a56dc2e4835c868f01e43c340ef84ba0ea40b680ef108215cc2fa85ed032616a425c85a70a2e097490d809b0cd2025c1e1849b068e4bf21e1d25f18be31e441a825f0eb903be0b6819301de579c2ba86ed084e1802077d5e70aea545404b975d078603ba213c1932a2a109a1a3c097032609742c288410ae60d1c1c785a709fe0514adb835c868f025c1a3816d072d10f6674843d0442085c79e4735985e0c4c62845c1a4ee1702367d2650289025690297750d9e144c04a46378c6e34ca16ac26f05a91cc611b82d08ae32fbc42286b10ae24042275c5df09d50aae73e81c905551c9e7bc8f770d623dea38bc5490af64ad2389cf9d1f421ac47cf47058a4a4cd237ec91722cd1bde0f587fa8d6f1bdc35b86b521ad1bde86586b121990dee3b2837a8dd30e7c3b142a5854a0372371c03d0bc6113c94c46df83264bd236ec0211ec91b5e01091ae89d70fbc30384eb0c711aee38586210a224082267c1370b96133a096c3b902591a5632b873481df025c077813e8947128c67c467fb01e5abc51f46799c1238343588e0a85ab0b542b046639eda3da43588f6a8ca3139cba2802c828700840a14637947a2cb2301c35b2ad1173e7d280c31e3116e606280c31c76087471545afa19e086c7bf4593963a28f4683410982fa082408443d582f6591c1ea45819c620854748457da2fe08847ab4571839606fc7454541838a401229ac76b05250db61b693b28a670ccc1988ada8a430d64adc44fda1aa42540e28e808557070c0e68e7282cb0594155819a89f700847a644f98fce21943ef882b07de404c33a863689d7220441580a9202513962ef85dd0bb647421bdc25d06f60ea612f867f0ae10dee27584e5012e0dec1c7824d075113ae0b6884104ba15cc04b85a70a0a13ac2fc834f123e1d82077c0ef02460c9a276d1f30e2247aa275cb5f0e061cb43ad44e5869e05b442744e3806a3d02270c31118611356010905a888f059c280439783260e5a0d0c1a11b5e36cc2238db085e30bc418d44cf846e5552141c021050512ae2e78230858332b41608a88828f051cb1684aa8963064c3b844ab828e10b611b8da0813b0274016422f804205120a3c4c9099e30242ac85090a8e13fc21684210ee608bc0a3442d8ab2151cbfd814686db0db410a842c894712ac84d821b094512ae67c82150945129e0c98030894733e479d820f1e41126e37b87130436109685790db0e22435214bd123052e08541078f2a866f288450f833714050e560d9862086db0db47a6438b8d6e1ad4212416b87e205ac8b740d9899e0364945420d87be02ec242419384be0e541c5825d041a064c1068395071609744898d470af65a24adb81250d09125632d8b5e890306ec7a04285a056414c107900c841b08341424473a2c2070c879420d84be0e541c5820d04b91166025813e850b0e541c5828504b90676143819d059510f67bc8215226910d609f9689008a0e221fccd7107f1064e09f85f90096064a1d4c7610ebe14142a585a6805734140158215075110b684b8f370436444a212cf892356086c86b43f99dda3ba41078eee8753083c79343a1842e3e321b6cf37041e3c721aec55f12261a6c142402b80563cfa1a8c02112250d364a98b228677175409f41d396e22b345b18b792a462dd20e8c33b16ed073e01095b682e30ee49d7802c828331ec1888c3481eb0ccc1ba881b10464b84987954325bd038e010814681a70c541878c3e81670aec9ad40a38f4a32cc3d3407d886a0d7a028d39906e9002e16183751036207c41192e126624c3c0a084ed09f61604a0385350b263234161837510364b8440f9331028213ec43a800b094e026a005c09b05860dd440d92e1103e1fa49db806f2662043406f881d107a050427684f909f603dc07a85810a6a01f41f187270e961944a0380d310421eac91781b92aea1a5402880e3014613540e786e302e222940058da50f46068c05981d10d6a03320e7c5e90bba074a0b8c6e3069a22940e781710b71028e328839906a21ad435885df069a073c0b885b927ea21843e894ab01464c021a8c39903a607442f5834d951e068a03ec5810e4e1d2c32882c300de026c34a834d0c6201f41fc81d303460e642f58a8e869b02e459a414180de0b0c08680df0372180c08a809b09d61d2ca0385250a3e))) (q (ReplayFast.packedGroup 6 0x2166010920890af0084bdf485580425e02429c0212f192146010931a909f0084aac484d80424552425c0212d7d174e01085d2909300848504847804251d2422c0212b710e8e01083a2829300840a448358042368a416c02124cd0e36010838c86e700841b9482380423cba410c0212119205e0108f5e901b00848784807804243da400c02121d51ffe01091968ff300847ad47ed80423f2a3f4c02122b51f8601091848fab00848cc47cf80423ae23e6c02122351f2e01091408f8b008482847c1804246423dec02121d91eee010918e8f6300847e647a7804246523d1c021233d1e860108ec08f3300848d2479580423d8a3c9c02123611e360108fd28f07008482c4781804243d23bfc021214d1dee01090be8ef3008485d4775804242623b5c0211e3d1d9601090b28ebf008473b475d80423fe23acc0211bf51d3e01091868e9b008472b474b80423a7209fc021027d0c1e0108306860b0084182474980423ada39fc02123351cf60108ebc8e7700848d347338042457a38dc0211d851c0601090bc8dcb008487746d780423d72353c0211c651a960108f088d43008485a469f80423aea344c0211ff51a1e0108fae8cff008487046678042438a32ec0211d0917be0108e628b9300848ae45b780423f3a2dac0211f4d16c60108fc88b5b0084777430980420c22180c021060115f6010911c8a03008486e44f98042447a279c0211e7113ae010912489cb008474944a78042392a23fc0211f7d11ce0108ea4888f00848ac439780420e5a1a7c02123410d2601090f8867700848b1429580423b120e8c0211fa900c6010803104ba129c095cc39010f0c4c646403183260084043825d02560c4c018412b82562bd4043825f0ad209741a4828d03a2026c60c8701149104ae04395370042097404d86732106416c420833b01320a52043ca5b0326021c0a58c3f27ae04ac64d8d210e3504ae010808727ae0a3404d80f304ba0d3c1cb825f056e1fac0e84099804202643424087804200a40438b0702ce11640954087960e097422381670042021ca8d4447908200842238b0688932b6403b8a1887a3470c1108f6e86ff0084492433f85860ae4533431d886e5dea18bc0211e51071697781c485f33fdc5d742f78042414a142c02105090a36010803085170084b014289824a35aa0f4c84512d250820f2c3e10a2a01a431041c5873e4cea0cfc0210a0104b601084f282170b84143831c8113181c93e88a908fe4fe2023c25f04ba011c11c84ea808f008418b825d0afa011c399822103ca3b82023c25d008e0224110866705f102267ba8f8d1f0e38fc79a85e307de00dc02b86070f29011e12e804704423dd47c38e3f1e6a015c27c8f19067e0dfc7b740479dc20be408585cb2005010601087d5217d00fe1b0812c8073016434f403380423cbc10c90dc8003008433f8021000246ac0448021038a3d8401990f3000246ac06180590182467475f8289044a07840f491a30492181c01c847301160bdc01f83e3081a139400e9193007a01044148da50515010601082f7235a01041d78ffd09a23c5201cc021231600048d581e92346181c8908047011e01640b985b1172e067c40388a50b5a16dc2da87df0fca063ca9282dd221e37ccba68ffd235a00e43c1828d05b64582146c2870e221b9407082cc85130084000824d23550716010800123561fec0e28ebf03c209320e2c0211ec200048d580c10113092c7e840338042000412291aa800300840198ebf000246740638f60806700cc0e285ee80670084000919d006617bc7b08089018e3afc112868700ba00fc123912122c2462c329809103f6090c3f790f3115258c2044c0211ec200048ce80c31fa1000601085ef000208940448ebf038b07843534089804200047b0823d0519000601080330bde448400081df03c2078c0ea91611d7e468c879828900ae0714b1987e50fce1e5c43280892326177c1f78639156e0f447fe85cb23590226b1685ee8003008434486530ff63d8404881fb0fde1fcc454879f0cba3afc00088ab0042172434486d70cba3afc32987fb1ec202440fd87f51032168422484c1234611c430286a10e861dba000c0210066000401c803d2c4a3ff48c990f3081a022232ec0210ff63d840e290f304860a360608fd0838b0084019899501223d82019c02100663f447b080c3233a00840dc81c50d121fec0198fd10bde089489092c10fde22a4023808500a60184879860b03460a04a9d91a305a211ca0e2c02100663f4475f80c11ec100ce01085ef0d4a3afc0dc81c5048643cc0e09161006617cc3204033804217bc32e87fb1d7e090c87980570d0e3d842e3823d048e44848c58653012207ec3f788a903460a0414691452b2200ca32ec021062d071601086a51d7e468c0e2865c8d4f1a243fd46a58bde06e402397788d0f0084305865d848643ca2f7c5ef0c0308f409bc021026d17be0108fd11ec218042f780c11d7d17be3438021026e42e48d1865d037e17ba32ec021026e08e401090b9234617847b0803b0cb91a26010867f832646ba26fc3e309bd19767a090f28c0300847e88f61018646722f7c23921e50c962f783248b93008482b45a98042433c8d0820f226d149e01090548527008414945179e6a088488644ed804200c41d084eba27608847a243a1842a0e82269c0210a4d) (q (ReplayFast.packedGroup 6 0x50ea3acc0091c0e0b843ac493786ca08f411f94e0926b5ba402d40818102016a499c0df01c51c86118846885931c8436d82c88ce74d6ca0143d787ae016a1b8c67306e124be298805a925b5f2402d416b82d645ca306d173037643fa0d0c147034100c6018860c8def00c437b41c5806207121e1c031078518de01886368e6b00c439a492580622dea29ac0310a69248e018980e85e700c417949218062413a48fc03113dd24760188dd285f300c417c46b980621ae2162c031058924660189540922f00c4a24491380624cea437c03110dd24460188dec921f00c4ac1490b8062601a484c0311da10bd601882f4920f00c4b25490580622442481c031121d1fee01887fa82df00c40b74901806232b247fc0311a3523f60188c4491f700c469548f98062349247ac031188d23be0188d2e91db00c454248eb80622e42474c03119a5239e0188b2491cb00c465448e38062349a470c0311a6123760188d2c91b700c469948d9806234ea46bc03116cd23460188ace919f00c45c948c980622a22462c031150d230e0188a22915700c466c484180622dfa3b8c031185d1dbe0188cd08edb00c453942db80620b6a3b4c03118a11cc60188c488cef00c4525463f8062313a2e8c0310ed11706018876e8a9700c469f454180622caa28cc031164d13c60188b2c89c300c4597449f80622bda1b3c03106cd12760188c52893700c466e42758dda09d222ccbef03961502217c031199634ea0a3c4c9028e197a1c2c5d101350dfe018873086e30c5400042bd80621fec112426b883e016a0eec5a11dbd050e21980fda95a016a07dc4b3170d0256318862b0685016e04d826b012a016c1348371186102561b8826b03ba268a02dc0fb006209ac04a816900b61dc4455405b8a9602540b48c5b00b60af41b88ce30a4608cc18a8ce4812b00c41b8826b028610c491380fd012a1dc422c837e86e303ec1b8843118b50af62a582bd0a310dc62a5805b06560e12059c0b3280503ee57c814b04d6152c1b8805b01f60cc42178a952b8a0af44e0881b2db2498c6578a752d4e241462b442f8a96016c1988385a2d6317a02dc05b18390dc6018854b04d6016c1c28c5b096a47fc1b8886d113a246c64f835b04d232dc5f98dd2870b152c02d8385085e338c65a811f0576492a217c54b00b65e9cbd48c9e870b03cc2a5826b00b60b7421782c7070a0dd440184f1196d0e162a5842f0a560b1c13580f300b60cc465b899104d20c54339849b2736000465880df0dc20e12217cd570a96016c65a833101e613c4135405b80b609ae0a18c6280b7152c6308c5f04d610bc618849d18ae318413593670d1e016c134449da4c230c2135c49d15f205a4135449da8f62be223cc67100010dc6196830284d711dc056854b093e316c23c8c57133a0dc431f826a86e30ddc15b8370828700c42e084e1024e12742ba814301be31843a1854b0ed2579c53b8c592a5a317a24ec49d0a951386270843100621d0c3b485c115f2152c07c876d09a91386630854b09c219da3b6c54b1aae0c44671467780621d0c3b685c109a9196e188828c893f316c24f97c518ad18fe2a5831118c1170662f85c115f2152cb6e8a4c8b83152c0b4849c8a9700c4621449d98be316c24e88c115f112762e08c5b0242026c24e8a7523fe4bac4338c9f27ba5f14056854a893b18fc9c180ad2c1a127462b463f8a4618fc53182bd01e918fe29182c701ea30722e0d84d1499152e9088c568a330aec54a433386660aec07b85188a2f00c43b8828c84d709ac3978c3084d700c43b8826a89e30c8413442c180620b02277c5a105290b661008136836b00c40d681b505b1126e18a867687c3049ca65439587c20e520cac45903290b46018812127ba0b421cbc121092102d605a82032459008e011966886e7049c1b9438f8062312a1bdc03118350d0601882d084bf0cd464783351182326212ec0f326a9064e2c4896f0eb61e141cf41678052006c0099549071903be2ae80e28117152c2af822e808f037c09f40318326022c1c7804704ba24240778031024e21c4420408b89e2011c0b3884104ba0dec04d825f0516486c37792f3011605b411f823909362a341558bb909de3b8c5d241678062059c1a0839682cf011c018884102ce0974145865b0d1618fc24d8c8b180e2c12278c25d008e0a4a255cd93180e2d62110c4f11c7e08ac1108ee087a33e347f780c11dc10e861e882870a2d011e023825f0955011e0c9825d2c360a343b9962d0742011a010c0210b810fae01083ea917f00846a046cf80421b3a127c021049d02560108094899f008426748b780422e821fcc02107f10a5e01082968533008414c436d80420db221ec0210879148601085208937008424d437d80420df229ac0210a691f0e01087c287cb00841f246038042180a45ac0211a8922c60108b1a805700840154435804210d2089c02102250b4e01082d2869b00841a64273804209ca457c0211ad1116601084588d3b008434e48ab804247b2452c021225513c601084f0913f008464e424d80420932132c02104c900660108018913700844704895804255a213bc02104ed1bee01086fa89470084251489380423452446c021195522060108cd6898f0084263487f804227fa43cc021156921c601096888d8f00843634861804260da1fdc02107f5) (ReplayFast.packedGroup 6 0x17ac332824b0f2a182c9a44005834e1fe4019876b0bd600dc01c86650ff606e4002805b07de205c2f6903d10463d043818794800b1fec0dc8039034e1fe4019876b0bd600dc33283e300fe076c4118cc3075a10fc0028f410f2901fe01b8039034e00cc33287f90ed61fec40b81b90bd61df43ec8831202610fc6a34037807200cc09b8037051e08f42794037806600e401b8137018208f41a6403780fe069c0198001006e00e40b9828d043e0f8c3b5813700021fec0dc81db047e08f441182b3069a1b2c1489632843f05cc0198137034e26e411f823d0e2d05ce01984ed026d01fe019813700fe13b40d38033007200040b9813680ff00cc01c81a7000200dc03f813682e70a3411c83b080ff08e425340378ff2087c3b24033830200cc334826704461fdc413803904e2208c02b8173034e1fe401b83990bf21fec0dc81e303be205c27d88b50f220fbc30385df087e1f7c3f287e72fb220ac3cb88650c9625e403f8ab70c72217c2b586d909b1099e01c8271006610f43b981a709ca0af40d3807b00f2027c054827b0f82099c2db84f90496091c1f586532c661f7c0c781ff05ba0df42ea85950d1220bc39d427b834e17bc3fd81df013e01ec1f1827b07de181c3c882950fda1fa43ef87e30fce1f341258247031e202440c83eb0fc2194c14381ff10ae0b7417485a10f96130c2ca84710ffe50b4388832f059513963fd81df0ff606e4054809f09ca1ef4343880d0cce177c125823d048e404c3c08501100220a441886050ca64a8c44181ff0c720b7417487110cfe165440344e58ff606e402b84e50b6e1ccc12587992c661f943cb8ab70baa1a22272c0570ff606e405487910fa61f943f48797156e17543ae443d818200e2019c03904e2069c3b98001006610f414683b187621fec11f823d094e1e542d6881710461ac436544a7847a099c0608b6f0d0d10f60d38773006609c401c823d09da099c06080a90fda1f4c34343b18ff20a56060823d0fd9099e060823d0b6d071639485c12e3a0712019c773034e000414a8271006600e45b78266852b1fe410c87cc84e307543fd426789f2086440b40398d4e00e42728091115e22dc0d387cf0ff602a40dc81e303aa077c39e865d08e6181c13384a70496091c3d087490ca60a1c95687df031e20ac0ff82dd052a227a133c039115e1fec0f1873d03aa197430381a70f9e177c0ef847303721a9c05484e5012205d445b8399007a49ac02c87df253a20ac3bb83b104ce1e8412482710e96227c84880d50e36172c3a6427189a2069c3e785d50e9a4a849f2871a84cf20ac0c78175034e1f3c1cc865304e2217c16e82670e960a562ea85950e9a4a8438d4039834e1f3c353803d047a129c01c823f04721e8432e87fb0372078c813875e80731fec0d387cf00721a9c01e81a70e7a06e411c865d047a129c3e7823f0f42177c1158f410ebd00e635381a7000208e432e8295087a09ec39e87fb037208fc11e87a70f42220425380390b4221ea21ec21f0ee61d7a0d3c1a70cda10f445b823d1102197c27783c0887b19b40d3843d0d7219bc36b86dd0b421a9235cc43d0cda13b611e88810cbe0f042d086dc887b031c060843d0cda08f444083c10b42074221ec0c7034e000410c866d1fd610f42d084ec8cdb069c336962d026d19be00087fb026e075401981e3091a13cc063824b102e1e5442c88628cdb1fec0dc81a700020a3411c823f047a19b435c80c10f2a208c365866f0d62205c0f184e30ed51b2e0dc887b00711ae60d3962d069919b60d380010d4e087cb16875e8cbf13cc35380c3094d13ce06280c70b590f0634f84f30f610ace3ca821f0ef1069e2a881a70bee351ca41845f08c60ecc1e0831905650d462d0835087e30fc404d45518bee12520d3c5f7034e197c1e2845f08c6116c24a82b287e312cc34f84f309661ec2159c05b109222bc1f882b319ce00aa298c5010422208a0d3c1a708be351a279c0c501821b5a0d3cd47279217dc38185f71a8e118c2798495034d13ce2ab85510abe1b2a0d3c1a71a8e0a34298890709e514c61db85f7024a048c37083230dd612c429887fb0cda493c0f685d106da4f8c35c8c78834f351c14684b108c60a341db845b0bee161429887fb05660c8c24a8657034e0e24279d62d11264a2a0d3c1b91122069c0f18849115e0a5c2e880c709421d0c27992dd10451086210805a8ceb19d404d48d58b4212c23d3c6b10f421e045b787a68f8b4c1446a45ef8bde149c1f787c490f71d0c3b347fdabfa17423f8c0570edb181c0df95948e6b247c21346c7895a12845ce43eb8f421e9c1f78798857b19743de83ef101909ee20f83eb00b5034e069873484f32324189876c84ab1fec12a8f3304623e0440b82251e7e21ec3f787f10ffa09e440a831b0e6e3e14aaa827b1dfe3d2406a95b12e5509e61128f3f04623e0443d87ef1152205c16e82e105c63da47a482790502091c1248ef51f06016430581a284f70894ba686cd002a09f413d83530d8d09563fd8817057a3cfc1188f8104823da417082550fe2205418d873712821b1c7c249419b42205c7c0809b063619c439b8c331f0a55540964255acaa5f747c182551de921ee32788170e8e21ec1708ef5048e3da249fc2c5084d24f67cc80c11e15109e2c68427124524ee1f7805a899f080426749398992))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c27b806f2d8a188c02d4177832e03dc2c681770b2606a6045890882ef05dc07b4197875603da0bbc115013503de61f809b0ee203dc620416788e224b207bcc3d01ee174452486f90e3e0b1c45c96dd228e059c0b48c39096a263c34c8c352f8a30620b3c16f0aea24bc2d18471043e2c4cbf98b1481ef1dc40b385d1187a310452482c70a56135418a92eb0df222e40bb81970af6067c0b880f6832f2c4ca348ca082ef19c425690831e321c6411882290142029c3149015032e40ca0b3c5d1149213540bb831501f23424186816682ef29242e888ab093605dc3b7857b044e30e40d481710c8a23a2113c57b149222ac295849b0ba215a425a91ff20f2263c433886910d6245c9708ed310ea4edc99884b7299e12fc48c4177863e29248ff886b2662219c9708525087e19c48418d470ee229240798bd9279e059e11b8b88822b0eac3b880f702ee01f43b8811519da059c07c41f987ae087c11341778ee201f41d58b13004e03da03ec3ab00fa2bd2067c57b125e11c423383e7076e00b203ec77100fa03e406784b108a621c2067c57b149203cc0b88079019d05c649784710b49059e1d58c3300fa2bd208ac0270ee101f63b883ab00fa03de0bb8c3880fb2924079877100fa01e441b80cf84c6033c67a407d925e11c407b813300fa00a42bd84670aaa11a4a159257149203cc3b8870902e20f6c0b3847f06420114194890f022905c63848589083a07e428a4167a8560f641ed848f07a609d4022826b046e1ca203ec0f70af616241d9804d076a0f9c01481670a120f641cd8561063a09d403e41678af6059c384858902e10f9e1da87090b1204141ed83b9a912145426683e681ef15ec384858909a600a40718283117e048c1db802d077203da229c55f287d0eae38483630862244c1258476857710cc242425b8ada51ca119c87526624c1a0eec07b096607740014177987a230457a411990a204fc090816e822b00b41dc8cfa81ef0f6c28a40f581a60012039c671013501c652480711871003e15d833106ea200c680833105760dd440d926326da02bc056936302ee207c998881d107a32bc401924b023a046c29f853702324e340a5828101ee4e74028851f00e60314060800f19da11c47b380f506cd003e22a84530bc60e6400740f78aea24ca07accf50d5a02ce1eb848880e3149415d80f7013612d448d87eb0e0a47fc11980f50166037c434886b065620f4998811500de096c038847f163a04843128cf70592214467742c98ace4e22038c0f701360aec38280df0b1a01c4070c16f027d01c604d84b501660cac15d80f70e0a037c09088510fd6149411980f523fe21ac998811504b601cc038886d113a21a441e80e30ac615e43128237170624a44958b8517022e2c214958f05920384a02867108a2028434b86930755096e5c6825b1a1513ce02d96ad083913be2f4863c89db24bcbf244e5998a021205ac437016912161eb848482d705ac135410b842e042a26cc5b90009076e0ed88c489af161449c445980de11620a2c1450a95086610c9816898713fc47e44bd8b0200120a0c14111e912ee3d986dc811306fc044431d8af60c720a3c547028d0f8e1f184c2878b0f8c1e243cb87c60f2a1e3c3e3078d108e1f1864680b7108c02d441b8836016a20ec41d00b50eee1dd805a896f12dc02d440b8816016a206c40d00b50ece1d9805a876f0edc02d440f881e016a203c40700b5100e201805a8803100402d43ff87fe016a041c08300b5129e31d805a876b0ed402d43bd877a016a20cc41900b5104e209805a880b101402d44118822016a20bc41700b51026204805a882b105402d44a38a5e016a1edc3db00b50f661ec805a888f09a41ad831508fe1bdc223447f862a00121eec3dd0d5507ce44587ee839713f44c981cb03e511c625e805a88cb3dbc6e68fda887b10f471a80c31c9910f606280c71de1107e7eb8f6701823b1a1fcd23901c50fae2d0813e87d3154c07143b1877224fa14fc6b7037e44043589102853b0a7c14e43ada156439488a81851f85051e2aa814708c90df61f483ef00050ba61a98f22859718942e042bd927a3992159c45f2e1d099e20f826700b506767a88f671e4a3cc47be871106d6067214ac5af069d099e002829504ce085474a4295852a1cfa148c2910e7d0a567bb821522650a46864821b1eed09ee187800484e3244c2e042679ee238e47bb8223883e24ea10fc4bb00b50846294860909ad07fe1949547262a0be20edcabf062229ea0ebcd470525069e31b88d8831f049c1c189d70de105ce42088c311d6234446988ce81a3184c3078488813f049c184407f86222dda01cc771071e19dc181849e806f0b6c48f8033a2e23ad2002c005007200dc019807f018216d203fc0d1013e01fc01b80050072069c0198665052a030411c823b047e17ac343847f0b621e34b2b82fa81a301fc01b80050072069c3fd8295018202a40f681d70d0e1f4c2db409f83721fea03fc005007200dc01980c107f100de0028039034e00cc332823d0486092c123829709461fec0dc8037042214c43e696330bd6595a01bc1b9013e422433287650eea20841cc865300ae182cb1987df031e1ddc0ff80d105ba0ba43bf803710be1b0c13e40378bce4a243804005800a16b4121803900661dac41181bd00ae00142d681a70ff2) (q (ReplayFast.packedGroup 6 0x3c43f81e504cb0b8416f911083cb05fc0be884f001e1f7443f41d59bee0b7c70741b58136044425a89d8835b45fc8bd86b1230106ae8b682e1222d0636190800e820f048407580ed005211f204acfbb01823d1a019c03309b60ecc0c680eb0aee13240a3809b012a241c25885d105ee10c4383813309ae12cc3a8872f0ea6486408384232a7a1b7c0d582c52d26554413241078966079408386bb058a4bf48b996e50c5a3f12083c2fd0362041a04ac1470b8a16ec5af809b00660ecc21f81ad0c2a08c411484b323ba3dfc8678095226d06b601984db28ca051c2e285bb0766075401983b3028e17142dd8b5f013608dc20f80fb16e900ce0c6857709a200a421f967d28564c441e984a300a60e2c019809b096212cc8ee91051efe4734318862b2c3e00f45604033835a06d4030891f096200ca1c5c577031a4c44251967d028e17142dd861503ab183c0ea42b1a3ce441476b91e509de433a0eac4b101362d7c21184b3046208a40f7895e831b051c2e392fe828f11a40c681470c1e184c379842f094e026c0f781d5046d09961f38f5083ab00141328499051d06360a381e3085d051e1c5962d085e06340a3809b0af61534652846b045e214421b847f03aa186c30b861907b2136c9f8822503be027c158800f058a2134514917a87b300a4a32849702dd07561c5842f028e15ec2a6846b0a9e11fc21b885100520754821946508a60f6223fc57b2c5a11ac21b854f0a9a2144217818d028e16ec01484b10ba210f4383847f03aa0f6223fc6a90ba1114e04d86170e1612c497e82c522fe23c48bc438b885e0e2c11b443d925e14b41e5438b81360d76147835d049a0e2a217c7fb08d2368409b854d00522ba442885550a9e10dc026823b047a08fc11c8201092210bc82183d90e161c1c1a095470ba245b48e090fd28ca070c0e9442f809a108c207953d07665baa1ecc04d0b7618840f283d907a60f2a20fc631096647721f4cfe31fbe1ac47f043e79d5603047e1424f82de093a1e7c3d7043e0aec12593a2875709a4007432186b21bea18ac201001d058e2d18163125d0c3671780c31c8d0bde09f868d05e7013412742c1887a107a157c2c1085d0a161ec805a84eb0bcc64b426598f60c5447a425785ba03d2111c5070a22106a10ac4b518d105c630782348227026c00384b3095a12d46f884a1022635741eb889b29ae173a089c11309aa001c321857b033e3c6444d85cf001e229423380c7047a39c4819805d08060b8405f825720cd044e6f884d5000e026c25a812b024e21c46a386e72105042e15d80e987ae5362003d0790226042c142902b000e05c407487d12546085482282232922091483a813f25825fe47cd4223800e06e421182270961085607487d12546001c089810b050a403481581bb2032091483a824325823e6a074c10b201a03a48348113050a0ce20b8c0070372042c80680e920d2010c08982851cd2088c0de90190c2a003443e907320ee05c40cc4007822640ac17b800706520b840fc800f108a24442e04007a0ba001c1249074800f042c80680e920d2044c14281870fa240ac0038241203107e619482e1112a003a074c1f90fe61e7c074843f02164034089902b124e3c3a0fcc11302160a1481582f71e1e02440fd81f70ca60b8413a907482e31f44951811302160a1481582f72c7a1d1c04982e11f36091c82e40e981d23a247348113021640348158f0f01823e6c12190191b0e092c83a40e98216403483885e102260a1481582f7026e3c3c2fb8091007603a498087d1254605c4170905d03f20abc73480c1048e3e6a0fcc11305ee40ac0858285026e3c3c048900d20e2178401d93010fa24a8c0b881f92ebe15e4367417183fa192c34140e98216044c09b9071013603a42318171039b12c483c419585c2003a074c10b201a1784318811302160a14806902b026e3c3c2fb96130fae1ed4074843f068503a6085900d007607c41e2804d009213447fa8e6900f203a2085c11320560bdc08582151e1d042e08581e1022640ac11890730c9e3c3c04882f7027e555483b87370dc63684834410b846241cc089902b05ee39a41329045032a41c411181cd1b42075404d90190d62015c83a810b04eb092482e419583c60652132c2650446025c09f426583be3682111d0711cd2088c834411384ca3c3c17b900d022600ec100800f047a08a411b823f047208ec7cd907320ea406404d905d0182179432686b105be39a4838903b04ea120482242759b8a0bdc6e393e7084641dc20887370c9241a2132c22504ca08ac83942638d62026a113c575125e16920fcd02b05c640ea0cbd367001d05de9849654822b0c4400740f790f203be180800e819f15141f4407d8a4a0b0ca01867310d621cc19493310f5e4f3ca7c80f112fd01c62a480ee801f29243b880cf00fa01c42c6800f0135033e067807d80fa3062067c77100e210c457a407d987a026c3b880cf14920b1c03e819701ee33bc58e831f05ea60b42b387ad01be5594484407d832e1dc452481771872026c0678d07163a01f441b8470819f045407b407d81ee05dc61c819701361dc403e8b1d135e15ec52481f901c6134c2ae8123106e033a0fcc771149203dc0bb8c39032e026c03e8b1d01e6037c5be87b90f7e1e3c93181170f5622f441b892f03f233dc25088c71016) (ReplayFast.packedGroup 6 0xbe20e6c1370862026c014852d252615d42c285a1026608dc11d8201047e16ac48f82db08f60b5417581ff0df903ae2969293009a0f2407580290aea10b409b81cd114a226c11f8650839b10b409b83c90b420b6421881cd084e08dc48f41cd847608f411f94f2832b1ac43c1418f895a085200ec01d01d60e3200cc157003106261b285c08033056c00c41658b1605920bfc521001d01d62d5809b087e08c41129361031210c403a862d174a28ac1a38ad680eb16ac12a817f0e7a000427c8075043105fe2d58b9b02fe3a820c4c63100f63a8439e817f85c63a5a06bc3f709d20ff2055c39f0ba1013e05580d51c6208c475782251d22193c0278eb308e61cdc04886e3085a3aa206ac473009e3acc73a85e90156026c06a8eaf0e6e035c758864d0d621acc7568eab1c6200ec98087db0f1219f421f836904a23614205804d0f92337a06bc32101aa3abc0278eb308e61cdc055823f04963a4472482e105e25f7206ac473009e3acc73a85e9015608a47488e3100764c043e892a301aa39240ca82492a4a0b8475340d5815608a47488e75009e3acc2f48e3100764c043e892a3012202ac12581fb0ca63ac2055c473015639d410d8e30815712f43fd81e31d5a08ac757823f01ad013e23980d51d5e013c74880ab0ff6087473a81e3047e3ab406bc2631d6102ae0bf80d51d5e38c4055813f08963aac46a8eb48157013c74882251cea035c3ec879f1c6200ec055417f809e3a4471882251cea00ec06b87d90f3e05fc91c843f015505fe06b87d90f3e013c74882251cea38c401d80d506d202ae055808f047a392206bc04f1d22089473a8e31007603549868eae809f03540fa813701aa013c754836901ad013e0bf80d51d5e11cc71885fd0c9e013c91c8e5525225d8c74d417f81aa3abc2398217087e035c754804f046e5d3206bc0d51d5e11cc10b8e31012200f4351928710ee1e6c26892a327ca0734b1c40d581aa08c411584bc81ab17d406a83ed1d21035673a85f508e6083c718803b0122035c74d82e30312035472a817f124e10fc34192390c963aa40f981fc82ff1e743cd927d2546265c98040d788e639d41078e31012217d41928ead03ca17142c886550cae196475880d704823a0cb15930902fd035e0fa847301ae3a9a0bfc09b0d9a0244239820f1b3e182cb1587ef0fe622a43cf8927095a3aac0bf83e113ae094417b417f82fe367c2398281031e068c007805905c20c3c72441e588e639d41078e31012207d42fa81e50d063ac421f8886864b39d4239820f1c6200ec2fa85e1260211cc73a820f1c6202443e887d925461e7c493843f0d06192c0fd432184923a9a187c2471d4d0bfe11b842285ef0ce4754420786e6003a0f2c4731cea3a44107860f03ca0c94759824b1c92092475382e12a4a1fbc93e8199007638c20f2ce9108e63a6c171800f04920c020e6c2e31d3506567248e9125823ac20b2c58502dd035e18b81948043035c095800f02ca05f400c85130a22143428380210096081c24b402182ca0734095800f00420064288823f241e52542ad81d7029d073605e80208257008405e8165047e04aa0b0c3d9051904ae16e812b00420064288850d0242058409d888f02ca05f4081922909ba53cc105804b008a08e41bf8237051a119416782df16c6235c50e833316f104ae218812a8337059401080190a2202f4114823f24521a120b2c43101ba04ae165802081bb00640818121108e037400780f1828221fa010c02108621304b7880f1003204040818121016a04f409583c105822a4c1708847001d04ae2188157039903c611e84310042006408080d72de213047bf8fe7018202d476b40d7886212c205ac045010a078411b8d47051d008600c810301ae1434090858b004205fc218819f02ae02d4237804b0336059442382ff0b7e03c449b85c081e3080424a8292816b0c7454e828880430bdc00c85072fca14342888513020607940cf8157051a05042bd80f10242162c06f8239047e1d8405a846f009a012c0228465004208dc190837f001e0b3c5b1832b11ad0086010829308ce1a041f18420816b026c2c5831d016a081c095800f26f20c3c189849504f224041d0870487b3119416f8fbd1e9603047514141828203ba17bc12105ee05840b484b08717000c1e082c105fb0b8454942f78032055c0cf42b1894212d465e427d894212d4554426f847a092c11b829700561ad442442658cee0c4452d422d80f62e6a09ed6f10982000a00cc0192e2a12c2083c4fb018e172200cc1212f86481409d82f7002600540258019027a041c0eb820083ab3cb474080c7219d041e00c920502760484be1971505ee004c00a804b008a04f4083813705160c04423822d050202f4125824309825bc4158413d8b160994146813d03aa158413e85cd2fd90996007985b03aa08f443f41d5801e08f40a0c2650fb9006617b804500960134b8a97c3024208f400c413d801e09bc0ea4019826e0a2c2b2843f03ca02f41218237027a211c16d8018827b0a3404d828b001e05042c783e305fa0b847b790c31d9243f40de813c85fb44c48528e9921be06f447b41418942050217bd7c305fa003c0f2823d05ee0c0217ec2fd047a079417b887e85fb079417e823d225a0b8c17b914c85fb08f416f82e103ca444417bc0db0b6507960bf817d109e))) (q (ReplayFast.packedGroup 6 0x4f41db88510c6612cc090800f000600bc08381f4805f005c024809b027a00bc1db413d809a08dc21680170136064c024813d0f86003c21885750136041c0db81d58ba224b2083c7c3001e214cbcf83411242035410a8106836f12cc0fa8002827b005c04d8049027a00be259802f000504f611b842d002e026c0c9804903aa0f5c363813d005f12c4024802f002e10b40db41d5809a08dc21680170136064c0388049005e120c363813d096206de0ea91050fe247720c9c04d0092508425984ad076e0eec633819107ae01c42414191896a128425688ff1aba1f0c218800f1676485c54d4151879a0f2c2b985d102cd04d61cf8621006903de48a838c81d7185414240698706053a01ac39f0321005e0c98217006a06dc2d0801701d6026c2c2840b07fe1024246823702a2090411c8431026a307c07b80690a2a0aa45f08b6304d208720a8c237032600d40db85a1042e005c075809b0816054400782150329086611d813682a308dc0c98035036e16842cc8217114a005c075809b043e11c42c2840b07fe1034204848d085a09a421886612472086460f824706a61c4c5b1815120fe41ec7369011210240742ee84e282a3026c5da8ad102a2289c47583f5174d08661348201065209640a780bf0aae041416a4217842e03ac01a81b70b42102c206842d048a086210bc0eb006a026c0db85a1002e102c206842d0ae210b400b8216836f005c11b80eb0816064c04d82db123e06b20c9c017085a093209ac5570a165acc1208239048a19e418b82f8802f17dc075803508e2102c206842d03265cc4159813f0f86004400b85a1001e095409a8237036e247c1a081cb042a0cea12ac193006a03ac2389731046e1f0c2188734832700d407584710bee064c1028682832703ac204840d07fe102c01a847104c609542ba85a7086208dc2ba85f70b0a0b6c48f8277049209040c9873484ab03ac01a8471041e15d42c28254832700a4265872d03261d6c099872284ef083c12a800f035706ac19d42638aea16840e7800f045208dc16d891f158a212a107c5f7041d01a603482a7206d09560938eda820b041428a87090ba109461888478832b149c0ca800083a73eb474080c11e59073616984bb01820e42094c6552d49038678c8e7101823e92036c579039900d6070803501d60ffc11e823f00da0ef41db82d904a901b601a823f047a08ec070820302fa03ac1ff839700da130422e824e820305bc43840e1806a05f407583ff085a0eec1d9823f098208ec11e82f300db122c0b7889a806b10b4128806d006a092426086ad085a0944ac080eb081a1704232406d885a0bdc080842d00da098c128954501c104062168251098201b405d826301d60eec2bc802907120732036c02901d60ffc21682510982122c2ae855b0a925a944868129046e102c206840904ee096417f82d907f24c741e9806d088a0e54080810506be1b4c152835b03a50bfe21682f78bee04da13bc0eb013600d4205824104ee17dc25882f1a382471435891c284ef03ac1ff842d04a21304245855b0aba0904183854905b20eec179816f01ee0e8c0d7827685b315742a4954501c500d628b82f105b210b412880eb08161034125824509821ab42e090a51d3244e47dc90df006a01543b642f1805210b412882f1026d0bce13184dc85e303ac1ff84c1121a0ca42fb82f1009a0084b988123122a00740b7883485e317dc2608237065204a407583ff085a214c0a786830bee0ca4b5284b104c611ec17c42d985c2003c19483170aae049c42285d3085a094476d813685ab2d8c10ec533124904a609480eb08161034216821d02de0862094c42d01d6102c206821d0396098c094823f04a20b2c2604263847a02f412884c0825303ac205840d085a08740e5818901d6102c206842d043a072c1ff8259025205f410182cb09820edc016846f00d9095624584c0843b03ac1ff8239048a090c10e8255098201c42454255885a094622f8136843b0874075840b081a10b4258907d294239c210ec1b901d6102c206842d043a0aac0b7801905a1087612081e484332fbc22c8e5c842f08e409b421580fe235a107c4c92a8a0a0a0ffc1292125048e2ae81230ca10796010816e81d703ac21683e319be117c22e813702fa08dc1008239047608f411f92cb292a1444be181cd0abe0e24024850f0ec61444be184b103c907360b7822e829336d46d480c11b7903ae07585f708be582c2ba80eb0bee117c0f8804d01c615741e281490b42175c024843103fe0bfc04d81f1078a05242ba804d0bae012421881cd046e003c0f88049002e091c26281f505f23b220ffc00f0b4214b4114823701360f241ee848b046a143c4b996630c96073417c84650482077431381f51d32394c5cb8e8e83eb01e4a628a2d1406611c46141dd9f0e3fb40608ede839b18c40ee40eb8aea10b407585fb09be02e409b813f02fa16842eb8237047208ec11e823f0b5613140f240eb885a03ac09b8237013607d41348423047208ec11f85ab086215d448f82db039a013c15586fd0b4201e4bcb833683eb08dc2d580eb0aea10b42188137047208ec100823d039a16840f2c2db0846119415582f8839b0bcc09f40eb885a03ac22b83bf05fe04dc2188029039a190c045823f2bce04dc04d8237047208ec11e82050b5602ac15e87630ae2) (q (ReplayFast.packedGroup 6 0x153409b8071020201fe11d802080c7008c009809b046e005c21680630966128425a80b3174601fc04680c71dd206f4775408d9ca6390c7228db90376392203fc0c3018a0c2c06a8db91c7d018e009822904b200fc11b8017085a000c6b68a9300d601a403d81bd0382103c2008dd71baa42ac151808c807f008c0098237002e10b401f822900c6000ca108d6d152601ac034c99501260244779406384b20ca404d84b3094212d40598ba311c60aac14c81cb056e35d42e08447022900fe0118013013608dc00b842d03d200fc03184a1096a2e8a031c0170136000c02cc3e901821c9a01fc011002e12240598ce10192140c1ef803e8047004400b80230912121c0598ce10a060f7c21d803f878e07c42e185fb0a71008e00b8dbb0046004c008809b046e005c216805904b20804114800f007e018c034800300d606f46c5406b9f6603047984063853e1614a1091b910b2476c864860d1c2e476416f896722a2001c2cf97b900c60a741a040698be210447448147046900fe009805904b2080400782290406008c008809b046e005c034803f291a0b042d58410807f003c0be832b05f22d8c01f979f0e564bec42940698026026c11b8017085a23ac46888c301621e1c7d98fa91fc63f843e2963280b3008c009809b046e005c2168329047601ac02c88eb11a201a4461405980d608ec0118013013608dc00b842d00fe43347d4908f213a182c02c92c10fde22a40d18281011a43243178541016223ea046c4230822000c0e0808c80d708ec0118013046e005c216806b00fe43347d4908f213a182c02c92c10fde22a40d18281057202361a090aa80ff008c2c28013002208dc00b807f0be2108c200843d0822000c0de81c7011901fe2168017046e004c011823b0b0a026ca10807f0c6207240df892f080602366ee90e505460d0203fc013002e008c11b91db21fe3f7c30691330c16016496087ef1152068c140834080d708dc11d83290046004c04d8017085a01440358a03195e02c43d280cb1f663ea47f18fb71b0e0332035c23704760ca401180130136005c216806900d6206c6028adb06c20d0449083ac80d70ca41ba82c715ad01a665780b10f4a032c7d98fa91fc63edc6c388cc80a32b4c5138ba52f4e5b74007835b1751008e009809b046e005c25984ad094202cc0118259065236ec026800f06b60d4c028806115a6289c5d48c1316c5018619f83751036207c998806114222ac496a8a6680c301dc08680df0c6632e459d8c131ac9014647388eb11fe23b447788e507660afc28f88f8809b026c25088f5094201345698a2707262e9a026c04d142248c4556404d85860dd440d881f24c608cc0468b448047005c11d8dfd0402003c11d8229040a05f404d84b3002e02cc25084ad046e008c47388eb11fe23b41da83b30a9a329403b80f311f22144374851f01be23bc08794e50f71008e00b809b096602cc250823716da0804007823b045208140be8017013612cc05984a1095a004c0118b3b14220ed42a68ca500ee0b0c42886e901be2d241978050804712cc19682c10822198c0618fb11fb2070c4214013809a008c0078243002e026c00984b3016608e4120817b002208dc03081af00d201acb7883b3122a0e241448491049d01ae04d864109661284256806b05123192035c1af02f600b4903892f002e016c28883790b0a0e241e18017085a3194428813705820364247832f065a1cac5a440698486005c04d8013096602cc25084ad076a3192030d207001e026c259801700d60184034892f0be2016a034c017001e018404d84b3087a190402d4061813612d425088e305620cac160404d8046003c00b809b002612cc11c8241002208dc30e81b1240e03ac4978271068224840d540238486005c04d8013096602cc25a84a1002208dc21680230c2a187c903804c8047090411c8243002e026c00984b3016612d4250817b002208dc2169207004601342f88068809b016c282892f282e170416d82eb1745008e259817b085a0f6c035812f05ee09ca00ac58f0519004e2168239026e17dc120824302f6004411b8017002a01340098023001e481c1c5401384720904121817b00c206cc160801300d2003a026c42d026e17dc0bd801708c6116c2c892070582004c00785d30602036c026801b024e0f52026c12f0139005612180170472090400a8011085a08e409b85f702f6018407b40238bee0f3426485d3108a04bc76d40158582004c00788450bad004604d8237002e012402680110486090411c82c1002a008c009802f8f86003a011c04d096612b425083b7077602cc63381911739005602480170022090c12082c10472013404d885300e2053c243800f002612cc1db96f08027000c17e83c0802301340678283002200bc2f88049002a08dc216971d08461ca4320840f076e54f400982010d0604da009c13f02de003c09f815702060564258827f02c100460178049013608dc00b842d002600441db84b32d1d00462168017046e00bc009804d013601c400884b3095a10041dd8c6709060642008c4310aea01340388853050616142f880490022000c03d840f0802168c24185d12e3a5e7caf480228027013402480130022026c08380710f8610c417c800f036e10041db84830d8e02fc0b9807f078100be0268049013608dc00b842d0326) (ReplayFast.packedGroup 6 0xc61188860805b0014033806500720464025816f02ca00840ac8031005a105400b81e12aaa0214ae793d8805b001400b809b087e06240a4823107a200b40ee824900fd00b6202841303c617cc016851480ff1ac42ed913d23aa2d4c7c7403980ca00e408c806700fe05bc0108031012206240e94091800a005c21f84170962431c79690a521aa02442ef883280ff00e403f40a59cb63e4c0608f0080ff12c480a4065800a005c05b811900fe05ba01cc0a502de02ec01c8005002e02940b780670af6073c007843f0962019201cc039014b060408c80670186029409b40c380fe046205dc005002e02de114886080cb02dc020d1b70faa0b848984039800a05bc08c8065046e005c1948241048e00e4258906e807300140b788710aa615640c0802900ce123421f88f70072220420a8407082e10d44588041020a0d02052c00500ca10fc2c5812100420d9405280b78bd65302052c5c1001e001400b8e150faa44c409c82e30d2a1b448a7406580ca190a04ec23102590266002823680cf0014033806d846e16aa033c06709620384258828d0af6019c0e7800f000a067c00b83e3086611b42b2806d046208a4078823704861b3c10a85c7046a072a036c1cf091a0ca401c406787c605bc09088510042056c03385c10ea61d5c402406782de001409088510042056c2bd801707c610cc23686690136123421f828d046208a40e980670c461b04b5e88a3104a01b471f8e991d9a024e01e89270bd60ea2036c021065201e446281db06ea0d545354067887e0774033862b0c620d0c7ba83ef1c7d01960b783590041001604c806500da08ac11d823f047a586c00287fb03c6077c04d857b012612e4218809d039e1f0c2d085cb04420bc40d681cd00f20dac464409d800a003c13d831309e209e41a388dc81270194036822b047608fc11e961b01250266032806d045608ec11f823d2c3611c4049c0930af600143fd81e303be026c09381cf123a038c2e085cb004247d40ee81ad039a1c44255406d80ca586c03680f481270194b0d80f480db15ec032812701c6012c2ea83190af6049c07185bf0bfe302c18b82e9013d0196032806d09620a2a046c5d1051501b6032828b06a20196046806500da241c11d823f012612c42bd809b08e2168404587630a161c1c92c820b0b7a406c069819481271744036408d80da08ec11f85d10af624742d081ce80cb01b4230823b047e019446a809880cb073c03285a11239022616e80d280db08e411f823d01120a4c24a85d901a61fec0dc806c81130a4c1048239047e08f43fd81b908be12542ec8089014a02343c981d10ef63d041a4408d8d1605b43fd821b03a607ac2128274811306e47c78f351df63dd44448f2c80db1b743c981d10ef60d240528f4080cf44c41ab8e9880cb16842e04039801e00e4188802514b60c0c6464063991a325c3b497b31935017e24a8848808301041a4404d88d2057c20e4035885a1c82019c5470aaa119a016c6110c81009616e981d093d00762bd85911289004e662985c8023003c4278383062d002e00b842d046e0044009800b048e08f4011858500be007449783b5079e37f4bbc81370b2200b4142805b0a22143c28483db017e009418e8131006a123c368800f056a551c02691490e9e0b8c893402d846e00440058247047a008c02f801d080210b409b8591076a15cc0b383b3125e35342e880ab0dd21d14b758852803b10b400e82f70795007604d84b3085a15cc2c280ad002e0e9426483bf247614b409b859100c637f42d5800300f2237c50188c30156007403384e7005a03dc513831d00662ffc1cd8a2e80c712cc41d87a900f618c49db80d680bf002c11e8011085a017c17b81f080bf008c2c2800b047a091c0088237002e10b4497805f0aea37f4bbc806300b613cc2648065017e01b409b40658be20194920864080db04949e640638a120f6c05f8125026e1e144b9970e80bf002c123801707ae120c2ae823d0ab60c1c011892f0872155405d8011046e021402d85f10046002c05e80b70b0a091c00882371a9a190437483b12481008e04d80230966017c1da818e80bf008c005801100be5bc40da83cd016e02f4091806c80bf017c00b809b004612cc25084b5001608f41238013002208dc21681370b22050c5d189e500c604d42e097790395018e21684030962072a02fc01700be12c4089405f8016091c011823d00be05bc06e80bd02aa2144b78405f8016091c11b8d4d0389008e258801b801608f41238013046e005c2168e211c4a433c1a7910523ca46fc0a0913723ee1fbc93e88a901120bec8ee917927ce479c0cc803b1efd002e00b80230016006c01fc16f000d006e0058023013608dc00b84b3094212d405988e316862e8c00d8269001e48c46b9401b813612d425088e31aee49546b9400b807e008c008809b046e005c0a5805f003612cc25084b50166238c5d197c304fa0ca41b2800b1aed006e11b8011007e021421680170022004c011801b003e0e5c11d836500c6170486791051fce061489b4063846e10b400b80130046004400d801f072e0d9416885c11165017e02f8084807f10b40318137002e023401f85f1004600440be8205040608ec1cb816f011641e437485c0811b018c01f85f10046004404d8017085a12cc25684a1096a02cc6ae891508d6)))) (q (q (ReplayFast.packedGroup 6 0x17600c85ab125e0164002802b003a161402f8049010a007c2ab87590185014601581370aca0064007800500ba09ac497805f00760a141c58051018501760028003005608dc1164059803215cc04d800f000a059c25985ab00ba000c03d80fb1455006600c802b000a12c42bd816f00b2226c065846700be092c2e7823f0029017e015824900150166015800b003200140b7857b1136119a027ca930619006601580190016067c2188249009d006600c802b000a11a492b80f7086217041b28115117d006600c812127ba00ac002823712420d043864051818a0272027c1e5023100ee125800a80730014085402b809e0c8c01c87fb0076020404181e1000a00ac424805f047617dc92b8051016e033c14a80910962036c0174051800a013c3fd803b03c200ac02f85f7109250ac069402b800a00e43fd803b03c2026c007826f0576013c37781eb00a200ac1b686b5052e1c0c25785f704460bbc1624051800a00e43fd803b03c2026c007826f009e1b841918081010607ac11d84950bee495c111803306f201442b981250a1e131c02c858501e1016608380bb1e45014601c87fb0076013c191808102de10d2027c7fb0076078404d800f000a0d7201dc039000a003c13583b5009e125411e803b051e13641a6404f807600e4002800f04d60ed404d8131026e1c0c01586b5052d00ee0028039001e58b4135403981361fec0078005096600e40f080e5007608f411f822b00b100ee04d87fb00720784259800f000a58b41334039813612cc00780050522026c259800510921fec002803906fa076404d862b096606e411e823f00761a8437287b111121e8a01dc7fb000a00e41be81d903d60e9404d862d096608ec11e87fb03720014234816d033a086c7d490ab211e4304b10828706d6079a01cc09b096604c401c823f0136003c00287bb0aa2216201cc09b096604c400280390aa20a3a01cc005218a086c7b8400f801e00ec01c800500a204dc0938468807300e42bd800f0ba2013c0b381ed0845013e0278039001e001400e85ed03da01dc005860f0d5e05c404640778af6003c0028467113605bc00c82d080a3003c002842d012e22fa027c00f007707b43fd4039801e00e40f68340807300ec007804f00720a842f680050c825a5437794470016495a027c7090076108cb4a892f06c2244a01cc5ed0072184c320803b83da003a01cc7090b1217b41dc4031858601dc027400f800a00c4483803b003a003c0f7803900a210440198469117e17b4033c045003e0212028c1ef084500e62d58418801f00ec0188005001e22340498039009b197c1e04039800a007448380510af6092c00c8601001617b4a158033025a495c23a8066801f00ec0188087001e001425887291a9a24bc02685f1025d003e04d8087001e001425980390005021e01d8236803304840cf801910a10176002934480771fec0f78257001d00c604d800f013200c425a803b010e0a3201dc0510076026c04c8031096a1284259824300ba0b3c11b800501d22e8a02ec00503de01742088085008a22fa01dc09b006212cc25084b50132003c00282bb11c6196c6ba403180a2003c002834f22f2433c0758fe7007600c40dd9105047209042c7403b80a2001414a4031800a10fc7bf803b0062585a075c00500a2433c21f8243220a06ec0758f7f2c2e1f643cf8927047a44da075c23d0b5102662bd809b001e00140b384b3084607bc1a7816304c9024e2cf84b0801f003c04d4051800a078c3fd8034801f003c04c84b3000a0144046c24b057501460468109001e040c3078005003a1aba007c109011a026425984a100fe00140a1800b24ae03dc04980eb046e23d419483ab087e003c028412d800a35e2084c315011b026404681350966001423485f107660edc3fd823f0212078c0a88534811b1fec0f181030119026604c812c826b17b424a4099826a00143fd81e301321a2c14741358ff6078c098c005109104b6002812d24ae08dc07583ab0ba224848bc412d825a17b411b812f915a002a096c00508d210b418a8136824f08fc0054125925e106a030c3db0841003e030800e822b0b740cd410f899e003a04fc09f001d0436681800e82130424007410787ca003a081c603001d0406139800e81ef1a7400740f5862e003a078c2dd0d3503ae28e800e81bb14ec00740d98df6003a06bc8bb001d03560e7800e81a70b7434240cf87f6003a065c643001d031e42a800e818b213c00740c3829e003a05dd65f001d02de097800e81574e0c00740a5a6e6003a04ec383001d0266104800e81270c1c0074091860a003a047c309001d01fe093800e80eb0d64007403786aa003a016c2dd06cd007e00f80ab198900160168471000a02642d54031811e606a002c02d006202642388005002e108c01b4031805a10c425c85850af6001400b85a10b3621c443088a50ab215942c88067013200b4002801710c208a42bd81cf001e00c4238843f045a01d472f8e67014a0ce43ec879f0fa24a8c440843f05c2249c96082bd049238f203ace471c9e390c0498e2680cf02fc3fe867a8063001400b803101390196831863e807301ec10a4031805a11c4018859d000a005c1188c0b007204cc11b8005044a11c400b95552b9e4fc41848075001d00e60f184228063001400b8030805b001400b8039005a) (q (ReplayFast.packedGroup 6 0x640d4854a803319dc00c8768808f016c00b8420803300e400c8036807b050401c4019803205a401e4019803210c40234019808e51a400c804700920e3c01c856f0a4a15fc1bd404980ea008409f401980721d0c3b380470222236c29295d90092219c089890125c200640b94049a8d2011e01c8743008e1744024804d806e1da2024c0390aea0bd4af385a709e21464083892e808f1d0c023804d0aea24bc2e885a6808f00e4023808700920f8c0034049808e1d0c2ba817b1221011e24f80470092013601c803711b1011e0238039010e05f400340478e86011c47085d12bcd011e01c80f30ad60e9c02382108093087c113403d8b1a058201cc039007a012404c8035003e013201ec05d007a016451e804e80bb013c0488099007a05a4163804d032a5b7404e4049807a0264188804900be05a402e8033012e0b1c0b386be80bf026418885168093019404c8049012603ec02f4065813200d411b40498726026201ec04700920134048803d02c64e1201ec03d00b1012601e80990066001c0b980490ece135418880dc809300cc003862502e500f601e81910dda051c0b1904a807b0264af3803d0ba2013c08680f9009900f604c868d0322123418881630d7d00de01e8c8b00e612c40b3803722fe03a40328035007a4bfc8c1811118fa45e400b813a806f00cc01e8c8b00ca0b1c2588167007a5d5c024834f105a0c4401b40498092054201bc151006e5d5a032c38f007b00f4041973b10d23b4c0324083807a02ec04184b10ade3fa42918867025a0c4cc16856f0226373c00b94b720de110c78c403d817600f405b807f305a03143988579045d03162b780831fd221a40398740816f18fc01ec0352e76219c97080c5007a5a5c052c3ab193100f601e80c501765cec434883d10ce4b8401a80830ade01cc4cc899b0756097c666880f09ea501c9fd85430a7e047408d80af0dfe1b1405b84512946115201ec0c5017612c4052825f2e7621b444e8869107a219c97080830ade01cc04080510c0a326440784f5280e02dc2a1853f023a046c05786c50bba114422a8399007a26049fa40c5918202ee05d80c50ade020c0988fe910da22744348167096203f400f40c5817615bc04181311fd221a476980730e4a033ca0c87390daa162c7f4886b0962048448586770af205242519311026a005c8f140bb8ade020c0988fe910d23b4c05d8025018902ee2b7808302623fa4436889d10d621d44348ed310ce4b842918167096203f409e814f01765e440cd414f8262148c04184b102ce01cc0af862302de617a09ec56f120624141d584e1027a053c96140fd80e6055c07e95a50e2245fa098cb050c7e00d4098801f81ee01d400f406580ca03120cdcb09014a2bca0b3c167032212c203cd14702160d2c610806f00f224d20cbc04d16121c7c8a3802715e506460c88167056e174497e97e303260654013804c832b00d4b7983aa832716344d080908323059c258858d02ce4bf42e897e302c104eeae7967d02fa128a08cc13302760462092c3d7043e0492005c5f70196002a0c7c2db03be0b6c0c78157046d063e16d81670ba204dc11f92fd032e063c11b41678326059c0c8419383be0b6a0c8c23705b5063e3fd81eb04ad06261eb812482571a3c04040e386ca048409580e2800b0014107409b84a2026a0c2c0052b010606119809a82fb001466f417b800a0f2205ac005016905ce00284c082e30b2404d416d800a5bc20b3c00503ad0596002838482c700142614161800a248a0afc5970135055e0028d4682ab001431a4153800a1c3a0a8c0051429053e38a809a829b1e1c04d414982a6026a0a3c00506dd050e68c809a82830bb404d413d8cd6026a09cc345013504d600293cc826337ac04d412f84c2026a096c9e701350466002878a822b23cc04d410b97fe026a084c3f30135041e996809a82070014c1540fd9262026a07dd231013503c6002838681d70014bb740e9800a5d7a069d4050135033eabd809a81970014b0540c5aab6026a061d2f1013502eea67809a816f1a4404d409d800a31c204cc00511f9025e0028b3c812700145504091800a293a046c4930135021e252809a810712a404d40818d7a026a03bc6270135019e315809a80bf0014512405d800a283a02cc00518d10146360809a809f0014636404d800a2bea024c0052f8a130201cc00518dd00ce04d8005095a00cc01c803518dd00e6002809b095a23f201ac0050136351c1b840338136001401a803300720534312816e8073026c0028035006612cc246816900920f5c356800b01fa02cc09284393056013402782470071013e014839e809b17cc300403980721d8a024c09b000a128425688ff16762a6c6b097a7075500e62ad80fc806b026c002818f013612cc246857503a900ce04d8005091a12d425984ad044e31a2015c07904d5007e0108852803b037c0174019a7620372007c5ab010a0f6c20d40058056001401a800f0056001411f800b045211a2007c019013600ac0078005026e159402884b3007224bc00e826b050a002c02f803b095e0b0402681f9009d007600c809b096624bc015823700b2001400e8585006601241d98085003e4f64141403380b200140158019003a16140194051805608dc02c81370aca001400c801d0b0a01442d5892f00ba00ce0198067117d) (ReplayFast.packedGroup 6 0xe0048003160e00e408880bd0c4a36ec3b3834f001a0074024400d80720054004811101120994646823700fa2dda005c009160d00160048b76800700e400a8003000a0444003800b028210b40d0804b044a0694007800d065a03d406c80c9046e156c06d820d208d003e025813302f2091c007855b0026023c06d8380802700e402581790222161c12480b30912526c281850f01b6004c07283f105c60252005c039002a00140018111003a10b4112807100160cb40068247001f0924243400d807200848da400b807201c4429802f01ea091c4e392a7090d001607580038072044400385870006002c00285f70232000c00585f700e200340658486801b007401d8002801704dc00e8127000700e40068111003a002c0078229046e00640018a930052092412080b31ada01ac03d8068805300e400a80090222000c0a5838b058201fc1d580ef066a0dac0638103028a2eec0b5829b2841006601c80150222007411b800f04520064124824500520cb407a855b10a6083405a4029807204447eb90c1236a43ec05780430eda5a548dc40198b5602ca006c039002a044400e800b001e08a43dd86a10f6215f402180af00320cb43a782410dca329c3b681b90e7e03440064019807204442be87bb003a07cca92400f8072044400780190001003e00a803902225fd400790c500520cb410c91b48053002401c8111003a0c6c409927d2602029c7b8400f803a00a4004831b1026204493e92a30672003a014c015065a086401c8111004346ec2278f66803b055c01e400b802a00e40888247015a160c005832d023e596c8da8e050e9e482c3e3844d0886113c42d91bb05ce08a4893400b807200540888247003a1eec350874f0662002c34f82430dca06f402b9651030d002e00a80390222001c123874f06621a843dd80ad029601bc00580cd0b921e943d487af24c64cc4451982d00421cfc0e480390086052c19c87d70f6a202416680f32dde05bc08d8125074e039c818402180720444311801900a100760048039002a044400382470636204c408927d2546003c19c91b5066a60b4052400f807204448628f2500720444050844f03ee432c114909c80175fe4017816e801300e40888039002a002404d8037006a01cc18a8575005e03540878137001610b4b3e93f101de0924120824705ae54943fa800f007200dc0398399004216848f991f122ae00748864021873247848ef9153220200762f386530d921eda007d1cb0b42474a005c039006e01cc89d85a12269002600a8039005a0c44005802901e200dc01a83ab00121a3c06584af01a617b40c48899003a0172004c015007200b41888035005200dc2ba80d5005e08dc005803f0b3e0024081800f000609ac15680211439003e022800e801300540168311006a01fc01b857504620c5400580290b0a195c32c87850426386c004804f1c2100b600a803900521b5c00587bb006a08a4050802d005201342be400b802a00d4005404d802a00e401a81f703f6033c32988cb113a034a016c015006a1fbc93e823106721a82014c015006e00d400b805b00be00b42d080290faa08a411884eb0ef607cc02c4029802a00dc188802f0072005401a831107560c5401b80e901e216340268029004e0184791831f013e081c38e85ed058a064c03c8c98805b005401b8575125e00d42d3802d07561742030c015006e01340cb8a06805b00e400a8037125e087c02d8035002e0c44097862300c2101c1938015006e15d42d380350b0a01342ac813f008a08a411b920709ca0214bbc82590eaa04140164061806e15d4452892f009a018405f888080bf05ec00a803900b600d400b803700e6017c03283a700ce0c4407f87d501be0faa033c0150072016c01b8035002e017c032851b074e15d40398315003a2264028806700ee01d406f883f01aa14f41ce842b0b42096c89886db02ea229c02c4075805e00da00ec039006e48bc00e952a80cb294c01c801500ca00dc01a81390756321c0138c13184501960268afe80bf005401a80c9006e15d42c2852d2cc203b401481230269017601c8015006e15d42c280d311323b4c067807f00ba14b409a405d8072005401a80d311323b4c06783ab00c9016e00a8035002e03c401b868f019619542fa967d00ba016c02f806580ca00e400a80d3112e01346c693fb1695019601c801501a6228441c818b112e4b8401b858d009a050ca1e815280bf1ab40bd405d807200543478037006a087c06986af0756226476980ce80b700e400a868f006e034c44c922f1da654ac067801c80b3005401c803500b20c4436e8793014258aa02cc015007200d4b2a81f701423e3a027c177067100fe01c8111007e4792026c431006f00dc01c404981ee02f42ad80ab062a01d40c6817f03fd00fe00a8039022200d403991e31efe028411890cf045244dc1a783110d1e194c0fe87ef24fa0ce400d91cc8057044401f402180de00aa00cc0390dae113c3dd4015807200542c6804c802b00540a58160802b127c00a86250031005600a858d02c2005405c802106ca05a42ba89110ba205ec2764015807205cc0888015007200dc25882af25fa45e200ac039006e237401c803711b600e400c8429011a012401b973b10ce045c0d384b106c611dc43780d702e6094c00a401980321272024c039006e))) (q (ReplayFast.packedGroup 5 0x6c0118029031e0052014c0130b1a00a402f803e8047064c009401b8862004e258801b007a00440078173002604dc11f8022803700f4007816d002217dc065801a807b003c0b9816d0022004c867834f1c46387c8e6803d0cd208a47bf913700b6015c02c80431026019c0274043807a03a4007817302da004400990cf239a010c2f5927d251a06641d7815d23cd019e17382e510ba0ce444b87d12a0a020201ec00f02e6019a009c0eb085a019a008c00f0026055c008401382ae0594000808900fe15d41178157007a1684009403182ae10c4008c1730079003e001800f043e00441658012802b00c400a40738302005201cc1710071009e00a802700710026004814480e3028c01c406b98260052034c4410071019e4e3803880cb045400a406382160052030c1090071017e18f803880bb030c01c405b814200e202cc4430071015e226803880ab159c01c405386d60052028c2c70029013e004831a809b0024660404b810e00e2024c0a90071011e0048d7c808b00245654041801235fa01fc009176d00ee0048ab8806f002452d403580122afa017c00918f500ae1bb80148053002456c402180122d6200ec009168d00660048b0c802f00245ad40118012003c02486250006087c2468062801f00e40048015002e000c10f80110ece004c0078231046e05bc78c813f20fa405405380191ce20384224824704be419a00cc045010a481c029876d203d005e001821f00221d9c00b816f2105005e01c80210026005c227816f20dd004e01c81570cea5eba008c0390006087c00980390012000c1eb821f001e00740088017091a12c40aa973b10e621b43d7889d019a02b40b780390006123444d906f0916113c095401180de030402384b10a0a05bc0458fa5030a1d6a007c00f002207b4be28340802300e400a80090056004401480030816087c7ba8db5082e38fc209800f1e32006414683d7091a161c7ab836b1ede056c0ac8efb0a2a54f402a86f51a863cb42f581c72c2a25940c187d70ad6147c1638815005a3664acd831a805718940074029807200ac001840b082e0f5c008802f1fba113c01483d0805f02f4007402d80123232015c0390006102c20b83d7015a0304008826d005304a40814011801e000c10f82ca801f000c10f84b10072000c246821f082e102c00e8623002241bc738844f0182420c07885ed001d0046001821f02dd003e01c8015001200442278051112e2284931930f2e762d44b2d96a7001d00467ee823d048e0104008401d8006087c00e802182de3c6200ec003043e12c200cc0390027055c33a80a909623e32007ccc700fe0402006c02b0071) (q (ReplayFast.packedGroup 3 0x6002815702ca0004004804b009201a43d287a924c64cc412e8053067a01c2002c0370012063c11b85ab002a0012001c007001200b40be8003001a00c40369346800f00d4004817d000600bc02a8009110a21a441e803910ce045c02e8061009605f4003816f0076011400f857901c5002600984310012005c014400980460024007802100a200441d58073103e00940154017802208da007c009002e0024009800f003a008c0328027003100260118013001e00f4004804100d6009c0264009804600f4009801b00de00cc03180b1119a009c004403d8026163402f801b00de004400783ab029a011a00dc011046e) (ReplayFast.packedGroup 0 0x6e000400184310015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38444 : (runProg 6 (evenMask 217) (s38444,get4 s38444 0) p38444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h88 h90 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7271 u64 64),(R u1 Z3 1)⟩,⟨(R u87 Z1070 87),(R Z4732 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1866,Z5487,Z1866,Z1866⟩,⟨Z2574,(R Z6599 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z177,Z3794,(R Z7393 u16 16),Z177⟩,⟨Z1360,(R (R Z5010 u76 76) u126 126),Z1360,Z1360⟩,⟨Z2038,(R (R (R Z5639 u26 26) u90 90) u120 120),Z2038,Z2038⟩,⟨Z2779,(R Z6792 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4116 u76 76) u126 126),Z7553,(R u107 Z556 107)⟩,⟨Z1513,(R (R Z5242 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u107 Z2227 107),(R Z5744 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),(R (R Z6917 u16 16) u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,(R (R (R Z4457 u26 26) u90 90) u124 124),(R Z7767 u64 64),Z883⟩,⟨(R u88 Z1660 88),Z5365,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5854 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3324,(R Z7027 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R Z7321 u16 16),(R u65 Z27 65)⟩,⟨Z1115,(R Z4941 u76 76),Z1115,Z1115⟩,⟨Z1887,(R (R Z5591 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2626,(R Z6670 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3831,Z7419,(R u8 Z251 8)⟩,⟨Z1392,(R (R Z5033 u76 76) u124 124),Z1392,Z1392⟩,⟨(R u8 Z2059 8),Z5655,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2813 u23 23),Z6834,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4246 u126 126),Z7601,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1548 78),Z5268,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2247 43),(R Z5766 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3111 45),(R Z6938 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z960,Z4512,(R Z7786 u64 64),Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5396,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2481,Z6005,Z2481,Z2481⟩,⟨Z3380,(R Z7065 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R Z7353 u16 16),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4962 u76 76) u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1949,(R (R Z5607 u26 26) u90 90),Z1949,Z1949⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6732 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3868,Z7462,(R u8 Z354 8)⟩,⟨Z1423,(R Z5050 u76 76),Z1423,Z1423⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z5691 u126 126),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6853,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4326,Z7698,(R u78 (R Z719 u70 70) 78)⟩,⟨(R u87 Z1600 87),Z5291,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2311 45),Z5789,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3184 u64 64),(R Z6967 u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z997,Z4588,(R Z7811 u64 64),Z997⟩,⟨Z1775,(R (R Z5433 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z6242 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3437,Z7129,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7373 u16 16),(R u65 Z117 65)⟩,⟨(R u88 Z1238 88),(R Z4992 u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1983,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z6769 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z463,(R Z4060 u76 76),Z7513,Z463⟩,⟨Z1468,Z5211,Z1468,Z1468⟩,⟨Z2202,(R Z5721 u120 120),Z2202,Z2202⟩,⟨Z2960,(R Z6880 u64 64),Z2960,Z2960⟩⟩,⟨⟨Z774,(R (R Z4433 u26 26) u90 90),Z7737,Z774⟩,⟨(R u87 Z1616 87),(R Z5324 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2328 109),(R Z5820 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3262,(R Z7005 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u88 Z1027 88),(R Z4644 u126 126),Z7838,(R u88 Z1027 88)⟩,⟨(R u107 Z1830 107),Z5454,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z6410,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,Z7159,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7297 u16 16),(R u1 Z9 1)⟩,⟨(R u87 Z1083 87),(R Z4926 u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1874,(R Z5495 u120 120),Z1874,Z1874⟩,⟨(R u49 Z2587 49),Z6610,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3813,Z7398,(R Z190 u72 72)⟩,⟨Z1368,(R (R Z5019 u76 76) u126 126),Z1368,Z1368⟩,⟨Z2047,(R (R (R Z5643 u26 26) u90 90) u120 120),Z2047,Z2047⟩,⟨(R (R Z2784 u120 120) u126 126),Z6801,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z573,(R (R Z4204 u26 26) u90 90),Z7558,Z573⟩,⟨Z1517,(R (R Z5246 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2232 107),(R Z5751 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R (R Z6923 u16 16) u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4464 u26 26) u90 90) u126 126),Z7771,(R Z907 u26 26)⟩,⟨(R u88 Z1665 88),(R Z5370 u124 124),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5859 u120 120),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3328,(R Z7031 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7325 u16 16),(R u65 Z31 65)⟩,⟨(R u88 Z1125 88),(R Z4946 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1892 45),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2639,(R (R Z6715 u16 16) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z263 8),Z3845,Z7444,(R u8 Z263 8)⟩,⟨Z1401,(R Z5037 u76 76),Z1401,Z1401⟩,⟨Z2063,Z5665,Z2063,Z2063⟩,⟨(R u87 Z2831 87),Z6841,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4269,Z7607,(R u109 Z657 109)⟩,⟨Z1572,(R Z5273 u120 120),Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R Z5770 u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),(R Z6942 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z970,Z4532,(R Z7790 u64 64),Z970⟩,⟨Z1746,Z5402,Z1746,Z1746⟩,⟨Z2485,(R Z6026 u64 64),Z2485,Z2485⟩,⟨Z3394,Z7076,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R Z7358 u16 16),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R (R Z4980 u26 26) u76 76) u90 90),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1956,(R (R Z5611 u26 26) u90 90),Z1956,Z1956⟩,⟨(R (R Z2680 u120 120) u124 124),Z6738,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3876,Z7474,(R (R u8 Z375 8) u16 16)⟩,⟨Z1433,(R (R Z5055 u76 76) u124 124),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5703 u120 120) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z6862 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4364 u126 126),Z7706,(R u78 (R Z723 u70 70) 78)⟩,⟨Z1604,Z5297,Z1604,Z1604⟩,⟨(R u109 Z2315 109),(R Z5798 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R Z6987 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1004,Z4604,Z7818,Z1004⟩,⟨Z1780,(R (R Z5437 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6278 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,Z7137,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7377 u16 16),(R u65 Z128 65)⟩,⟨(R Z1275 u26 26),(R Z4996 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z1992 u70 70),(R (R Z5627 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,(R Z6773 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z4072 u26 26) u76 76) u90 90),(R Z7530 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨Z1477,Z5216,Z1477,Z1477⟩,⟨(R u43 Z2212 43),Z5725,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6886 u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4438 u26 26) u90 90),Z7744,(R u78 Z807 78)⟩,⟨Z1625,(R (R Z5343 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u45 Z2332 45),(R Z5830 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7011 u70 70),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1031,(R Z4680 u120 120),Z7844,Z1031⟩,⟨Z1849,(R Z5461 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3510,Z7164,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R Z7303 u16 16),(R u65 Z19 65)⟩,⟨Z1101,(R Z4930 u76 76),Z1101,Z1101⟩,⟨Z1879,(R Z5505 u120 120),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3820,Z7406,(R u1 Z200 1)⟩,⟨Z1382,(R Z5023 u76 76),Z1382,Z1382⟩,⟨Z2051,(R (R (R (R Z5647 u26 26) u90 90) u120 120) u124 124),Z2051,Z2051⟩,⟨Z2789,Z6808,Z2789,Z2789⟩⟩,⟨⟨(R Z588 u16 16),Z4215,(R Z7587 u64 64),(R Z588 u16 16)⟩,⟨Z1523,Z5259,Z1523,Z1523⟩,⟨(R u107 Z2239 107),Z5755,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R (R Z6927 u16 16) u70 70),Z3067,Z3067⟩⟩,⟨⟨(R Z931 u90 90),Z4477,Z7777,(R Z931 u90 90)⟩,⟨(R u88 Z1669 88),Z5375,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R Z2457 u16 16),(R (R Z5864 u120 120) u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3341,(R (R Z7036 u64 64) u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7330 u16 16),(R u1 Z36 1)⟩,⟨(R u88 Z1134 88),(R (R (R Z4953 u26 26) u76 76) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1905 45),(R (R Z5599 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2647,(R Z6721 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z309 8),Z3858,Z7453,(R u8 Z309 8)⟩,⟨Z1410,(R Z5041 u76 76),Z1410,Z1410⟩,⟨(R u8 Z2067 8),Z5674,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2841,Z6845,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z664 109),Z4292,(R Z7617 u64 64),(R u109 Z664 109)⟩,⟨Z1578,Z5277,Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R Z5776 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),(R Z6953 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4548 u126 126),(R Z7795 u64 64),(R u87 Z980 87)⟩,⟨Z1756,(R (R Z5412 u120 120) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z6078 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3412,Z7087,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3708,(R Z7363 u16 16),(R Z87 u70 70)⟩,⟨(R u87 Z1189 87),(R (R (R Z4984 u26 26) u76 76) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1964,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1964,Z1964⟩,⟨(R u49 Z2692 49),Z6742,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z406,Z3881,Z7479,Z406⟩,⟨(R (R Z1460 u76 76) u90 90),Z5200,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2155,Z5709,Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z6870,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4424 u26 26) u90 90),Z7718,(R Z748 u16 16)⟩,⟨Z1608,(R Z5305 u126 126),Z1608,Z1608⟩,⟨(R u109 Z2320 109),Z5806,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3239,(R Z6995 u70 70),Z3239,Z3239⟩⟩,⟨⟨(R Z1014 u24 24),Z4617,Z7828,(R Z1014 u24 24)⟩,⟨(R u43 Z1789 43),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6298,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,Z7141,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3763,(R Z7383 u16 16),(R u8 Z146 8)⟩,⟨Z1292,(R Z5001 u76 76),Z1292,Z1292⟩,⟨Z1996,(R (R Z5631 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2748,(R (R Z6778 u16 16) u64 64),Z2748,Z2748⟩⟩,⟨⟨Z512,(R Z4080 u76 76),Z7534,Z512⟩,⟨Z1493,Z5221,Z1493,Z1493⟩,⟨(R u43 Z2217 43),Z5731,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6893 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4445 u26 26) u90 90),(R Z7753 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5347 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R Z5843 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7016 u70 70),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1035,(R Z4696 u120 120),(R Z7850 u64 64),Z1035⟩,⟨Z1856,(R Z5478 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3522,(R Z7172 u64 64),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7314 u16 16),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z4935 u76 76) u126 126),Z1105,Z1105⟩,⟨Z1883,(R (R Z5587 u26 26) u90 90),Z1883,Z1883⟩,⟨(R u113 Z2613 113),Z6658,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,Z7414,(R u65 Z237 65)⟩,⟨Z1387,(R Z5028 u76 76),Z1387,Z1387⟩,⟨Z2055,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2055,Z2055⟩,⟨Z2795,(R Z6817 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z618,Z4232,Z7597,Z618⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5264 u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u43 Z2243 43),Z5760,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3077 u64 64),(R (R (R Z6931 u16 16) u64 64) u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,(R Z4501 u124 124),(R Z7781 u64 64),Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5387 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2475,(R (R Z5872 u124 124) u126 126),Z2475,Z2475⟩,⟨Z3359,(R Z7060 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R Z7345 u16 16),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4958 u76 76),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u109 Z1930 109),(R (R Z5603 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,(R Z6725 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u87 Z343 87),Z3862,Z7457,(R u87 Z343 87)⟩,⟨Z1418,(R (R Z5045 u76 76) u126 126),Z1418,Z1418⟩,⟨Z2077,Z5680,Z2077,Z2077⟩,⟨(R Z2861 u64 64),Z6849,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4317 u26 26) u90 90),(R Z7626 u64 64),(R u78 Z709 78)⟩,⟨Z1585,Z5284,Z1585,Z1585⟩,⟨(R u45 Z2306 45),(R Z5785 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3179 u64 64),(R Z6962 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z989,Z4572,Z7803,Z989⟩,⟨Z1771,(R Z5416 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z6108 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3432,(R Z7106 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7367 u16 16),(R u1 Z100 1)⟩,⟨(R u87 Z1200 87),(R (R (R (R Z4988 u26 26) u76 76) u90 90) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1972,(R (R Z5619 u26 26) u90 90),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7485 u64 64),(R u65 Z437 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5206 u126 126),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2178,(R Z5714 u124 124),Z2178,Z2178⟩,⟨Z2949,Z6874,Z2949,Z2949⟩⟩,⟨⟨Z756,(R (R Z4429 u26 26) u90 90),Z7733,Z756⟩,⟨(R u87 Z1612 87),(R (R Z5310 u124 124) u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2324 109),(R Z5815 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3252,(R Z7001 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u88 Z1021 88),Z4630,Z7833,(R u88 Z1021 88)⟩,⟨(R u107 Z1818 107),(R Z5450 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z6348 u64 64),Z2522,Z2522⟩,⟨Z3495,Z7147,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3769,(R (R Z7387 u16 16) u64 64),(R u8 Z159 8)⟩,⟨(R Z1302 u90 90),(R Z5005 u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2021,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2021,Z2021⟩,⟨Z2754,Z6786,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z525 43),(R Z4104 u76 76),(R Z7538 u64 64),(R u43 Z525 43)⟩,⟨Z1501,(R (R Z5238 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u43 Z2223 43),Z5737,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),(R Z6898 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4452 u26 26) u90 90),(R Z7758 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1653 88),(R (R Z5351 u26 26) u90 90),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5847 u120 120) u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3320,(R Z7023 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z4716 u120 120) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1861,Z5483,Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R Z6566 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3553,Z7258,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7289 u64 64),(R u1 Z5 1)⟩,⟨(R u87 Z1071 87),(R Z4921 u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1867,(R Z5491 u124 124),Z1867,Z1867⟩,⟨Z2575,(R Z6600 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z183,Z3799,(R (R Z7394 u16 16) u64 64),Z183⟩,⟨Z1361,(R Z5011 u76 76),Z1361,Z1361⟩,⟨Z2043,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2043,Z2043⟩,⟨(R (R Z2781 u120 120) u126 126),Z6796,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4120 u76 76),Z7554,(R u107 Z557 107)⟩,⟨Z1514,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1514,Z1514⟩,⟨(R u107 Z2228 107),(R (R Z5748 u120 120) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R (R Z6918 u16 16) u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7768 u64 64),(R Z904 u26 26)⟩,⟨(R u88 Z1662 88),Z5366,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5855 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3325,(R Z7028 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7322 u16 16),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),(R Z4942 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1888,(R (R Z5592 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2628,(R Z6671 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z257,Z3832,Z7420,Z257⟩,⟨Z1393,(R (R Z5034 u76 76) u126 126),Z1393,Z1393⟩,⟨Z2060,(R Z5659 u120 120),Z2060,Z2060⟩,⟨Z2827,(R Z6838 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4248 u126 126),Z7602,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1553 78),Z5269,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2248 43),Z5767,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3113 45),(R Z6939 u70 70),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z962 u23 23),Z4518,Z7787,(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5398,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,Z6006,Z2482,Z2482⟩,⟨Z3382,(R Z7066 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R Z7354 u16 16),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4963 u76 76) u124 124),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1950,(R (R Z5608 u26 26) u90 90),Z1950,Z1950⟩,⟨(R Z2677 u120 120),Z6733,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,(R Z7467 u64 64),(R u8 Z357 8)⟩,⟨Z1430,(R (R (R Z5051 u76 76) u120 120) u124 124),Z1430,Z1430⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5694 u120 120),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2893,Z6854,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z720 78),Z4340,Z7700,(R u78 Z720 78)⟩,⟨Z1601,Z5293,Z1601,Z1601⟩,⟨(R u45 Z2312 45),Z5791,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z6968 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z998,Z4592,(R Z7814 u64 64),Z998⟩,⟨Z1776,(R (R Z5434 u26 26) u90 90),Z1776,Z1776⟩,⟨(R u113 Z2510 113),(R Z6262 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3439,Z7131,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7374 u16 16),(R u65 Z118 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z4993 u76 76),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1986,(R (R Z5624 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z6770 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z474,(R Z4062 u76 76),Z7522,Z474⟩,⟨Z1471,Z5213,Z1471,Z1471⟩,⟨Z2203,(R Z5722 u124 124),Z2203,Z2203⟩,⟨(R Z2968 u26 26),(R Z6882 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z775,(R (R Z4434 u26 26) u90 90),(R Z7740 u64 64),Z775⟩,⟨Z1617,(R (R Z5340 u26 26) u90 90),Z1617,Z1617⟩,⟨Z2329,(R Z5821 u126 126),Z2329,Z2329⟩,⟨Z3263,(R Z7006 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1028 88),Z4648,(R Z7839 u64 64),(R u88 Z1028 88)⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6414,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z7160,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R Z7298 u16 16),(R u1 Z14 1)⟩,⟨Z1093,(R Z4927 u76 76),Z1093,Z1093⟩,⟨Z1875,(R Z5499 u120 120),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z6614,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3816,Z7401,(R (R Z192 u72 72) u76 76)⟩,⟨Z1369,(R Z5020 u76 76),Z1369,Z1369⟩,⟨Z2048,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2048,Z2048⟩,⟨(R Z2785 u126 126),Z6802,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z579,Z4206,(R Z7560 u64 64),Z579⟩,⟨Z1518,(R Z5255 u124 124),Z1518,Z1518⟩,⟨(R u107 Z2233 107),(R Z5752 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R (R Z6924 u16 16) u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4466 u26 26) u90 90),Z7772,(R Z908 u26 26)⟩,⟨(R u88 Z1666 88),(R Z5371 u126 126),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5860 u124 124) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3333,(R Z7032 u70 70),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7326 u16 16),(R u65 Z32 65)⟩,⟨Z1128,(R (R Z4949 u76 76) u124 124),Z1128,Z1128⟩,⟨(R u45 Z1898 45),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2640,(R Z6716 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R Z272 u14 14),Z3847,Z7447,(R Z272 u14 14)⟩,⟨Z1407,(R (R Z5038 u76 76) u120 120),Z1407,Z1407⟩,⟨(R u8 Z2064 8),(R Z5669 u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2832 87),Z6842,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4271,Z7608,(R u109 Z659 109)⟩,⟨Z1573,(R Z5274 u124 124),Z1573,Z1573⟩,⟨(R u43 Z2252 43),(R Z5771 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3143 109),(R Z6943 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z971,(R Z4540 u120 120),Z7791,Z971⟩,⟨Z1748,Z5403,Z1748,Z1748⟩,⟨(R u49 Z2490 49),(R Z6050 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,Z7078,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R Z7360 u16 16),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R (R Z4981 u26 26) u76 76) u90 90),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1959,(R (R Z5612 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2681,Z6739,Z2681,Z2681⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3877,Z7475,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R Z1435 u26 26),(R (R Z5056 u76 76) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5705 u124 124) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z6863,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z4366,Z7708,Z724⟩,⟨Z1605,(R Z5300 u124 124),Z1605,Z1605⟩,⟨(R u109 Z2316 109),Z5802,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),(R (R Z6991 u64 64) u70 70),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1005,(R Z4608 u120 120),Z7819,Z1005⟩,⟨Z1781,(R (R Z5438 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6285 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,Z7138,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7378 u16 16),(R u65 Z130 65)⟩,⟨(R Z1276 u26 26),(R Z4997 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z1993 u70 70),(R (R (R Z5628 u26 26) u90 90) u120 120),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2736,(R Z6774 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z492 78),(R Z4076 u76 76),Z7531,(R u78 Z492 78)⟩,⟨Z1480,(R Z5218 u120 120),Z1480,Z1480⟩,⟨(R u43 Z2213 43),(R Z5728 u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6887 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z813,(R (R Z4440 u26 26) u90 90),Z7745,Z813⟩,⟨Z1626,(R (R Z5344 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u45 Z2334 45),(R (R Z5833 u120 120) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7012 u70 70),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z1032 88),(R Z4684 u124 124),(R Z7845 u64 64),(R u88 Z1032 88)⟩,⟨Z1850,(R Z5462 u126 126),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,Z7165,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,(R Z7304 u16 16),(R u65 Z20 65)⟩,⟨Z1102,(R Z4931 u76 76),Z1102,Z1102⟩,⟨Z1880,(R (R Z5506 u124 124) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2604 113),Z6638,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7408,(R u1 Z206 1)⟩,⟨Z1383,(R (R Z5025 u76 76) u120 120),Z1383,Z1383⟩,⟨Z2052,(R (R (R (R Z5648 u26 26) u90 90) u120 120) u126 126),Z2052,Z2052⟩,⟨Z2790,Z6809,Z2790,Z2790⟩⟩,⟨⟨Z589,Z4217,Z7588,Z589⟩,⟨Z1528,Z5260,Z1528,Z1528⟩,⟨(R u107 Z2240 107),(R Z5757 u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),(R (R Z6928 u16 16) u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z932,Z4484,Z7778,Z932⟩,⟨Z1670,Z5381,Z1670,Z1670⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5866 u124 124) u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3351,(R Z7053 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7331 u16 16) u64 64),(R u1 Z37 1)⟩,⟨(R u88 Z1136 88),(R Z4954 u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1918 109),(R (R Z5600 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R Z6722 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R Z326 u23 23),Z3859,Z7454,(R Z326 u23 23)⟩,⟨Z1411,(R Z5042 u76 76),Z1411,Z1411⟩,⟨(R u8 Z2068 8),(R Z5676 u120 120),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2843,Z6846,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z698 78),(R Z4300 u120 120),Z7618,(R u78 Z698 78)⟩,⟨Z1579,Z5279,Z1579,Z1579⟩,⟨(R u45 Z2299 45),(R Z5781 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z6954 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z981 87),Z4556,(R Z7796 u64 64),(R u87 Z981 87)⟩,⟨Z1768,(R (R Z5413 u120 120) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R Z6086 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3413,Z7089,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7364 u16 16),Z88⟩,⟨(R u87 Z1190 87),(R (R (R Z4985 u26 26) u76 76) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1965,(R (R Z5616 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z6747 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,Z7480,(R u1 Z408 1)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5201,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2175,Z5710,Z2175,Z2175⟩,⟨Z2942,Z6871,Z2942,Z2942⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4425 u26 26) u90 90),Z7719,(R Z749 u16 16)⟩,⟨(R u87 Z1609 87),(R (R Z5307 u120 120) u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2321 109),(R Z5807 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3241,(R Z6997 u70 70),Z3241,Z3241⟩⟩,⟨⟨(R Z1015 u24 24),Z4620,(R Z7829 u64 64),(R Z1015 u24 24)⟩,⟨(R u43 Z1801 43),(R (R Z5442 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),Z6314,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7142,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3764,(R Z7384 u16 16),(R u8 Z152 8)⟩,⟨Z1293,(R Z5002 u76 76),Z1293,Z1293⟩,⟨Z2017,(R (R Z5632 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2749,Z6779,Z2749,Z2749⟩⟩,⟨⟨(R u43 Z519 43),(R Z4088 u76 76),Z7535,(R u43 Z519 43)⟩,⟨Z1497,(R (R Z5235 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u43 Z2218 43),(R Z5734 u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6895 u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4448 u26 26) u90 90),Z7754,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z5348 u26 26) u90 90) u120 120),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R Z5844 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7018 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z1039,(R Z4700 u124 124),(R Z7851 u64 64),Z1039⟩,⟨Z1858,(R Z5479 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6446 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3524,(R Z7175 u16 16),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7315 u16 16),(R u65 Z24 65)⟩,⟨Z1112,(R Z4936 u76 76),Z1112,Z1112⟩,⟨Z1884,(R (R Z5588 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7415,(R u65 Z239 65)⟩,⟨Z1388,(R Z5029 u76 76),Z1388,Z1388⟩,⟨(R u8 Z2056 8),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2801,Z6829,Z2801,Z2801⟩⟩,⟨⟨(R u45 Z631 45),Z4236,Z7598,(R u45 Z631 45)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5265 u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2244 43),Z5761,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3078 u64 64),(R Z6933 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4503 u124 124),Z7782,(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5388 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2478,(R Z5966 u16 16),Z2478,Z2478⟩,⟨Z3372,(R Z7062 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R Z7347 u16 16),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4959 u76 76),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u109 Z1931 109),(R (R (R Z5604 u26 26) u90 90) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R Z6727 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z345 87),Z3863,Z7458,(R u87 Z345 87)⟩,⟨Z1419,(R Z5046 u76 76),Z1419,Z1419⟩,⟨Z2080,(R Z5685 u126 126),Z2080,Z2080⟩,⟨(R (R Z2862 u24 24) u64 64),Z6850,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4318 u26 26) u90 90),(R Z7629 u64 64),(R u78 Z710 78)⟩,⟨Z1588,Z5285,Z1588,Z1588⟩,⟨(R u45 Z2308 45),(R (R Z5786 u124 124) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3180 u64 64),(R Z6963 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z991,(R Z4576 u120 120),Z7804,Z991⟩,⟨Z1772,(R Z5417 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,Z7122,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R (R Z7369 u16 16) u64 64),(R u1 Z104 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R (R (R Z4989 u26 26) u76 76) u90 90) u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1975,(R (R Z5620 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z6764 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R Z7488 u64 64),(R u65 Z440 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5207,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2196,(R Z5715 u126 126),Z2196,Z2196⟩,⟨Z2952,Z6875,Z2952,Z2952⟩⟩,⟨⟨Z758,(R (R Z4430 u26 26) u90 90),Z7734,Z758⟩,⟨(R u87 Z1613 87),(R Z5312 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2325 109),(R Z5816 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z7002 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1022 88),Z4632,Z7834,(R u88 Z1022 88)⟩,⟨(R u107 Z1819 107),(R Z5451 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,(R Z7151 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3773,(R Z7388 u16 16),(R u8 Z160 8)⟩,⟨(R Z1304 u90 90),(R Z5007 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2022,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2022,Z2022⟩,⟨Z2757,Z6787,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4108 u76 76) u120 120),Z7540,(R u43 Z531 43)⟩,⟨Z1503,(R (R Z5239 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2224 43),Z5738,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3007 43),(R (R Z6900 u64 64) u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4453 u26 26) u90 90) u120 120),(R Z7762 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1656 88),Z5353,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5848 u120 120) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3321,(R Z7024 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4720 u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1862,(R Z5484 u120 120),Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6578,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3555,Z7260,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R Z7293 u16 16),(R u1 Z7 1)⟩,⟨(R u87 Z1072 87),(R Z4922 u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1869,(R Z5492 u126 126),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6605,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3800,(R Z7395 u16 16),(R (R Z188 u72 72) u76 76)⟩,⟨Z1362,(R Z5014 u76 76),Z1362,Z1362⟩,⟨Z2044,(R (R (R Z5641 u26 26) u90 90) u126 126),Z2044,Z2044⟩,⟨(R (R Z2782 u120 120) u126 126),Z6797,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4201 u26 26) u90 90),(R Z7556 u64 64),(R u107 Z558 107)⟩,⟨Z1515,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1515,Z1515⟩,⟨(R u107 Z2229 107),(R Z5749 u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R (R Z6919 u16 16) u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4460 u26 26) u90 90) u124 124),Z7769,(R Z905 u26 26)⟩,⟨Z1663,Z5367,Z1663,Z1663⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5856,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3326,(R Z7029 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7323 u16 16),(R u65 Z29 65)⟩,⟨(R u88 Z1122 88),(R Z4944 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1889,(R (R Z5593 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2633,(R Z6672 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R u8 Z259 8),Z3842,(R Z7422 u64 64),(R u8 Z259 8)⟩,⟨Z1398,(R Z5035 u76 76),Z1398,Z1398⟩,⟨Z2061,(R Z5660 u124 124),Z2061,Z2061⟩,⟨(R u87 Z2828 87),Z6839,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4252,(R Z7604 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1559 78),Z5270,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2249 43),Z5768,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3115 45),(R Z6940 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u87 Z967 87),Z4520,Z7788,(R u87 Z967 87)⟩,⟨Z1731,(R Z5400 u124 124),Z1731,Z1731⟩,⟨Z2483,Z6007,Z2483,Z2483⟩,⟨Z3392,(R (R Z7067 u16 16) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z7356 u16 16),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4965 u76 76),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1953,(R (R Z5609 u26 26) u90 90),Z1953,Z1953⟩,⟨(R Z2678 u124 124),Z6734,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3874,Z7468,(R u8 Z360 8)⟩,⟨Z1431,(R (R (R Z5052 u76 76) u120 120) u126 126),Z1431,Z1431⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z5699 u124 124),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u49 Z2895 49),(R Z6855 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4348,Z7701,(R u78 (R Z721 u70 70) 78)⟩,⟨Z1602,(R Z5295 u124 124),Z1602,Z1602⟩,⟨(R u109 Z2313 109),(R Z5792 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z999,Z4596,(R Z7816 u64 64),Z999⟩,⟨Z1778,(R (R Z5435 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6270 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7375 u16 16),(R u65 Z125 65)⟩,⟨Z1254,(R Z4994 u76 76),Z1254,Z1254⟩,⟨Z1990,(R (R Z5625 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z6771 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4064 u76 76),Z7525,(R (R Z480 u14 14) u26 26)⟩,⟨Z1474,Z5214,Z1474,Z1474⟩,⟨Z2204,(R Z5723 u126 126),Z2204,Z2204⟩,⟨(R Z2970 u26 26),(R Z6883 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z776,(R (R Z4436 u26 26) u90 90),Z7742,Z776⟩,⟨(R u87 Z1618 87),(R (R Z5341 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),Z5822,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,(R (R Z7008 u64 64) u70 70),Z3300,Z3300⟩⟩,⟨⟨Z1029,Z4654,(R Z7841 u64 64),Z1029⟩,⟨Z1840,Z5456,Z1840,Z1840⟩,⟨(R u49 Z2529 49),Z6418,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7161,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7301 u16 16),(R u1 Z16 1)⟩,⟨Z1095,(R Z4928 u76 76),Z1095,Z1095⟩,⟨Z1876,(R (R Z5503 u120 120) u124 124),Z1876,Z1876⟩,⟨(R u49 Z2591 49),Z6618,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3817,Z7402,(R (R Z193 u72 72) u76 76)⟩,⟨Z1371,(R Z5021 u76 76),Z1371,Z1371⟩,⟨Z2049,(R (R (R Z5645 u26 26) u90 90) u126 126),Z2049,Z2049⟩,⟨(R (R Z2786 u120 120) u126 126),Z6803,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4208,(R Z7563 u64 64),(R Z586 u16 16)⟩,⟨Z1519,(R Z5256 u126 126),Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z5753,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3061,(R (R Z6925 u16 16) u70 70),Z3061,Z3061⟩⟩,⟨⟨Z921,(R (R Z4468 u26 26) u90 90),(R Z7775 u64 64),Z921⟩,⟨Z1667,Z5372,Z1667,Z1667⟩,⟨Z2435,(R Z5861 u124 124),Z2435,Z2435⟩,⟨Z3337,(R (R Z7033 u64 64) u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7327 u16 16),(R u65 Z34 65)⟩,⟨Z1130,(R (R Z4950 u76 76) u126 126),Z1130,Z1130⟩,⟨(R u45 Z1899 45),(R (R Z5597 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2645,(R Z6717 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3848,Z7448,Z300⟩,⟨Z1408,(R (R Z5039 u76 76) u124 124),Z1408,Z1408⟩,⟨(R u8 Z2065 8),(R Z5670 u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2833 87),Z6843,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4280,(R Z7611 u64 64),(R u109 Z660 109)⟩,⟨Z1575,(R Z5275 u126 126),Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R Z5772 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),(R (R Z6945 u64 64) u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z972,(R Z4544 u124 124),Z7792,Z972⟩,⟨Z1754,(R Z5404 u120 120),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R Z6066 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3397,(R Z7081 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R Z7361 u16 16) u64 64),(R u65 Z70 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z4982 u26 26) u76 76) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1961,(R (R (R Z5613 u26 26) u90 90) u120 120),Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6740,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3878,Z7476,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R Z1437 u26 26),(R (R Z5195 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5706 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R Z6868 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4368,(R Z7711 u64 64),(R Z746 u16 16)⟩,⟨(R u87 Z1606 87),(R Z5301 u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2317 109),(R Z5803 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z6992 u70 70),Z3237,Z3237⟩⟩,⟨⟨Z1009,(R Z4612 u124 124),(R Z7822 u64 64),Z1009⟩,⟨Z1782,(R (R (R Z5439 u26 26) u90 90) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6286 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z7139,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R Z7379 u16 16),Z139⟩,⟨(R Z1278 u26 26),(R (R Z4998 u76 76) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z1994 u70 70),(R (R (R Z5629 u26 26) u90 90) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2745,(R Z6775 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u78 Z503 78),(R Z4077 u76 76),Z7532,(R u78 Z503 78)⟩,⟨Z1489,(R Z5219 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2214 43),(R Z5729 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6888 u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4441 u26 26) u90 90),(R Z7747 u64 64),(R u78 Z819 78)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5345 u26 26) u90 90),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 Z2335 45),(R Z5834 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7013 u70 70),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4688 u126 126),Z7846,(R u88 Z1033 88)⟩,⟨Z1851,Z5463,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3519,(R Z7166 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R (R Z7306 u16 16) u64 64),(R u65 Z21 65)⟩,⟨Z1103,(R Z4932 u76 76),Z1103,Z1103⟩,⟨Z1881,(R Z5507 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2605 113),(R Z6650 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R Z7410 u64 64),(R u65 Z232 65)⟩,⟨Z1384,(R (R Z5026 u76 76) u124 124),Z1384,Z1384⟩,⟨(R u8 Z2053 8),(R (R (R Z5649 u26 26) u90 90) u120 120),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2792,Z6812,Z2792,Z2792⟩⟩,⟨⟨(R Z590 u16 16),Z4220,Z7591,(R Z590 u16 16)⟩,⟨Z1534,Z5261,Z1534,Z1534⟩,⟨(R u107 Z2241 107),(R Z5758 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3074 u64 64),(R (R Z6929 u16 16) u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4492,Z7779,(R Z933 u90 90)⟩,⟨(R u88 Z1671 88),Z5382,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5867 u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3352,(R Z7058 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R Z7343 u16 16),(R u1 Z38 1)⟩,⟨Z1139,(R Z4955 u76 76),Z1139,Z1139⟩,⟨(R u109 Z1924 109),(R (R Z5601 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,(R Z6723 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u87 Z340 87),Z3860,Z7455,(R u87 Z340 87)⟩,⟨Z1412,(R (R Z5043 u76 76) u120 120),Z1412,Z1412⟩,⟨(R u8 Z2069 8),(R Z5677 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2846,(R Z6847 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z700 78),(R Z4304 u124 124),Z7619,(R u78 Z700 78)⟩,⟨Z1582,(R Z5282 u124 124),Z1582,Z1582⟩,⟨(R u45 Z2300 45),(R (R Z5783 u120 120) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R (R Z6958 u64 64) u70 70),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z982,Z4560,Z7797,Z982⟩,⟨Z1769,(R Z5414 u120 120),Z1769,Z1769⟩,⟨(R u49 Z2499 49),(R (R Z6098 u64 64) u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3417,Z7098,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7365 u16 16),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),(R (R (R Z4986 u26 26) u76 76) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1967,(R (R Z5617 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6754,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R Z7482 u64 64),(R u1 Z414 1)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5204 u120 120),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨Z2176,Z5711,Z2176,Z2176⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩,⟨⟨Z752,(R (R Z4426 u26 26) u90 90),(R Z7722 u64 64),Z752⟩,⟨Z1610,(R (R Z5308 u120 120) u126 126),Z1610,Z1610⟩,⟨(R u109 Z2322 109),(R (R Z5812 u120 120) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3244,(R Z6999 u70 70),Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1016 88),Z4624,(R Z7831 u64 64),(R u88 Z1016 88)⟩,⟨(R u43 Z1802 43),Z5443,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z6326,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R Z7144 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3765,(R Z7385 u16 16),(R u8 Z154 8)⟩,⟨Z1296,(R Z5003 u76 76),Z1296,Z1296⟩,⟨Z2018,(R (R Z5633 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2750,Z6783,Z2750,Z2750⟩⟩,⟨⟨(R u43 Z521 43),(R Z4092 u76 76),Z7536,(R u43 Z521 43)⟩,⟨Z1499,(R (R Z5236 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u43 Z2221 43),(R Z5735 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2999,(R Z6896 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4449 u26 26) u90 90),Z7755,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z5349 u26 26) u90 90) u124 124),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5845 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3318,(R (R Z7021 u64 64) u70 70),Z3318,Z3318⟩⟩,⟨⟨Z1042,(R Z4704 u126 126),(R Z7852 u64 64),Z1042⟩,⟨Z1859,Z5480,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3525,(R Z7182 u16 16),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7316 u16 16),(R u65 Z25 65)⟩,⟨Z1113,(R (R (R Z4939 u26 26) u76 76) u90 90),Z1113,Z1113⟩,⟨Z1885,(R (R Z5589 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3829,Z7417,(R Z244 u70 70)⟩,⟨Z1389,(R Z5031 u76 76),Z1389,Z1389⟩,⟨Z2057,Z5653,Z2057,Z2057⟩,⟨Z2804,Z6830,Z2804,Z2804⟩⟩,⟨⟨(R u45 Z633 45),(R Z4240 u120 120),Z7599,(R u45 Z633 45)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5266 u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2245 43),(R Z5764 u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R Z6936 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z958 u23 23),(R Z4504 u124 124),Z7783,(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5390,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2479,Z5978,Z2479,Z2479⟩,⟨Z3375,(R Z7063 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R Z7349 u16 16),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4960 u76 76),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1939,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1939,Z1939⟩,⟨Z2670,(R Z6728 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z346 87),Z3864,Z7459,(R u87 Z346 87)⟩,⟨Z1420,(R (R Z5048 u76 76) u124 124),Z1420,Z1420⟩,⟨Z2086,Z5688,Z2086,Z2086⟩,⟨(R (R Z2864 u24 24) u64 64),Z6851,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4319 u26 26) u90 90),(R Z7631 u64 64),(R u78 Z713 78)⟩,⟨Z1591,(R Z5289 u124 124),Z1591,Z1591⟩,⟨(R u45 Z2309 45),(R Z5787 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3181 u64 64),(R Z6965 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z992,(R Z4580 u124 124),Z7805,Z992⟩,⟨Z1773,(R (R Z5431 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2507 113),(R Z6166 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R Z7127 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7371 u16 16),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R (R Z4990 u26 26) u76 76) u90 90),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1980,(R (R (R Z5621 u26 26) u90 90) u120 120),Z1980,Z1980⟩,⟨(R u113 Z2718 113),(R Z6765 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u76 76),Z7492,(R u65 Z446 65)⟩,⟨Z1466,(R (R Z5209 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2197,Z5716,Z2197,Z2197⟩,⟨Z2957,Z6876,Z2957,Z2957⟩⟩,⟨⟨Z772,(R (R Z4431 u26 26) u90 90),Z7735,Z772⟩,⟨Z1614,(R (R Z5314 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z5818,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R Z7003 u70 70),Z3260,Z3260⟩⟩,⟨⟨Z1025,(R Z4636 u120 120),(R Z7836 u64 64),Z1025⟩,⟨(R u107 Z1827 107),(R Z5452 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z6378,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7157 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3774,(R (R Z7391 u16 16) u64 64),Z161⟩,⟨(R Z1305 u90 90),(R (R Z5008 u76 76) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2025,(R (R Z5637 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2759,Z6788,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4112 u76 76) u124 124),(R Z7545 u64 64),(R u107 Z551 107)⟩,⟨Z1509,(R (R Z5240 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2225 43),(R Z5739 u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R (R Z6901 u16 16) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4454 u26 26) u90 90) u120 120),Z7764,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1657,(R Z5361 u126 126),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5850 u124 124) u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,(R Z7025 u70 70),Z3322,Z3322⟩⟩,⟨⟨Z1067,(R (R Z4724 u124 124) u126 126),Z1067,Z1067⟩,⟨Z1863,(R Z5485 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6597 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3557,Z7261,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R Z7294 u16 16),(R u1 Z8 1)⟩,⟨(R u87 Z1082 87),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1870,Z5494,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6606,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3810,(R (R Z7397 u16 16) u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1365,(R Z5016 u76 76),Z1365,Z1365⟩,⟨Z2046,(R (R Z5642 u26 26) u90 90),Z2046,Z2046⟩,⟨(R Z2783 u120 120),Z6800,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4202 u26 26) u90 90),Z7557,(R Z559 u76 76)⟩,⟨Z1516,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2230 107),(R (R Z5750 u124 124) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R (R Z6922 u16 16) u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z906,(R (R (R Z4462 u26 26) u90 90) u126 126),Z7770,Z906⟩,⟨Z1664,Z5368,Z1664,Z1664⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5858 u120 120) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3327,(R (R Z7030 u64 64) u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7324 u16 16),(R u65 Z30 65)⟩,⟨(R u88 Z1123 88),(R Z4945 u76 76),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1890,(R (R (R Z5594 u26 26) u90 90) u120 120),Z1890,Z1890⟩,⟨Z2634,(R Z6713 u70 70),Z2634,Z2634⟩⟩,⟨⟨(R u8 Z260 8),Z3843,Z7435,(R u8 Z260 8)⟩,⟨Z1400,(R Z5036 u76 76),Z1400,Z1400⟩,⟨(R u8 Z2062 8),(R Z5661 u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2830,Z6840,Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4268,Z7606,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5271,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2250 43),Z5769,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3117 45),(R Z6941 u70 70),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u87 Z968 87),Z4524,Z7789,(R u87 Z968 87)⟩,⟨Z1742,(R Z5401 u126 126),Z1742,Z1742⟩,⟨Z2484,Z6008,Z2484,Z2484⟩,⟨Z3393,Z7073,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R Z7357 u16 16),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R (R Z4979 u26 26) u76 76) u90 90),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1955,(R (R Z5610 u26 26) u90 90),Z1955,Z1955⟩,⟨(R (R Z2679 u120 120) u124 124),Z6735,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z366 8),Z3875,(R Z7473 u64 64),(R u8 Z366 8)⟩,⟨Z1432,(R (R (R Z5054 u76 76) u124 124) u126 126),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5700 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2898 49),Z6857,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4356 u120 120),(R Z7704 u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u87 Z1603 87),(R Z5296 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2314 109),(R Z5793 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R Z6986 u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1003,Z4600,(R Z7817 u64 64),Z1003⟩,⟨Z1779,(R (R Z5436 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6272 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R Z7136 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R (R Z7376 u16 16) u64 64),(R u65 Z127 65)⟩,⟨Z1273,(R Z4995 u76 76),Z1273,Z1273⟩,⟨(R Z1991 u70 70),(R (R Z5626 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,(R Z6772 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4070 u26 26) u76 76) u90 90),Z7526,(R (R Z484 u14 14) u26 26)⟩,⟨Z1475,Z5215,Z1475,Z1475⟩,⟨Z2206,Z5724,Z2206,Z2206⟩,⟨(R Z2972 u26 26),(R (R Z6885 u16 16) u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4437 u26 26) u90 90),Z7743,(R u78 Z806 78)⟩,⟨Z1621,(R (R Z5342 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u45 Z2331 45),(R Z5828 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7010 u70 70),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1030,Z4676,(R Z7842 u64 64),Z1030⟩,⟨Z1844,(R Z5460 u120 120),Z1844,Z1844⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,(R Z7162 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7302 u16 16),(R u1 Z18 1)⟩,⟨Z1100,(R Z4929 u76 76),Z1100,Z1100⟩,⟨Z1877,(R (R Z5504 u120 120) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R Z6626 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,Z7405,(R u1 Z195 1)⟩,⟨Z1381,(R Z5022 u76 76),Z1381,Z1381⟩,⟨Z2050,(R (R Z5646 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2787,(R Z6805 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z4213,Z7584,(R Z587 u16 16)⟩,⟨Z1521,Z5258,Z1521,Z1521⟩,⟨(R u107 Z2238 107),Z5754,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3066,(R (R Z6926 u16 16) u70 70),Z3066,Z3066⟩⟩,⟨⟨(R Z930 u90 90),Z4472,Z7776,(R Z930 u90 90)⟩,⟨(R u88 Z1668 88),Z5373,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R Z2456 u64 64),(R Z5862 u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3339,(R (R Z7035 u64 64) u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7328 u16 16),Z35⟩,⟨(R u88 Z1132 88),(R Z4951 u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z1904 45),(R (R Z5598 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2646,(R Z6718 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u8 Z305 8),Z3854,(R Z7452 u64 64),(R u8 Z305 8)⟩,⟨Z1409,(R (R Z5040 u76 76) u126 126),Z1409,Z1409⟩,⟨Z2066,Z5671,Z2066,Z2066⟩,⟨(R Z2834 u120 120),Z6844,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4284,Z7612,(R u109 Z663 109)⟩,⟨Z1576,Z5276,Z1576,Z1576⟩,⟨(R u107 Z2270 107),Z5773,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),(R Z6950 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4546 u126 126),(R Z7793 u64 64),(R u87 Z979 87)⟩,⟨Z1755,(R Z5406 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R Z6074 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3399,Z7086,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R Z7362 u16 16),(R u65 Z71 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z4983 u26 26) u76 76) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1962,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6741,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3880,(R Z7478 u64 64),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1444,Z5198,Z1444,Z1444⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5707 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),Z6869,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4422 u26 26) u90 90),(R Z7717 u64 64),(R Z747 u16 16)⟩,⟨(R u87 Z1607 87),Z5302,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2319 109),(R Z5805 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3238,(R Z6993 u70 70),Z3238,Z3238⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4616 u126 126),(R Z7826 u64 64),(R Z1010 u24 24)⟩,⟨Z1784,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,Z7140,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R (R Z7382 u16 16) u64 64),Z141⟩,⟨(R Z1279 u26 26),(R (R Z5000 u76 76) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z1995 u70 70),(R (R (R Z5630 u26 26) u90 90) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2747,(R Z6777 u16 16),Z2747,Z2747⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4079 u76 76),Z7533,(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,(R Z5220 u126 126),Z1490,Z1490⟩,⟨(R u43 Z2216 43),(R Z5730 u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6892 u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z4444 u26 26) u90 90),Z7748,(R (R Z828 u72 72) u76 76)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5346 u26 26) u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R Z5840 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7015 u64 64) u70 70),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z1034 88),Z4692,(R Z7848 u64 64),(R u88 Z1034 88)⟩,⟨Z1853,(R Z5477 u120 120),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,(R Z7169 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R Z7307 u16 16),(R u65 Z22 65)⟩,⟨Z1104,(R (R Z4934 u76 76) u124 124),Z1104,Z1104⟩,⟨Z1882,(R Z5508 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6654,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,Z7413,(R u65 Z233 65)⟩,⟨Z1385,(R (R Z5027 u76 76) u126 126),Z1385,Z1385⟩,⟨Z2054,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z2054,Z2054⟩,⟨Z2793,Z6813,Z2793,Z2793⟩⟩,⟨⟨(R Z591 u16 16),Z4224,(R Z7596 u64 64),(R Z591 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5262,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2242,(R Z5759 u126 126),Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R (R Z6930 u16 16) u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4496,Z7780,(R Z934 u90 90)⟩,⟨Z1674,Z5384,Z1674,Z1674⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5871 u120 120) u126 126),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3357,(R Z7059 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z7344 u16 16),(R u1 Z39 1)⟩,⟨(R Z1146 u70 70),(R Z4957 u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1925 109),(R (R Z5602 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R Z6724 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z342 87),Z3861,Z7456,(R u87 Z342 87)⟩,⟨Z1413,(R (R Z5044 u76 76) u124 124),Z1413,Z1413⟩,⟨Z2076,(R Z5678 u126 126),Z2076,Z2076⟩,⟨Z2852,Z6848,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z703 78),(R Z4308 u126 126),(R Z7622 u64 64),(R u78 Z703 78)⟩,⟨Z1584,(R Z5283 u126 126),Z1584,Z1584⟩,⟨(R u45 Z2301 45),(R (R Z5784 u120 120) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3176,(R Z6961 u70 70),Z3176,Z3176⟩⟩,⟨⟨Z986,Z4568,(R Z7802 u64 64),Z986⟩,⟨Z1770,(R (R Z5415 u124 124) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R Z7366 u16 16),(R u1 Z91 1)⟩,⟨(R u87 Z1194 87),(R (R (R (R Z4987 u26 26) u76 76) u90 90) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1970,(R (R Z5618 u26 26) u90 90),Z1970,Z1970⟩,⟨(R u113 Z2712 113),Z6755,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7483,(R u65 Z434 65)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5205 u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨Z2177,(R Z5713 u120 120),Z2177,Z2177⟩,⟨Z2947,(R Z6873 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z755,(R (R Z4428 u26 26) u90 90),(R Z7729 u64 64),Z755⟩,⟨Z1611,(R Z5309 u120 120),Z1611,Z1611⟩,⟨(R u109 Z2323 109),(R (R Z5814 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R (R Z7000 u64 64) u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u88 Z1020 88),Z4628,(R Z7832 u64 64),(R u88 Z1020 88)⟩,⟨(R u107 Z1815 107),Z5447,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6328,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,Z7146,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3767,(R Z7386 u16 16),(R u8 Z158 8)⟩,⟨(R Z1301 u90 90),(R Z5004 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2020,(R (R (R Z5634 u26 26) u90 90) u120 120),Z2020,Z2020⟩,⟨Z2752,Z6784,Z2752,Z2752⟩⟩,⟨⟨(R u43 Z522 43),(R Z4100 u76 76),Z7537,(R u43 Z522 43)⟩,⟨Z1500,(R (R Z5237 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u43 Z2222 43),(R Z5736 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3002 43),(R Z6897 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4450 u26 26) u90 90),Z7757,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z5350 u26 26) u90 90) u126 126),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),Z5846,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R Z7022 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z4712 u120 120) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1860,Z5481,Z1860,Z1860⟩,⟨(R u113 Z2554 113),(R Z6530 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3533,(R Z7184 u16 16),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R (R Z7319 u16 16) u64 64),(R u65 Z26 65)⟩,⟨Z1114,(R Z4940 u76 76),Z1114,Z1114⟩,⟨Z1886,(R (R Z5590 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z6669 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3830,Z7418,(R u8 Z250 8)⟩,⟨Z1390,(R (R Z5032 u76 76) u120 120),Z1390,Z1390⟩,⟨(R u8 Z2058 8),Z5654,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2809 u23 23),Z6833,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4244 u124 124),Z7600,(R u45 Z634 45)⟩,⟨Z1547,Z5267,Z1547,Z1547⟩,⟨(R u43 Z2246 43),(R Z5765 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),(R Z6937 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4508 u126 126),Z7784,(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5393 u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2480,Z5992,Z2480,Z2480⟩,⟨Z3378,(R Z7064 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R (R Z7352 u16 16) u64 64),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4961 u76 76),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1943,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6730 u64 64) u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z348 u72 72),Z3866,(R Z7460 u64 64),(R Z348 u72 72)⟩,⟨Z1421,(R (R Z5049 u76 76) u126 126),Z1421,Z1421⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z5689 u120 120),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6852,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z4320 u26 26) u90 90),(R Z7632 u64 64),(R u78 (R Z718 u70 70) 78)⟩,⟨(R Z1594 u23 23),(R Z5290 u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2310 45),(R Z5788 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3182 u64 64),(R Z6966 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z993,(R Z4584 u126 126),(R Z7807 u64 64),Z993⟩,⟨Z1774,(R (R Z5432 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3436,Z7128,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7372 u16 16),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z4991 u76 76),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1981,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z6766 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R Z4058 u76 76),(R Z7500 u64 64),Z459⟩,⟨Z1467,Z5210,Z1467,Z1467⟩,⟨Z2201,Z5717,Z2201,Z2201⟩,⟨Z2958,(R Z6877 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z773,(R (R Z4432 u26 26) u90 90),Z7736,Z773⟩,⟨(R u87 Z1615 87),Z5317,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2327 109),(R Z5819 u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3261,(R Z7004 u70 70),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4640 u124 124),Z7837,(R u88 Z1026 88)⟩,⟨(R u107 Z1828 107),Z5453,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6406,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3793,(R Z7392 u16 16),Z165⟩,⟨Z1306,(R (R Z5009 u76 76) u124 124),Z1306,Z1306⟩,⟨Z2032,(R (R Z5638 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2770,Z6790,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4114 u76 76) u126 126),Z7552,(R u107 Z554 107)⟩,⟨Z1510,(R (R Z5241 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u107 Z2226 107),(R Z5741 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3016 43),(R Z6912 u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4456 u26 26) u90 90) u120 120),(R Z7765 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1659 88),Z5363,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5852 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3323,(R (R Z7026 u64 64) u70 70),Z3323,Z3323⟩⟩,⟨⟨(R Z1068 u23 23),(R Z4728 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1864,(R Z5486 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z6598 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3559,(R Z7264 u64 64),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38444 ok38444)
