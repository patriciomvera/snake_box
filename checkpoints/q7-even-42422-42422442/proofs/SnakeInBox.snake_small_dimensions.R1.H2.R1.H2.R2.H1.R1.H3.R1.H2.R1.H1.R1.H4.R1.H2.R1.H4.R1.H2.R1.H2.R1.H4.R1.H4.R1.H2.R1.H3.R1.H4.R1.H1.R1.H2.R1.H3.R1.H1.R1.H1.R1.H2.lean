import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939749420) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 918828887084269612) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 122606552694820) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 8707691956389057855526) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 109960357789828) (lf 15033720956) (lf 109960357789828) (lf 109960357789828)) (node (lf 837769598262853778) (lf 131953073258542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 6494001586253917896712) (lf 15101272265) (lf 15101272265)) (node (lf 70926889492541) (lf 1044931877553012784) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12282159239) (lf 131953610440758) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 927841587118587958) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 9445831918823750402056) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 1071984262045827132) (lf 3326251) (lf 3326251))) (node (node (lf 26940786663461) (lf 7379481348182792060968) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 1080976074177347656) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 792723697592254500) (lf 1941613) (lf 1941613)) (lf 3178861))) (node (node (node (lf 1335431) (lf 112161125400628) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 1080966176693501996) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080978823360118984) (lf 14160461866) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16846315699) (lf 96761184387114) (lf 16846315699) (lf 16846315699))) (node (node (lf 1679493) (lf 918826693564137512) (lf 1679493) (lf 1679493)) (node (lf 33538930286613) (lf 16107700276) (lf 33538930286613) (lf 33538930286613)) (node (lf 1663131) (lf 1098953083654062088) (lf 1663131) (lf 1663131)) (node (lf 1153061708850118878) (lf 9445795912016963928112) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12550627467) (lf 116561118740564) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114732) (lf 1144014369366966326) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15906676901) (lf 7674674275065304383502) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 9445831951809099235396) (lf 3522871) (lf 3522871))) (node (node (lf 31339370061833) (lf 1080966176425066536) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 1008922878454431820) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218401956012) (lf 6789203550022498926628) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 123157785894970) (lf 11074084997) (lf 11074084997)) (node (lf 130853696299150) (lf 927836089292013612) (lf 130853696299150) (lf 130853696299150)) (node (lf 9003002018649834406084) (lf 116012436029500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147507) (lf 107756703416362) (lf 8121147507) (lf 8121147507))) (node (node (lf 927837191354310790) (lf 954857689606422572) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34638307680295) (lf 116556286296116) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827023) (lf 8707691939896383438856) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 882806686598266936) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 131955221053518) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 123157785542714) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6567779561946705330196) (lf 15503777959) (lf 15503777959)) (lf 3375433)) (node (node (lf 97318121808009) (lf 1080973873006575656) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 123159530405972) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 1044925280483246116) (lf 132507192058063) (lf 132507192058063)) (lf 3539327))) (node (node (node (lf 13355786375) (lf 13087801468) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607913) (lf 123156979679278) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 8559928836122088685576) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445950943288) (lf 1153035862406725674) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 102265185058868) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1080966177364590646) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 1098953083654225928) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 127550328651836) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 10604216440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 112163071918156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789159081) (lf 8707691946493453205524) (lf 132506789159081) (lf 132506789159081)) (lf 3359063)) (node (node (lf 90068884532267570048622626) (lf 1144046258022760488) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15906611405) (lf 1004392885984198664) (lf 15906611405) (lf 15906611405)) (node (lf 132507192107241) (lf 9003074047650059616292) (lf 132507192107241) (lf 132507192107241)) (lf 92369916461096)))) (node (node (node (node (lf 90119) (lf 900827139535339566) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 94566321913900) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 122606552842276) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014928) (lf 936839987327369254) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 109962438189188) (lf 16107724924) (lf 109962438189188) (lf 109962438189188)) (node (lf 8929061901273685835922) (lf 123157516566580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608356753915930) (lf 8560036922513145774088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672121417788) (lf 1153018270220517424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 466965) (lf 105565599809594) (lf 466965) (lf 466965)) (node (lf 34638576115755) (lf 954863184614424630) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852630117) (lf 738668408241160206) (lf 7852630117) (lf 7852630117)) (node (lf 3326257) (lf 1099008059235991612) (lf 3326257) (lf 3326257))) (node (node (lf 31339370061863) (lf 105564390981672) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 954873080219074632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788191944845590572) (lf 936838887815594020) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342701))) (node (node (node (lf 1597579) (lf 16107724852) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 918839888643194924) (lf 61026049810447) (lf 61026049810447)) (node (lf 696403) (lf 116012436029482) (lf 696403) (lf 696403)) (node (lf 68727597867061) (lf 1062946276330831914) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 131952670916648) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 109959216431156) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820749) (lf 7231916385199915925512) (lf 6241820749) (lf 6241820749)) (node (lf 141304358904033) (lf 9002839868166017318962) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 122056462254230) (lf 12886196348) (lf 122056462254230) (lf 122056462254230)) (node (lf 69823216705591) (lf 1080973874214535226) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041038983332) (lf 936826793187835918) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195197) (lf 9445804950002544263272) (lf 3195197) (lf 3195197))) (node (node (lf 89464347826477860678582280) (lf 900825489865244712) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906121) (lf 123158993535052) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324271) (lf 828752495416639524) (lf 69826438324271) (lf 69826438324271)) (lf 3506553))) (node (node (node (lf 1613957) (lf 102265521143866) (lf 1613957) (lf 1613957)) (node (lf 3288719405) (lf 954857687056285740) (lf 3288719405) (lf 3288719405)) (node (lf 778329) (lf 129757338239036) (lf 778329) (lf 778329)) (node (lf 17114783987) (lf 130849266171946) (lf 17114783987) (lf 17114783987))) (node (node (lf 401423) (lf 94568604205100) (lf 401423) (lf 401423)) (node (lf 135802102669491) (lf 15033368628) (lf 135802102669491) (lf 135802102669491)) (node (lf 9445746397716005191888) (lf 74770951929864) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3482023) (lf 1071957873766400056) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 123159530684500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 131953878597690) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 9445471637450629873684) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375437)) (node (node (lf 128104447385737) (lf 1008918477991936040) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504266) (lf 1144046260975550548) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507191861423) (lf 1153011673150750756) (lf 132507191861423) (lf 132507191861423)) (lf 109964250300488))) (node (node (node (lf 11208417415) (lf 954875284275494988) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880040) (lf 1008908582789791790) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1630359) (lf 8707529810309797806088) (lf 1630359) (lf 1630359)) (node (lf 113643749955257345633878072) (lf 1099008059235991594) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801122323) (lf 113260301500468) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825639465) (lf 131954281726006) (lf 3825639465) (lf 3825639465)) (node (lf 1925351) (lf 9445615746041636225032) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 140746078797884) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120685952352403462) (lf 774711498374479912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302198343) (lf 116561118429268) (lf 5302198343) (lf 5302198343)) (node (lf 1049465172316979368) (lf 936830091722719252) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490135)) (node (node (lf 1417261) (lf 864786797509853228) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 116007604027400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363561) (lf 828753594659717158) (lf 141303419363561) (lf 141303419363561)) (lf 900814494413422636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389964846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060971) (lf 7822239236948668891180) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573321) (lf 1004399485067329574) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464106941382832) (lf 1098969576328626214) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5033517067) (lf 139651063988344) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 1144014369366392884) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810587) (lf 792708304429465608) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634616894) (lf 1153018270220533808) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302683) (lf 954865386187817018) (lf 1302683) (lf 1302683)) (node (lf 16778748058) (lf 123157517107254) (lf 16778748058) (lf 16778748058)) (node (lf 7852564517) (lf 828740400520183822) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 936856480001851454) (lf 3375413) (lf 3375413))) (node (node (lf 57728185999399) (lf 92367298658344) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 123158725099592) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 1098968476816850980) (lf 132507057873101) (lf 132507057873101)) (lf 3260783))) (node (node (node (lf 1089541) (lf 123157517459510) (lf 1089541) (lf 1089541)) (node (lf 61027123585039) (lf 131954281644076) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728659) (lf 134154579509290) (lf 1728659) (lf 1728659)) (node (lf 112434528969722038816768052) (lf 1062947375842476074) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 96217938911367) (lf 783720903766032428) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 123158993141812) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305037) (lf 9002803816279254106120) (lf 15101305037) (lf 15101305037)) (node (lf 141304291786976) (lf 1062947375842558002) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 303139) (lf 109961766993992) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 7822338323837052616762) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927719) (lf 1098956382189092878) (lf 7449927719) (lf 7449927719)) (lf 3277119)) (node (node (lf 128104447402149) (lf 131954281611304) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 112158508515404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503584176538450182190) (lf 8560118002699601379364) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3391869))) (node (node (node (lf 1105927) (lf 112163273834572) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 123156846051372) (lf 106114751783085) (lf 106114751783085)) (node (lf 974871) (lf 140746079068220) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 127550328651818) (lf 16577781943) (lf 16577781943))) (node (node (lf 663561) (lf 105564794503214) (lf 663561) (lf 663561)) (node (lf 828762948696850582) (lf 16107143220) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1153045214564909264) (lf 1062924286098374664) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277077) (lf 1098979471933292600) (lf 3277077) (lf 3277077))) (node (node (lf 125905692598437) (lf 1144030864188883028) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 1144016568390221882) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757367775272) (lf 792714902304587796) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3440975)) (node (node (lf 128105521160329) (lf 9371873823335123632168) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980293) (lf 16107962488) (lf 13758980293) (lf 13758980293)) (node (lf 140203773452463) (lf 8560226089090658467876) (lf 140203773452463) (lf 140203773452463)) (lf 16107724958))) (node (node (node (lf 4899020807) (lf 1144026466477916236) (lf 4899020807) (lf 4899020807)) (node (lf 63225878470707) (lf 105564794224686) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973385289) (lf 6789140484234552836104) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 9002812845468741419056) (lf 17114816755) (lf 17114816755))) (node (node (lf 14295408773) (lf 10604183604) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 900819989085880374) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 1071964470836232252) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427527) (lf 1008900885805629480) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503843527) (lf 15033958524) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 1098959680723992596) (lf 7449976939) (lf 7449976939)) (lf 3195235)) (node (node (lf 33538124898341) (lf 7822203208151649861676) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 1044957718224109576) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363505) (lf 792724797909237798) (lf 141303419363505) (lf 141303419363505)) (lf 954857689941966892)))) (node (node (node (node (lf 1335429) (lf 95668451377198) (lf 1335429) (lf 1335429)) (node (lf 34637904994319) (lf 7379535393577343860780) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 116010288283690) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 8781695105466144456742) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 92369580359720) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 102262634922036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 882780298319052808) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 8560226095687728234544) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671579283) (lf 102265185599546) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860077) (lf 131953610162230) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 792711603769704462) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 8707800059272789360708) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128485) (lf 819747499211669544) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013061) (lf 109959485259848) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507057627309) (lf 7674638258362913259556) (lf 132507057627309) (lf 132507057627309)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 100066497855542) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 900814491527741484) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 1044957720908464176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443654356) (lf 1044936275599491114) (lf 16443654356) (lf 16443654356))) (node (node (lf 783713206178758790) (lf 105564660285484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 131955220398132) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810637) (lf 828737102253850632) (lf 1810637) (lf 1810637)) (node (lf 141303352131776) (lf 1098976173398409266) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 131955086835788) (lf 1351843) (lf 1351843)) (node (lf 17181450416) (lf 954865383637680186) (lf 17181450416) (lf 17181450416)) (node (lf 15638257863) (lf 1044913185855356942) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 101716168335497) (lf 7527172394363048755240) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893214411) (lf 131955220774990) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735787) (lf 9445561718239270469668) (lf 140203907735787) (lf 140203907735787)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 16107700387) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607919) (lf 1144046258291195948) (lf 132504104607919) (lf 132504104607919)) (node (lf 2023641) (lf 639585916695986184) (lf 2023641) (lf 2023641)) (node (lf 70926621122617) (lf 1062957271447273514) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1204243) (lf 131953073569838) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 139646433460276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 882780298319216648) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 9003074058645175894072) (lf 3424537) (lf 3424537))) (node (node (lf 1026913085091496068) (lf 139653010407550) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 109964048695368) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 9002812830075578630164) (lf 128108608430249) (lf 128108608430249)) (lf 3424597)) (node (node (lf 8560118009301034123400) (lf 123156577615912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513101) (lf 139653010145404) (lf 15906513101) (lf 15906513101)) (node (lf 8855513644349823500462) (lf 8781695104366632828964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 837761900606865448))) (node (node (node (lf 4899282953) (lf 16107962531) (lf 4899282953) (lf 4899282953)) (node (lf 102816619585683) (lf 131956429144110) (lf 102816619585683) (lf 102816619585683)) (node (lf 729161) (lf 8560027915313891016712) (lf 729161) (lf 729161)) (node (lf 16846250171) (lf 8707691961886615994416) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671546515) (lf 105565331374134) (lf 10671546515) (lf 10671546515)) (node (lf 12886417590) (lf 918834387595395126) (lf 12886417590) (lf 12886417590)) (node (lf 1990819) (lf 9003056017858387312648) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 1062963868517138492) (lf 3195179) (lf 3195179))) (node (node (lf 8486285992611741450374) (lf 9371720700947792756776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 139654084427902) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 747687702123823140) (lf 16846266603) (lf 16846266603)) (lf 3211625)) (node (node (lf 59926672416805) (lf 783720901484331052) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191291231262545068174) (lf 116008409186324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856689) (lf 801731997163995174) (lf 132507057856689) (lf 132507057856689)) (lf 131952939393068))))) (node (node (node (node (node (lf 90117) (lf 107213927448620) (lf 90117) (lf 90117)) (node (lf 15906250925) (lf 123156845461548) (lf 15906250925) (lf 15906250925)) (node (lf 44535523156041) (lf 950356289404665892) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419314353) (lf 9002839861568947552294) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 900812293645844612) (lf 15033983100) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376620322978) (lf 1144046258425413678) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (node (lf 68727329366077) (lf 1062946276330930224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188437) (lf 100066162311222) (lf 188437) (lf 188437)) (node (lf 34638710399027) (lf 9371873831031705026614) (lf 34638710399027) (lf 34638710399027)) (node (lf 7852597349) (lf 666610814203101198) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 1099005860212703292) (lf 3178801) (lf 3178801))) (node (node (lf 31338833174565) (lf 1008901985317273640) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 918844283468480584) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 828752495148089380) (lf 68726792478765) (lf 68726792478765)) (lf 3195245))) (node (node (node (lf 1597575) (lf 15033720884) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 837764096744439852) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080987069898670284) (lf 14965768234) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9224480056519836713138) (lf 882802288551657514) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1679533) (lf 927833892818894888) (lf 1679533) (lf 1679533)) (node (lf 64325524332597) (lf 12885884980) (lf 64325524332597) (lf 64325524332597)) (node (lf 2056347) (lf 1152996279987814408) (lf 2056347) (lf 2056347)) (node (lf 1148555360443678942) (lf 9445831940813982957616) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269909) (lf 15033958558) (lf 1269909) (lf 1269909)) (node (lf 11658900734477227950124) (lf 123158188736570) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16443547845) (lf 8707691943194918322190) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 8707908152260916215888) (lf 3178809) (lf 3178809))) (node (node (lf 57728186064937) (lf 837761897721184296) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668971721) (lf 9371900864724097204300) (lf 128107668971721) (lf 128107668971721)) (node (lf 1067481769849749676) (lf 801730897652367396) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 123158390063162) (lf 13221568645) (lf 13221568645)) (node (lf 1071953480082833550) (lf 9371873825534146887724) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8117540287063797563540) (lf 122609505796156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523817079) (lf 114354578489386) (lf 8523817079) (lf 8523817079))) (node (node (lf 122889) (lf 123156846329900) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855638) (lf 116556554731572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089183) (lf 8781478916191355863048) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 936849882932019256) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 113260301844558) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 123157785575482) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 6789140490831622602772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408201)) (node (node (lf 128104984289445) (lf 900812292504485928) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 1144037464882528340) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 1062939679261163556) (lf 132507192058031) (lf 132507192058031)) (lf 107214867251258))) (node (node (node (lf 10134610055) (lf 139651064529022) (lf 10134610055) (lf 10134610055)) (node (lf 864788446912544936) (lf 131953072701486) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1827015) (lf 666607514460258312) (lf 1827015) (lf 1827015)) (node (lf 113643749955258445950812216) (lf 1062977062656868394) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 12886196276) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 837769594571014198) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 129749620342844) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952419553314) (lf 139648580960376) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 123159128309838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 9002839851673342902292) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408215)) (node (node (lf 90068884478223274941366282) (lf 92367299215400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 116007603879944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419363565) (lf 9445795905419894161444) (lf 141303419363565) (lf 141303419363565)) (lf 107213658980392)))) (node (node (node (node (lf 155655) (lf 918841538044854318) (lf 155655) (lf 155655)) (node (lf 26941189349415) (lf 7379517379178834346028) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858317001) (lf 1044957720103157796) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464107210014896) (lf 1044926379994873894) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1138699) (lf 10939760760) (lf 1138699) (lf 1138699)) (node (lf 33538930286643) (lf 131953609588788) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810643) (lf 8707610875103090622472) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 936845484885524528) (lf 2089087) (lf 2089087))) (node (node (lf 3825377289) (lf 900822190659272762) (lf 3825377289) (lf 3825377289)) (node (lf 12550815898) (lf 954863184882860086) (lf 12550815898) (lf 12550815898)) (node (lf 7315693637) (lf 7674584203072756809742) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 1153051255569743932) (lf 3162419) (lf 3162419))) (node (node (lf 26940786663433) (lf 123156577026088) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 954873080487510088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429720636300764741676) (lf 1044925280483098660) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162479))) (node (node (node (lf 1335443) (lf 10939727924) (lf 1335443) (lf 1335443)) (node (lf 34637770711055) (lf 927847087897952300) (lf 34637770711055) (lf 34637770711055)) (node (lf 1745107) (lf 127557509644330) (lf 1745107) (lf 1745107)) (node (lf 66528305913909) (lf 1098975073886666794) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911371) (lf 92369580916776) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661720085) (lf 109959484866612) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369941) (lf 7674638242969750470664) (lf 8389369941) (lf 8389369941)) (node (lf 141304358904001) (lf 97860696113202) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 122056462254222) (lf 139650862923902) (lf 122056462254222) (lf 122056462254222)) (node (lf 69823216705583) (lf 900822188109135930) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 1044913185855340558) (lf 1892455) (lf 1892455)) (node (lf 3244349) (lf 9445831973799331790956) (lf 3244349) (lf 3244349))) (node (node (lf 97318121824421) (lf 918839888374759464) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 1144037464345657420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 61029808201775) (lf 828752495550857252) (lf 61029808201775) (lf 61029808201775)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 1144016570873266234) (lf 11074183301) (lf 11074183301)) (node (lf 3288719401) (lf 9371900847131911159852) (lf 3288719401) (lf 3288719401)) (node (lf 974937) (lf 134154579509308) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 134148203708458) (lf 16577880247) (lf 16577880247))) (node (node (lf 663567) (lf 1144008873956327468) (lf 663567) (lf 663567)) (node (lf 101717107859607) (lf 15033401396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1013431976714764496) (lf 882780298319200264) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 1098979471933276216) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 131955623706708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 1144046259230720058) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282196222757368004648) (lf 792714901499232276) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391821)) (node (node (lf 101716705222793) (lf 1080976072029863976) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249124504285802504260) (lf 116556555026516) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203773485263) (lf 1062939679261179940) (lf 140203773485263) (lf 140203773485263)) (lf 112163273556044))) (node (node (node (lf 13356032135) (lf 131955087138892) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564863656) (lf 123158188638254) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023575) (lf 6125057697579801018376) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 1153051255569743914) (lf 8523849851) (lf 8523849851))) (node (node (lf 5704687637) (lf 116558836432948) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 105565331062838) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 936856480001851452) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 6715389554328785485864) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893181639) (lf 116561118462036) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110232232) (lf 1062930883168141332) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440987)) (node (node (lf 26941055131685) (lf 7379481350381815316524) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 122604673794056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192074449) (lf 91263491981350) (lf 132507192074449) (lf 132507192074449)) (lf 900827139401121836)))) (node (node (node (node (lf 1106053) (lf 131954482987054) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 1008906383632285740) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 116009617293350) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818463007429755056) (lf 1153012772662378534) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1171595) (lf 139648916504700) (lf 1171595) (lf 1171595)) (node (lf 33538661834789) (lf 105565598990388) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827019) (lf 828737101985300488) (lf 1827019) (lf 1827019)) (node (lf 115457138711701987074490430) (lf 7674728336952530599984) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1269907) (lf 123157785854010) (lf 1269907) (lf 1269907)) (node (lf 137451504287898) (lf 123157517140022) (lf 137451504287898) (lf 137451504287898)) (node (lf 6778560549) (lf 78069352448014) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 1044942872669356094) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241161) (lf 6863008542915004121128) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 131954818089032) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057873069) (lf 1153011673150603300) (lf 132507057873069) (lf 132507057873069)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 123158390030390) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 105564659974188) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 140751649374250) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 101159096746026) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 113810124955783) (lf 94568603615276) (lf 113810124955783) (lf 113810124955783)) (node (lf 93091568025198314593337364) (lf 131955086164020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843421) (lf 801715504489578504) (lf 1843421) (lf 1843421)) (node (lf 141304291786944) (lf 1098976173398392882) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 319523) (lf 1144024267119116360) (lf 319523) (lf 319523)) (node (lf 12953518256) (lf 918836586618650682) (lf 12953518256) (lf 12953518256)) (node (lf 6912794663) (lf 1152999578522845198) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 101716705222823) (lf 105564391538728) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769480) (lf 1144026463994871884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13503516619794991923246) (lf 8707691955289546227748) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 116561320345684) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849709) (lf 1144037462198173740) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038938879508502) (lf 140752454680636) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1144050111280365750) (lf 129749620342826) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5436219401) (lf 900815593589506094) (lf 5436219401) (lf 5436219401)) (node (lf 1107986675685277862) (lf 139654083887156) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 843877) (lf 1071931485487333384) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 9445615772429915291704) (lf 3293461) (lf 3293461))) (node (node (lf 774711505958748292) (lf 16107962526) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747322053) (lf 123158725656648) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757233557544) (lf 792714902438805524) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3457359)) (node (node (lf 8560118009301034123428) (lf 954855488033030184) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480331) (lf 16107962492) (lf 15906480331) (lf 15906480331)) (node (lf 140203773255855) (lf 8707800041680603316260) (lf 140203773255855) (lf 140203773255855)) (lf 13087522936))) (node (node (node (lf 335881) (lf 1144026468625399884) (lf 335881) (lf 335881)) (node (lf 92484965266054652776169490) (lf 1144019870146347054) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120901717) (lf 738665109706276872) (lf 8120901717) (lf 8120901717)) (node (lf 17114816747) (lf 828759092486406192) (lf 17114816747) (lf 17114816747))) (node (node (lf 116558232961156) (lf 10604216372) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 900819989354315830) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 9445669789237164769288) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1098986069003108412) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298439) (lf 1080958479843557416) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 139653010686078) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 9445831925420820168724) (lf 7315742763) (lf 7315742763)) (lf 3228003)) (node (node (lf 59926403964965) (lf 1008901985585709100) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 1098953083654496264) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191877809) (lf 792724798043455526) (lf 132507191877809) (lf 132507191877809)) (lf 954870334929666092)))) (node (node (node (node (lf 1597573) (lf 107214061666350) (lf 1597573) (lf 1597573)) (node (lf 61027123601455) (lf 7527109346167288709164) (lf 61027123601455) (lf 61027123601455)) (node (lf 132506252353741) (lf 122607358050346) (lf 132506252353741) (lf 132506252353741)) (node (lf 16846332147) (lf 9445777892120896274470) (lf 16846332147) (lf 16846332147))) (node (node (lf 1417355) (lf 837761900271321128) (lf 1417355) (lf 1417355)) (node (lf 64324987412517) (lf 102262903357492) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 936823494652805128) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 8707800048277673082928) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579275) (lf 109964048973896) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810925) (lf 1144046258962284598) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241445) (lf 792711603903922190) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 8707908145663846449220) (lf 3408183) (lf 3408183))) (node (node (lf 31338833158153) (lf 819747499480105000) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 1144024264971616328) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152652) (lf 8560081973902582349860) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3309941))) (node (node (node (lf 4630814725) (lf 1144014371850010678) (lf 4630814725) (lf 4630814725)) (node (lf 96768768655502) (lf 9371846803936382615596) (lf 96768768655502) (lf 96768768655502)) (node (lf 102762974726248130400632852) (lf 1153037514895786032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615636) (lf 1062950674377408554) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 927828394254614662) (lf 900814494077878316) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930791) (lf 113257751363636) (lf 34638441930791) (lf 34638441930791)) (node (lf 778319) (lf 7231952413996934955016) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 9002893911361545863218) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 112160790249548) (lf 1368227) (lf 1368227)) (node (lf 140750441873584) (lf 954865383906115642) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638257831) (lf 1152999578522861582) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 128105521160359) (lf 7600959370658021179432) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 113258020143182) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090831) (lf 90164114718756) (lf 132507192090831) (lf 132507192090831)) (lf 3408255))) (node (node (node (lf 9597689991) (lf 16107724992) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 94566322470956) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 6789041405042750504968) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 1153029265336860714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 95668115800110) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 864793395250806838) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 936823494652968968) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 9445795916415010439224) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284114751620) (lf 16107421816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 954875284074168396) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789388489) (lf 9445534687845413175316) (lf 132506789388489) (lf 132506789388489)) (lf 3473749)) (node (node (lf 8560118009301034107016) (lf 1144037461929738280) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629957) (lf 16107143288) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762365821102) (lf 9003056033251550101540) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 105564391890984))) (node (node (node (lf 110512261111943) (lf 16107962563) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213631667) (lf 123156980236334) (lf 133603213631667) (lf 133603213631667)) (node (lf 991321) (lf 8707601867903835865096) (lf 991321) (lf 991321)) (node (lf 1144052310303654074) (lf 96761184485424) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 12282159251) (lf 900819991636017206) (lf 12282159251) (lf 12282159251)) (node (lf 12416630952) (lf 918834387863830582) (lf 12416630952) (lf 12416630952)) (node (lf 1597603) (lf 9003074032256896827400) (lf 1597603) (lf 1597603)) (node (lf 3244331) (lf 1071971067906097212) (lf 3244331) (lf 3244331))) (node (node (lf 8486322021408760414342) (lf 6715398561528040243240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 12885917816) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091)) (lf 3228009)) (node (node (lf 59927477755949) (lf 837764092583641132) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297806) (lf 1098959680724262932) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 801731997298212902) (lf 141303419347153) (lf 141303419347153)) (lf 131954482970668))))) (node (node (node (node (node (lf 155653) (lf 819750800632234030) (lf 155653) (lf 155653)) (node (lf 15906218149) (lf 131952938483756) (lf 15906218149) (lf 15906218149)) (node (lf 5436465229) (lf 1004399484933111844) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 91263626346534) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 900812293645844612) (lf 139653010710654) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 95665834098734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007709) (lf 747672308961034248) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672658419804) (lf 1071953475719888944) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 466967) (lf 100066162343990) (lf 466967) (lf 466967)) (node (lf 34638710399019) (lf 1008922876978036790) (lf 34638710399019) (lf 34638710399019)) (node (lf 7047258181) (lf 6125057700878335901710) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 1153049056546455612) (lf 3211569) (lf 3211569))) (node (node (lf 22542605918217) (lf 1080959579355201576) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1008919579651063880) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 90163980353572) (lf 68726792233005) (lf 68726792233005)) (lf 3244397))) (node (node (node (lf 1204363) (lf 15033983028) (lf 1204363) (lf 1204363)) (node (lf 34637770743823) (lf 837764097012875308) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080987069898670280) (lf 14160478250) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007157) (lf 936845484885409834) (lf 2007157) (lf 2007157))) (node (node (lf 112161729888388) (lf 954855490583167016) (lf 112161729888388) (lf 112161729888388)) (node (lf 31339638464533) (lf 12885917748) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 6789194527430081380360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105473) (lf 828760191998033970) (lf 2105473) (lf 2105473))) (node (node (lf 1810581) (lf 16107700382) (lf 1810581) (lf 1810581)) (node (lf 1423205656064065580) (lf 105565599498298) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 16443547813) (lf 78069486813198) (lf 16443547813) (lf 16443547813)) (node (lf 3277113) (lf 9445831958406169002064) (lf 3277113) (lf 3277113))) (node (node (lf 57727649128457) (lf 837761897989619752) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013001) (lf 131956429389900) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080994217999302828) (lf 9002812838871671652388) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3449251))) (node (node (node (lf 1220741) (lf 102265521111098) (lf 1220741) (lf 1220741)) (node (lf 130853629116558) (lf 1008922876306948140) (lf 130853629116558) (lf 130853629116558)) (node (lf 9003002018649834406036) (lf 127557509644348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 127550328635434) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288457225) (lf 131952939352108) (lf 3288457225) (lf 3288457225)) (node (lf 101717107957927) (lf 1144030862041055284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826975) (lf 9002839845076273135624) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 1044936275599523896) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 113260301877326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 1144037463137697850) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 738671706776043540) (lf 1908841) (lf 1908841)) (lf 3424585)) (node (node (lf 101716168319113) (lf 900812292772921384) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 131955623395412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735759) (lf 1071946878650122276) (lf 140203907735759) (lf 140203907735759)) (lf 12886237342))) (node (node (node (lf 11208351879) (lf 131954818441288) (lf 11208351879) (lf 11208351879)) (node (lf 1080961229026328744) (lf 1008906383766503470) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2023647) (lf 666607515668217864) (lf 2023647) (lf 2023647)) (node (lf 113643491687329514818043960) (lf 1153049056546455594) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7748434236364146507923) (lf 109961766567988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 9371783759039157452854) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 8707745983091911983112) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 130849266188348) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 139648580960380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 113262583545934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461608) (lf 81368021696532) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424599)) (node (node (lf 90068884532266470469812234) (lf 1144006672785539112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1004399483054063624) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 9445831934216913190948) (lf 132507192107217) (lf 132507192107217)) (lf 107213659013160)))) (node (node (node (node (lf 548871) (lf 954870335063883822) (lf 548871) (lf 548871)) (node (lf 34637904994347) (lf 7527091331768779194412) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085573325) (lf 1062965521542905892) (lf 123709085573325) (lf 123709085573325)) (node (lf 8892402629997261095088) (lf 1062940778772791334) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2885804043) (lf 13087244408) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579237) (lf 100063611633716) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810635) (lf 8781397851398063046664) (lf 1810635) (lf 1810635)) (node (lf 70927023726655) (lf 1062946276330946608) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 466953) (lf 918836589168787514) (lf 466953) (lf 466953)) (node (lf 16778748082) (lf 9371900852629469298742) (lf 16778748082) (lf 16778748082)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 1153052355081388092) (lf 3227955) (lf 3227955))) (node (node (lf 57727649128487) (lf 131952670048296) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 9371900862525073948744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016824868412175078228012) (lf 1062939679261016100) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211631))) (node (node (node (lf 1597587) (lf 10939760692) (lf 1597587) (lf 1597587)) (node (lf 61027123585063) (lf 954868685662224428) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728707) (lf 129756532932650) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 1153018270220419114) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124955787) (lf 92369580949544) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299813) (lf 1144024264971190324) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369933) (lf 8560081958509419560968) (lf 8389369933) (lf 8389369933)) (node (lf 141304358772929) (lf 882803388063383602) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 122056462221454) (lf 123158725378120) (lf 122056462221454) (lf 122056462221454)) (node (lf 69823216672815) (lf 900822188377571386) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449944167) (lf 1062927584633257998) (lf 7449944167) (lf 7449944167)) (lf 3162431)) (node (node (lf 101716168335525) (lf 927847087629516840) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 131955086524492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438094895) (lf 7231952429390097743908) (lf 69826438094895) (lf 69826438094895)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 109964049014856) (lf 13221666949) (lf 13221666949)) (node (lf 3288703017) (lf 131956429127724) (lf 3288703017) (lf 3288703017)) (node (lf 729111) (lf 140746078969916) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 140746078781482) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219407) (lf 95668115243054) (lf 5436219407) (lf 5436219407)) (node (lf 135802102669479) (lf 139653010145332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564942040) (lf 936823494652952584) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 1153022668267028536) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 116558836727892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 102262903865402) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 828743699055067156) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357)) (node (node (lf 128105521225897) (lf 1080977171541508136) (lf 128105521225897) (lf 128105521225897)) (node (lf 14027432139) (lf 1144030862041350228) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485231) (lf 7674728330355460833316) (lf 140203773485231) (lf 140203773485231)) (lf 116561320067156))) (node (node (node (lf 7305658333200028598407) (lf 112163273244748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 131954281660462) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002143725928598) (lf 738665108498317320) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 1153055653616320554) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645083369476) (lf 15033679924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120639541) (lf 105565331095606) (lf 8120639541) (lf 8120639541)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1044942872669356092) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 6862963506918730334248) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503794375) (lf 16107962560) (lf 15503794375) (lf 15503794375)) (node (lf 1080992018976014504) (lf 1098959680723976212) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3318163)) (node (node (lf 33538393350187) (lf 7527055302971760164908) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929465358) (lf 950373879711924232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074417) (lf 1062940778772643878) (lf 132507192074417) (lf 132507192074417)) (lf 918828892922937388)))) (node (node (node (node (lf 1138821) (lf 95668451344430) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 819749698234925100) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353743) (lf 122606687060006) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 9445615762534310641702) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 774711505488019496) (lf 1269899) (lf 1269899)) (node (lf 33538661834773) (lf 954865381221548084) (lf 33538661834773) (lf 33538661834773)) (node (lf 2056415) (lf 74770817564680) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 8560172052492199690288) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 131953878876218) (lf 1269899) (lf 1269899)) (node (lf 33539064504365) (lf 1144037462869262390) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906709733) (lf 1044913185855193102) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 1044949469739221054) (lf 3506485) (lf 3506485))) (node (node (lf 31339370061861) (lf 864791195287994408) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 131954818121800) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823949) (lf 6789194542823244169252) (lf 132507057823949) (lf 132507057823949)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 131953610481718) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 105564660006956) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 116010288382000) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 101159230963754) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 113811198697607) (lf 819749700785061932) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 112158239719476) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045)) (node (lf 141304291655872) (lf 1153019369732145202) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 352291) (lf 954875281792467020) (lf 352291) (lf 352291)) (node (lf 140750441873584) (lf 918836586887086138) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040927463) (lf 882783596854099982) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 97318121824393) (lf 105564391571496) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 131956429406286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503584176538449985582) (lf 8781478931584518651940) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3441021))) (node (node (node (lf 2617319431) (lf 15033958563) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783081) (lf 131952939040812) (lf 106114751783081) (lf 106114751783081)) (node (lf 1777875) (lf 1153051261139943532) (lf 1777875) (lf 1777875)) (node (lf 70926621122665) (lf 936856480001851434) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 663601) (lf 918829992099020846) (lf 663601) (lf 663601)) (node (lf 1107986675685277846) (lf 8322482228) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 876645) (lf 1098953083654209544) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 8707908139066776682552) (lf 3375385) (lf 3375385))) (node (node (lf 1026915284316102818) (lf 15033679992) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125907840344261) (lf 131954818678856) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 6789203541226405904404) (lf 132506789404873) (lf 132506789404873)) (lf 3375445)) (node (node (lf 8560081976655523119240) (lf 131956429094952) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432133) (lf 139654084690046) (lf 14027432133) (lf 14027432133)) (node (lf 9372026984762366017742) (lf 9445669804630327558180) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 13087522940))) (node (node (node (lf 598025) (lf 123159530725460) (lf 598025) (lf 598025)) (node (lf 92487031319406406334308386) (lf 927837189072076846) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729173) (lf 7231862342004387381256) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 828759092620623920) (lf 17114816699) (lf 17114816699))) (node (node (lf 1237015) (lf 139648580960308) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 9371846809433940754486) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283)) (node (lf 3457321) (lf 1153029265336860732) (lf 3457321) (lf 3457321))) (node (node (lf 6715398561535624495238) (lf 774711502937882664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503777927) (lf 16107700344) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 747687700915863588) (lf 7449960491) (lf 7449960491)) (lf 3342691)) (node (node (lf 59927477723179) (lf 1080959579623637036) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 116008006533134) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 7674638259462424887334) (lf 141303419347177) (lf 141303419347177)) (lf 123156846370860)))) (node (node (node (node (lf 1138823) (lf 1144021519413788718) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 7822257251347178405932) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353737) (lf 116010422517802) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 828759092217905194) (lf 16443662515) (lf 16443662515))) (node (node (lf 1679499) (lf 105564391850024) (lf 1679499) (lf 1679499)) (node (lf 64324987412501) (lf 116561118134324) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 1044909887320309768) (lf 1728667) (lf 1728667)) (node (lf 1153061709118619870) (lf 8707908134668730171440) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12550660251) (lf 112163072229452) (lf 12550660251) (lf 12550660251)) (node (lf 1423171021246464044) (lf 100063880609846) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16443613413) (lf 801718803024461838) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 9445795923012080205892) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 9371765736944066543656) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 1008919579919499340) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152620) (lf 8707655926492527198244) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3252619))) (node (node (node (lf 1122437) (lf 105565599850554) (lf 1122437) (lf 1122437)) (node (lf 130853696299174) (lf 918828890037256236) (lf 130853696299174) (lf 130853696299174)) (node (lf 102762974708232082422267924) (lf 1153044111965552688) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706416615636) (lf 1153022668266995754) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 927837190347636870) (lf 918828892587393068) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772698647) (lf 123159530078260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1040479) (lf 7674674271766769500168) (lf 1040479) (lf 1040479)) (node (lf 3219847) (lf 8560226096787239862322) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1144026466142371916) (lf 1466531) (lf 1466531)) (node (lf 140750441873584) (lf 9371900854828492554298) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911015) (lf 8707800029585975410702) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 128104447402121) (lf 7822320299542938452008) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 131956429455444) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090799) (lf 882795691481989156) (lf 132507192090799) (lf 132507192090799)) (lf 3441023))) (node (node (node (lf 10134560903) (lf 13087801464) (lf 10134560903) (lf 10134560903)) (node (lf 132503030833321) (lf 1144008871808794668) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728711) (lf 639585917903945736) (lf 1728711) (lf 1728711)) (node (lf 70926621024313) (lf 1044949469739221034) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10134659219) (lf 95668115832878) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 7822257256844736544822) (lf 31339772813353) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 1044909887320473608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 9445831945212029468728) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 16107421820) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 123158994092108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789388457) (lf 828743699323617300) (lf 132506789388457) (lf 132506789388457)) (lf 3490133)) (node (node (lf 32438747504683) (lf 131952670605352) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738501) (lf 139654083887224) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762097385646) (lf 9445777891021384646692) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 954870334661230632))) (node (node (node (lf 110512261111941) (lf 15033720952) (lf 110512261111941) (lf 110512261111941)) (node (lf 133602945163411) (lf 123156980269102) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101272277) (lf 8781388844198808289288) (lf 15101272277) (lf 15101272277)) (node (lf 70926889558125) (lf 882802288551755824) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10671546503) (lf 954863187164561462) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897448) (lf 9371864823832450269238) (lf 105565532897448) (lf 105565532897448)) (node (lf 8929278100447367282850) (lf 9445795890026731372552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260715) (lf 1153035862406725692) (lf 3260715) (lf 3260715))) (node (node (lf 8486322024707295297670) (lf 6862972514117985091624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 139650862661752) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 8707610890496253411364) (lf 16846282987) (lf 16846282987)) (lf 3309929)) (node (node (lf 59927477723173) (lf 105564659417132) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 1004393987374891044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347121) (lf 828753594928267302) (lf 141303419347121) (lf 141303419347121)) (lf 94568939716652))))) (node (node (node (node (node (lf 548869) (lf 837765199141748782) (lf 548869) (lf 548869)) (node (lf 129754184655012) (lf 94566053478444) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436465225) (lf 116009483075620) (lf 5436465225) (lf 5436465225)) (node (lf 141303419117745) (lf 882796790993616934) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 109962438189190) (lf 16107462776) (lf 109962438189190) (lf 109962438189190)) (node (lf 1089973376418857106) (lf 954863182198259764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658288700) (lf 1098975073886765104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 172041) (lf 1144014371514466358) (lf 172041) (lf 172041)) (node (lf 33539064487979) (lf 1080980471015964726) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 738668407033200654) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 1071986461069115452) (lf 3244337) (lf 3244337))) (node (node (lf 57727112241189) (lf 9371729708147047514152) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 1080977173688991816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429788191944845590604) (lf 90164114571300) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3309933))) (node (node (node (lf 1335435) (lf 16107462708) (lf 1335435) (lf 1335435)) (node (lf 61027123585067) (lf 900825490133680172) (lf 61027123585067) (lf 61027123585067)) (node (lf 1080987069898653896) (lf 116011630624810) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68727597867093) (lf 1044931877552914474) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 123156577894440) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 131954817695796) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 792708305234821128) (lf 1810525) (lf 1810525)) (node (lf 70927023841401) (lf 828760192132251698) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14765211796) (lf 12886196344) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148527) (lf 105565599531066) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 882783596854083598) (lf 15369543845) (lf 15369543845)) (node (lf 3178813) (lf 9445795942803289505896) (lf 3178813) (lf 3178813))) (node (node (lf 57728185999369) (lf 9371783751342576058408) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 123158993502284) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 9445534696641506197540) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 1351813) (lf 107214866939962) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 1080980470344876076) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 129756532932668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 129749620326442) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435940873) (lf 94568604172332) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957911) (lf 16107962420) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345441489) (lf 9445561702846107680776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 1062950674377441336) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 1144027565653999694) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 131953878564922) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 9002749779680795328532) (lf 66527500509225) (lf 66527500509225)) (lf 3457353)) (node (node (lf 128105521160357) (lf 9371846801737359360040) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493458500) (lf 131955623428180) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203907735727) (lf 1098968476816998436) (lf 140203907735727) (lf 140203907735727)) (lf 13087801502))) (node (node (node (lf 13355835527) (lf 954875282128011340) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564880044) (lf 1080963977804431406) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 2023623) (lf 7674512142180183867400) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445145505848) (lf 1071986461069115434) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 112160789856308) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 123158188703798) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 9002893888271801679880) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 134148203724860) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 6420241649148895789096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 123159530963028) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 882786895388966932) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473751)) (node (node (lf 90068884532267569981440010) (lf 783720896652492844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028331806735) (lf 74772361216008) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107185) (lf 792724797103882278) (lf 132507192107185) (lf 132507192107185)) (lf 1144021519011135528)))) (node (node (node (node (lf 548883) (lf 123156980588590) (lf 548883) (lf 548883)) (node (lf 26941189349391) (lf 7600878308063751618604) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595533) (lf 116009617145894) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107209818288) (lf 1071947978161750054) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2885902347) (lf 139648916504696) (lf 2885902347) (lf 2885902347)) (node (lf 31339638579221) (lf 100063880069172) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056413) (lf 9445480638052814864392) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634747998) (lf 1098975073886781488) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10330573028832359645192) (lf 927843788423544890) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 137451504287898) (lf 131956429209654) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852564549) (lf 747675607495917582) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 1153055653616320572) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174537) (lf 92367030222888) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 131956429357128) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944442740780) (lf 1071946878649974820) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3244399))) (node (node (node (lf 7158066364012550996100) (lf 837769597188259894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 123158188621868) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 130856044576810) (lf 1990867) (lf 1990867)) (node (lf 112434676557187077582389300) (lf 97860561813546) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 113811198697611) (lf 1144006674933071912) (lf 113811198697611) (lf 113811198697611)) (node (lf 64325524299797) (lf 954875276826345524) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101305045) (lf 8707655911099364409352) (lf 15101305045) (lf 15101305045)) (node (lf 141303419248833) (lf 1044932977064640562) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999886538786652302) (lf 131954818400328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1432179320012849198) (lf 9371846811632964010042) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7047274535) (lf 1071934784022216718) (lf 7047274535) (lf 7047274535)) (lf 3211583)) (node (node (lf 92919941079177) (lf 123158188589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 131955086557260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503584176538450182222) (lf 7674674287159932289060) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 109964250579016) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227842879528) (lf 123156846018604) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 581655) (lf 140751649374268) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 114354578505770) (lf 17114783927) (lf 17114783927))) (node (node (lf 401417) (lf 837765198806204462) (lf 401417) (lf 401417)) (node (lf 100617327796375) (lf 16107110452) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564942032) (lf 1044909887320457224) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 1062950674377457720) (lf 3457297) (lf 3457297))) (node (node (lf 95119098552453) (lf 116558836760660) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 1144016568390189114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 81367887331348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359055)) (node (node (lf 128104984289417) (lf 927833890268758056) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 1144030862041382996) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452495) (lf 8560172045895129923620) (lf 140203773452495) (lf 140203773452495)) (lf 15033983134))) (node (node (node (lf 1122313) (lf 112161125793868) (lf 1122313) (lf 1122313)) (node (lf 63225610018867) (lf 105564794191918) (lf 63225610018867) (lf 63225610018867)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 801737494722134064) (lf 8523833403) (lf 8523833403))) (node (node (lf 14295408787) (lf 16107421748) (lf 14295408787) (lf 14295408787)) (node (lf 8120639529) (lf 1008916279908171830) (lf 8120639529) (lf 8120639529)) (node (lf 1892515) (lf 8781587002582412951560) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 1062957271447273532) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 864785697729773608) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 15033958520) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 1153002877057728532) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 59926672416811) (lf 7600842279266732589100) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 1004417075240370184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363537) (lf 6789194543922755797030) (lf 141303419363537) (lf 141303419363537)) (lf 918841537910636588)))) (node (node (node (node (lf 1204357) (lf 107214061633582) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 819749698503360556) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085556937) (lf 1044957720237375526) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679219) (lf 8560226090190170095654) (lf 7852679219) (lf 7852679219))) (node (node (lf 1663115) (lf 783718704742776872) (lf 1663115) (lf 1663115)) (node (lf 64325524299827) (lf 123157785034804) (lf 64325524299827) (lf 64325524299827)) (node (lf 1826971) (lf 74770951782408) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 8707746005082144538672) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1532059) (lf 102265185566778) (lf 1532059) (lf 1532059)) (node (lf 68723570860085) (lf 131953610129462) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 1062927584633110542) (lf 16443580645) (lf 16443580645)) (node (lf 3522869) (lf 1153035862406725694) (lf 3522869) (lf 3522869))) (node (node (lf 26940786647049) (lf 1008906383363850280) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 1144046260170244168) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 792723698397610020) (lf 132507057823917) (lf 132507057823917)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 131954483052598) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 1144019870012129324) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632900) (lf 122607358148656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654372) (lf 936849882931986474) (lf 16443654372) (lf 16443654372))) (node (node (lf 113811198828687) (lf 837764099294576684) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638441930803) (lf 112158508154932) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810645) (lf 9002812823478508863496) (lf 1810645) (lf 1810645)) (node (lf 1157564758318907584) (lf 1062947375842574386) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 417827) (lf 123158993813580) (lf 417827) (lf 417827)) (node (lf 17181450424) (lf 1008922877246472250) (lf 17181450424) (lf 17181450424)) (node (lf 16577798375) (lf 936826793187852302) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 128104984289447) (lf 1144019869743693864) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 131955220742222) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538181550126) (lf 9002839860469435924516) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 15033983168) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849705) (lf 131952939073580) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777863) (lf 1153051261945249900) (lf 1777863) (lf 1777863)) (node (lf 70926621122649) (lf 1044942872669356074) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1225023082331226120) (lf 123156980547630) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1107986675685179542) (lf 139646433427508) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942181) (lf 1152996279987961864) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 9003056044246666379320) (lf 3408153) (lf 3408153))) (node (node (lf 8412490009117514285188) (lf 15033679996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 109964048662600) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404841) (lf 801722101559345172) (lf 132506789404841) (lf 132506789404841)) (lf 3391829)) (node (node (lf 8560118005452542083208) (lf 123156577583144) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832771277) (lf 15033401464) (lf 14832771277) (lf 14832771277)) (node (lf 9372026984762366017710) (lf 8707908128071660404772) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 139651064250494))) (node (node (node (lf 4899282953) (lf 123159530987604) (lf 4899282953) (lf 4899282953)) (node (lf 92487031319405306755432466) (lf 1008922876441165870) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901705) (lf 7674584199774221926408) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 8560118009296671146032) (lf 16846315707) (lf 16846315707))) (node (node (lf 450583) (lf 837769596852715574) (lf 450583) (lf 450583)) (node (lf 105565532897448) (lf 7822338321638029361206) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990851) (lf 8781695088973470040072) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 1044949469739221052) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707362447522) (lf 774711503206318120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 16107700348) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 6494001601647080685604) (lf 16040960235) (lf 16040960235)) (lf 3178857)) (node (node (lf 33538393350181) (lf 783720901215895596) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 116008006680590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 8560081975002093977638) (lf 132507057856721) (lf 132507057856721)) (lf 123158389948460)))) (node (node (node (node (lf 1204359) (lf 12886237236) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 1008908582655574060) (lf 34637770743847) (lf 34637770743847)) (node (lf 1008921229322191048) (lf 116010825220138) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880243) (lf 96761050169386) (lf 16577880243) (lf 16577880243))) (node (node (lf 1417349) (lf 900812295054622760) (lf 1417349) (lf 1417349)) (node (lf 33538930286629) (lf 15033958452) (lf 33538930286629) (lf 33538930286629)) (node (lf 2056395) (lf 1062924286098227208) (lf 2056395) (lf 2056395)) (node (lf 1153061709118554334) (lf 9003074054247129382960) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12550627475) (lf 113262583857230) (lf 12550627475) (lf 12550627475)) (node (lf 11658900734477227950124) (lf 1144014369366933558) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15906676933) (lf 828740400788733966) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 9445804930211334963268) (lf 3506487) (lf 3506487))) (node (node (lf 57727112224777) (lf 1008908582387138600) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 1080977173957427276) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855504637150434525356) (lf 9445525689442251440164) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 107215270133818) (lf 10000343173) (lf 10000343173)) (node (lf 1071953480082833550) (lf 9371864818334892130348) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134704470204565) (lf 1098976173398679602) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443539668) (lf 4161241130) (lf 16443539668) (lf 16443539668))) (node (node (lf 927837191354310794) (lf 927836091842150444) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65424767508519) (lf 131955623100468) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843423) (lf 8560117987306438590472) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 101159230996536) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 123159128031310) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 131956429242426) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9445669792535699652622) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 101716705222821) (lf 1008916278968647720) (lf 101716705222821) (lf 101716705222821)) (node (lf 8634004080183119200394) (lf 123159530373204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 936838887815741476) (lf 140203907735783) (lf 140203907735783)) (lf 3473791))) (node (node (node (lf 11208302727) (lf 12886237308) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 1144008871808827436) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950943320) (lf 1062963868517138474) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013707411) (lf 100066161770548) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1008908583326662710) (lf 3825655861) (lf 3825655861)) (node (lf 1892581) (lf 1062924286098391048) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 114354578505788) (lf 3178789) (lf 3178789))) (node (node (lf 30239724216359) (lf 139654084149374) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 131955087114316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474212521) (lf 828743699457835028) (lf 128108474212521) (lf 128108474212521)) (lf 3539285)) (node (node (lf 90067113590792198824411146) (lf 131952670638120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480325) (lf 139646433460344) (lf 15906480325) (lf 15906480325)) (node (lf 9372022478413690945710) (lf 8781713118765142343716) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 123156577935400))) (node (node (node (lf 92368171745412) (lf 15033983096) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213598867) (lf 1144037462332391470) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564368585) (lf 747672307753074696) (lf 14564368585) (lf 14564368585)) (node (lf 70926889558077) (lf 936845484885508144) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282224791) (lf 123157517418550) (lf 12282224791) (lf 12282224791)) (node (lf 12886417576) (lf 927841586850152502) (lf 12886417576) (lf 12886417576)) (node (lf 1876069) (lf 9445804897225986129928) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 1062977062656868412) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 864786797241417768) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 1008918480139419720) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 8781397866791225835556) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 11879686309) (lf 900814488306352172) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092016033906830) (lf 116009482928164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057660081) (lf 8560118003799113007142) (lf 132507057660081) (lf 132507057660081)) (lf 107213927415852))))))
set_option maxRecDepth 524288 in
private def p27633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb406c80e301be319c01b8f7b1fd60a0c27186150c42187467885110562052c37186e50f3a1e4c3c286d10f323fbc666800d18ee0ac428883cf19da1a0c4c8858c879f003463b82b1006e2fb45f780ed086610d467183cf06c93fbe0068fed18ed3fae0068c771fd63fb60fb8ccc9fd70c040068c7718ce00dc0988ccd170e3fa40a24f7b801a31dc37b86eb190e04c426c816500123dea7f4c6e31fcf1e747f2c72b06393dee655800d18ee04c464d81eb1ef6077a7f1c00d18ee04c415a82c5190e06040b14fe1858e03841424fdf8a2e3e927d9c47f08d93e9e0068c7709fe14447d34fb18a7604ec0068c77026205340a284ff0a1a1444289817f19da33c4671861d068213f42c985649f53338c21f863e9f1f01ac0bd4f378276003463b8ccd170e0a4c1568cb519e20b1435dc61d1e5d003679b8cab001a05fc7d88c9b026a3e3c7d98ccd19b60c1435d8fa89f67326c79b8fb29fbb024c05c4f8f993604e47c78fdd19991dee3ce877a824315dc2ce411f8242047c0174fdd9e6e32ac0068c9b026a3ec40bf8cdb041a0c1435d81e09f7f18547df4f8f8ae63e3a7edc51b13d11aee37b86bb0e06093a7ecc6fb0d8203027dfc6171f7d3f5e2ba8cee9fab086c1274fd38c3a33c27e8c79d0f093f3e0f489e89f9b10cc21a8ce31f8b0d04799c3df06c91e6e19f850f086a0d421edc1391e650f3e1ed83cf09490036023800c8dbb1eb438546cd860a0c72362c6cd0db918ce31980ed0d8a1e6a4c8c63307823f120acc1390a360562006cccd04de33c400681390d7a056428d852119d60ebc676868313222aac2a38ad49f97196c4c74fc9827205627e3c6f70d761c9c18e4fc5886610d41b28ce29f870d041b24fb780ca05e27dac53b19d53de62928155827205527b8c1391ef1142609c8f70801b14240068fab99363dee6668f69860a336a3c4c0df1f111b1e36387888e531eb43754509826a326a0a9c13902a5003609c800d0a12054e0f481528a13003409c85090a4205640258ccd18ce0abc14a8cf11f4a32d2284c00d04de33c47ce8c9b19da142479b8ccd0d063d243c08fb50d761bdc7d446bd8272013c293815884df04e4292804702b1056e29a8564801b1ca465a8f7b02b63ec40e38ceb035a321c2978f690e5232d40bf8c9b1f563ea413786f90d7a1bb40b2800d1f8633b42808fb69f8708140adc0470e5232d409c815b0a4a33c414b8ccc8d831b043774fb79f8215cc38084dd0d8e1dd27d8cf37195604e40f48fb119353da63948cb51e6e3da40d68f7b997a0a2c66647299e6e32ac09c8f7b18ce012c7db815b0a4214946768cf11f863ed43944fc383f63332394c17f049e1c1435e8729199a1a0c1904fc18ae607827dfc63719e13ef62cd8fbb8af215ec2524fb799363cdc7da8fa90dee1aec3818fb69f731acc6794fb783d205fc79b824f19553ea60f48fa89f6b326c7d9ccab041a336a7d5cc9b03d205fc79b8faa9f5b1bac3d6870282e713f4017817309fa00bc328810105ad3dee7d68f7b13d13ec60f78f8f99da011c7c74faf8272149430e815b002e0a127d6c151199a0abc7d34fab835a071c6438f6919d614bc0b186ed0d7a1be47d4c1e10ae608146764fa799e23e9630e86369f471bb47d0c7af0df13e7e0ff8f9d8272054e02381529f37036c1394f99843e326a7cbc5fd0b393e5629289e89f0f04e40ad49e98272011c0ad496792ce095c12c896e92cf27a413089669eef0d04027852706c13cde7bb81ff1f0e3cda369c6eb0d761ddc2a546c58d8a1b4a7c9c1390a3605527c8c7ad0ded3dde0ff813900963ddc6768f8f8a42056a7bbc04b03fe3e1c65e813902b614946788c9b1eee33c4666868303ea28227c6c47f096e11127c5c79d0e753e2630e82869f0f011c0df8f858272054a7c1c139009e149c0ab4f818f0a3dfe3ce86e29efb143401b814c9ef7149467882af19993de6292861d050e005c0ad4f77854633327bac6c10ee613727b9c58b0dee1eb43c04f7185020a0c00b84e302b51696257847d099516862d084e10b49030609a80570442059205fc0bf003a03025c3cc77199a0aac63347478e8e2e042028b869edf1a9c5bc4b9f827a044c08b82868e8f10242038b9e8d93195436446cb80aa14bc0b246c98cfa2f6a2b6c56d125d113e3d387a90d921b2c3a386db0716113c0874f6d8f4e3dae3cb87469ed3321c6558f678416326a2b6c8a90a8e256a2b5c56d09be15aa7b2c60704d13d8e25f842b08fa11b27b0c18d030231e27afc4bf081a0ee41fc4f5389823d4a1cfc133026204d46ba4391873e0e44236431386263d7633c867709f90ed608d802e875f0ed422b83ae9eb704e4293815a9eb315fc2be84a4822b044c08a802e8aa71ecc3ab45518aa6134c2a843c7876e0f1a7abc3bd07fd3d56260836b0772102c1fc4f5386d60ff27a8c36b097e10441fc4f4f8cea1a7a7a6c4bf082e12c42644f4b87720f8a2eec6750c420a1a2edcc81194a0644656430d8bba13a42ed430b861a128c1854f498ae616227a3c52d0aea16ca7a2c5cb0b9a02f27a1c23902f93d0608e81289e7f09b41614f3d81ee03ac087448388f60b9c331444988521124241843a9e7704440944f3995d60b7c5514f3798ce042465e4f35812a025c2524f338096056a798c135044e0c140f04f2f81be0a12796c1310291) (q (ReplayFast.packedGroup 6 0x1bec3ce86e3028e14341018cec83cb00c465e800d18ee333414f8365190e079464d81e9027a04c40ce8ceb0a76336c18281df0df61bdc3ce87ad0dc61c9c192831f0076080c6718ced068214643418fd309f90d9664d803106ca32f24c8c057044204c44c8816509a613640a38ff10889264609886eb0dda1eb43d786df0df2051c26a844486cb003463b818303d20d920a2c147132205142868cf11e6633b2798c0b900c611b235dc6bb19e11e6606f8281827a0a02222c08d0442078a0f2c1e9193607946438031197a003463b818306cb04c41018ced0a1a333414f81470dbe1eb437586f706ca336a1c8c031197a003463b829f06390d9615d879883cb00c465e800d18ee333414f820319da14342b78c9b03d204c41b2814d0006336c1828fc703c90d9666681e90dbe1eb437b83650dc61e7439586df0f5a1bdc0188cbd001a31dc666829f040633b427481e9027a022c0468c5f00ca08cc0bc825b04ba336c7988305063e33bc3408f451f710d962b7800d18ee04c47b481e4864b07a40188cbd001a31dc098814d028a141c0c18ceb1f62321a191c4af08890c861c8856281c704c40c1822d02c500c6071832506ca3fac1918031066233cc66682c5190e0ad41808c9b19b6003463b81311ff21eb4393820319da1a0419043659fd62fbc1918031058e038c7a08ccd058a321c66d82b506023e6464d88b10e5e3e22192cccd001a31dc64d81f101c600c464d8323058a321c66d8f99199a0ad4180800d18ee04c47fc87ad0dbe3ff419283649ffb003463b81310006077c397c6f90f5e1cbc1974ff98dd61bdc3cc4f89801a31dc0f881311e62077c677808d046e317a5f6c4d902d10d967c48cea8647003463b8bed19da0c8c0fe8ccc86472fb4676800d18ee0d947fd8cf10a2200c41808131199a3fe4341832317da33b464d857306ca3fec6788ccd0d063fe40068c7700620c04098800303ca1bdc3d68727063d3fc67c886de97db00c47f8811717d93fee09e861d05093fc61b2813d0c420a125f6cbed17de2e1c7f8473d8eda1cf27f8c0e304063fc27fcc13d001a31dc1568fd305093fd639486de864b003463b850702620c9279bc13d09c60a12191c14d0dc61e743958322864b05340a48f3706493fc61b2813d050a3fbe27184f10b450d967f583649f4f00347e68c76970f0f4c1f084a493cf0db41d9436581be00345c380e305f20bec0d9825504b6336c6438f9913cd0c960c38c86824b147431b40319fd6038c0068c7700620cc466d8ccd19e6049467581cd06ca0b1c16482c5190e3f7c67882ad064918be28b8636864b003463b813117da2fbc288867f064a1cac393879d0f5a1b8c3c5814d1fea00ec2b5839119c50d96666813d001a31dc14182810c2a187406c80df19e2319c5c385110cfe00dc1b28632824b038c018833119e633347f5813d001a049414182810c3a037c6788c67170e19543174125801a31dc2838ccd19b63fac15a82c5190e061c09286df0f5a3e9a092c00d18ee04c40a3812502913e9e0068c7702621bac37b8799193500c67f5800d18ee04c417c82b5058a336c6438031024a3e9c67585070a5e061c0a48fef0dbd3e9e0718f89839a0bfa092c13d001a31dc01b8c6701be3e2466682ad19e100c617c82c5190e336c16482c7056a3fac071813d001a31dc0988bed17de3e9c1438f8909c613dc3108cf10a223fc40a68147006200ec01b818719c6319c6758391024a048c1b08ff787a212927f8c00d18ee04c436f87ad0dd63fc436f87ad0f1613ac27181cd0aca3fd62f685f90c0633bc6768cf30a6215c41168ff38d1a16c27d3c2f9058a321c66d82c9058e0ad47f5800d18ee04c400b802d01b2037c13e8c67006e3fcc6788ff50c7a10cc07686d10f261b947d3814c9feb003463b813109fe145c0a68ceb0dbe14bc0c38fef8f5a1bac7f74ff3801a31dc01b81310a22053436f86e50f5a1e4c37586d101da10cc21a8ce31fe614647f84ff3801a31dc0988bed17de0d8c1c88ff199d614bc0c38fef9f32058a7f5c00d18ee326c0f88ccc9f9b07c464d4799843e0c140f081df09b200240b44365993610d4671800d18ee04c42888037029a1b8c3ce872b0f0a0d9428f8ced0d063da41914365886a338c219802d002e003463b851106ca3f341e08ced0d0615cc2c6463186de00ba317c61509e2138c0068c770262144401b814d0dca1e4c3cc862f0c6219fc341843519e633b467185fd07be166a7f0c33f086a0d3a071ccab001a31dc0718181190e05fc16282fa9ecf04f400f82849e6315d479840e39956038c1628f67001a31dc66681f7079e3f827b3c209027a3d9c0be806518be083c64d4f678a7a33bc1088c9a81c732ac6438f671956038c3d686df199a3f860068c77026207dc4c88cf10c3a3f84676850d028e05245c3803b19c63f8e291843f0c753f8609e861d1fc2003463b813117da2fbc28e8f33028a05245c385130a0e3cbc6718ceb05920d04026843f07220d8a799c51d001a31dc018803b006e338c6338341087e3cca4c8c1310a220ab40a340e3990e32ac4c880e29ef715c42c449918dd6003463b8131056a3f8c0b084d300023fbc1e7814881c732ac09e800d18ee038c142861d19e23fb40068c770a2204c466682ad028e0f3e37087af0e0a093a071ccab027a003463b8131002e) (ReplayFast.packedGroup 6 0xba79fc72b0f3d1d863dc876108a53cce324864d09f934de352897512e212fc25984cd08b625dc353897912da2252679c4c312da11ac34e47bf897e107424084c88ea71efc3cb875299e319141708f3e99df12f44ba86450d2219ac4bb4ce39eba0c4265ec1110e5932d621784a4990f14ec2b34c67815600ba62fc4c51e812fbe232846b1e810c8e21583228e3b0b0c3d2871c8db31e9436c4bed89861a74251812892db130c79d47918ce619c427e478984523a123bac4c30cea1a8a3b9c5150b39110621584408eb3130c2e386a081130dbc2364087810e004c04447438b9a174427e472f85be0b0a396c4c501fe04a2390c7350e4116962d287568e571ee43db470f823a13147a0830f01f203fc142470d86d60eca385c7b30f611bf63ac86870f4a1ed2159c26d05651be61c686f78eae1bbe3d987428dd71e943ac46e381fe3d0235dc7b10b4b1ecc3dd456f8cd61a1a26bc4bf0b49046e08d8128829300ec0a444d588fe12dc2214353896a0d4c2214391877a3d4213bc20f1a6d07962a0853f08d9051633a80318c9e1a72003c13b0a823e3a002c00d18ee001c6558fed0ade001c655800d18ee0014675819912da1b843d787050412093a002c56f001a31dc09886bb000a13fc28c814d0076338a002c56f0d763eac0a28c67072200c465a800d18ee04c426a8277000a07940a644d580623efc65a43918ade33347d58fe70e1905162b786bb0722321c0a28cbd037614ec7d58cdb041200c465a800d18ee04c401b80db1efa053467684d309aa135c13b870f0f2615943c885f50bc233cc7f98cee8d7715bc6668fab1fd1051666d8007195633342b78fab041200c465a800d18ee0adc0ca86bb02891b6e3d486cd8ede1b6a35dc6df0f5a1cb4197456f806232d400686f718ed0e460038cab001a31dc0c08031196a336c1608fab041204c44b686df0f5a1bac3858161001609ca0efc53b028714542b2400f8a2e1592003ccdb006232d43958031196a001c6788617001a31dc288829b041204c464d8143190e08d411986bb19de317c04681e70df61e74371870d0ee609dc002800f029a13740f9852d19da1c9c6754143993600c465a800719e2185c0068c770536336c1048131058209d438787930de21bf40a18c5f046e33bc2ba85310721050e046805717da079a003c1df000e336c1048031196a003463b8c9b061215bc62f8233190e1b3416086fb0f3a050a366ccdb006232d418482091f1233320a1c4d709a604c4377870d02c6050c13a456f8ade003463b81df000e141c675850d19da029c39382448adf077c00384d319b608240188cb5001a31dc0988235046e326c6438c5f06120b0402b808d02d23e8c0f341df99b608240188cb5001a31dc098856f09b21aec64382c10e5e33bc11b86cd1936317c676830900ae023428e85e702d21bb43d786f903be07a42ce472f8aea326a35dc2351fae326a003ccdb006232d4003852b0d760ad416082b7190e32f411a81b319de14b467585170aca096417b46bb8a56336c1048031196a003463b81310d7633bc11a82371936321c62f83090a5e015c0468ceb03ce145c2f686fb0f3a1bbc0b0817f0ac91aee26d8cdb041200c465a800d18ee04c42988c870466326c62f8309011a079c37d879d0e1a1bdc13a400799b608240188cb5001a31dc35d8ced000e1dd439987010e5d1b3666d8209006232d40068c77026208d411b8c9b190e317c36682c100ae1bec36081688e5f1b3464d472b8606333237bc29319991b36098830903e63f020f0c4eb0c6d001e0068c77026233340f08007007600dc26e8ce318ce18547f141e1801a078463b46bb9e66003463b8ccd03c33f340188cb5001a31dc1498cdb06060824098814d0dbe1eb437b81e119350f3e2788636872305a400481e6863b0ad417b41e58a2233c427f85131f5100c666d8031197a0794655831d0d9a003463b8195193607ac1068390863b00c465e800d18ee07946558301199a0a7c0fb8fe90639038e15d853101c50e461e78031197a003463b81e5195606544b6431d806232f40068c7703ca32ac0ca829f028907967f58031197a003463b872f07221aec18081e5006232f409e800d18ee2fbc08b8ccd063a1cac3ce86e312da060c0ce8c8719d60b3c192812f11651aee1c8878902fe0c0435d896d0dc61e747f28ccc8d7700c465e813d001a1aec63b47898f1207947a28031197a04f40068c770d7625a27a2c031197a04f40068c77030606746438ceb0a7605dc0bd8259003e0a14271856492db051466646bb854a0a9c35d8c668f13003463b81e5006232f44fe872f853e33321c8ccdb0e5e3334366817f1f4e0514371879d0e56326c18283908e5f336c0188cbd027a003463b81310f12060c0ce8c8719d6326c1928c5f044a02346668fa7060a077c171872e8f13336c0f28c9b199a3e9c182896c8e4f17e428a853b036e1592366c031197a003463b82a5054e319c6788365827a1e2218fc575045202340f141e586ca321c0f2806504660c7c64d81e9006232f40068c77199a0a7c0a286e30f3a1cac3668cda864b08cc29d81b71f6d0c7e0188cbd027a003463b817f033a3ed40bc41e59936317c0f2822519b5079664d808d006232f40068c77199a0a7c0f2831e828b003463b813102890c7e0f4800d18ee04c466d830503be))) (q (q (ReplayFast.packedGroup 6 0x172430850338b9240c620783faa05f017c7b4502d80863f0a815c345094928a63148a28a0530bcc1308334a04f171c7a7437986f21992812c5c507ed408e2e286a0a0431e4434d501f8c86198a80ec25502d6074a343c66d0d0d406e11a85d8a0331e4434e5017829a1cfe39f86e88b9f1a947e645cb8b9e172c27e50158a3e0d827e6c4b30ed90f2e21b8fcd0795404e25483c71f9a10da4b4c9690cbd404632387650f79403e30d8636a00f0b84331500388ce0eca7f3c36b07ed3efe024835e9e970124291836299df0da46774f45815602c4017473580ca1cd251bc4b9022a049a51ac40f1e9528ce3238fbe9463149c7e14a2f8916049a516c3470871167e2bb859e9457017c0e94a2985da198a513c4df1fcd1be61a484a90df210e24fec975087522e651788b9096604444fe8401201d27f651784b313fa11bc23c84cb144e107451849fd9172044451784b3146a28c47d48a271466400c51684d708fa106c20a876d1e8a28a451586a50d520da41db8a370c8627f417686630f3e1d3c80383eaa00701d45178a33117212ac3139003201f132c22d8128a01b03dc16f810ea01701241b050098c423cba803c0a70255401604980a4a007106c20a8a2914560d241b48f5b086d3f8e2358128890f104c7f143c98792121c3425001895603ac316843a9fff193c3514ffd80b602027fcc6750d39022603180889fe73cd405247a388fa1e8a7f8c4fd1fdb0eec2dd83f69fa3162c3b887788ec7190c33587650ec61ef43da87a91fa13fae33586430d1d1afe35f8553086d3fa601f80809fcf13ac31a438d871a1bde37b84369fcb00f4052801d01010fce7ac83f3077d25e617389789fc70dac1fc4fd786d20faa7e9c54b09ba1de2080c51d0b3903ee08080fa9fa31a3c32f86850b4e15142c0860c87d31d4c1f443c5869210e41e28fcd8e9a1d6a7e3c0f9005d3f063218fbf8cd61a427dcc45b02593ede29183608c7f0ee41fb46398c7e138c31c4f9b8966132a7bec3b707d53dee2838f2c9ec303e40724f5b8dee0e227a1c64f0d393cf628c836099df0edc1f447b3809a0d823d7c03f0086110a3d6c1010f4b018423647a3895e132207dc0fb005d113e23c844e8f3b14b47f94797808e3d6a3cac4751e791e4e1578cee8293144c0a4478b8a023dea222c13308891e0e0c58f60826f04dc7cd46cb83261b2a3bfc1351f811dbe0988f7c82c304cc0b0473582763d0a13ac13704e909ce09b827282cb04cc0b24169826605a20b1c13302c5078e09a81e283cf04d40f3434d867e0d321a7c33f069d0d2e19f834a86a30cfc1a8443d885210f20a3c131028d0536098814c87d712ec1f5443b885210ea21bc429086d1a4625e86908d1f12f43474695897a1a521f7c4bb07dd0fa625d83e887db12ec1f6414b8262052a38bc7350e2d1d8e3b7876280231e7400844dd8f5e137239cc7af0e711b863d786e08ee31ebc3c1474d8f2e1d32367c7970d9d1bd63cb86f48ecb1e943b2476b8f4a1e8a3a5c7b30e951c4e3d987128e671ccc3ca47698e661dfa39fc7330e7d1cc63c987308e4b1e4c39246d18f261b423b3c7ad0f1513763b884dc89131dac24444538ece114a3b2c76508a51d8e3b484528d7f1d8c22940118d7e00427dac52f02cf04cc0b34693897a1a4a241c6450905046e262811a89ab10ac26a479b80721e6a18fc135063d3ec609d8fb69e9f130c7a74f5789823d5a2eec13d0bb90d761a0835c86c70d041b14623885e188a072c43101c9055e09c815682f704ec0bd417d827605f2267c4bf099d132e25f84ca899312fc2644179827605e20bbc13b02ed05d609d8174888f10ac22344438856110a1dfc345077d0d7e1a0835e86c30d041b043f989820fe2268c4bf09a10fee26083fa87ef13041fb43fd89820ff21ffc4c107fd1a8e26186a28d37130c34d469f89861a7a63bc00d18ed0a1e09e8286851304f41444285827a0a12141c13d05053cbe09e8f2e825b13140964129898a04a234ec4c30d391a8626186a08eaf12043ab432582760c927a6c4811e993eae25984cd897e12042664fa9896612fc240841d09953e9e07f812f898a04ba79dc4c51e753e8e24781269f330da47c7c34907113e3600f80f2825713140954f899e7e198a7b4c03d00fd3d4e27585649e8b18a44fe4d378a6e15a2677c2a9056236a23abc4bf19dd1cee7e8873a8ddf0da41e383890dde1d2a36bc51b0acd11463ab84510f661b5c0874cef8962105c2654c8d896210341f147458f4a1d1263ec66f097a0ca4323869092f319143334031898a00c23a0c74f0e8110e621484388edb12fc266438b86d20e2a361c0110eda1b0a0a2c4c302891d763b7875c8f7333dc63e818719191d3e3dc874e86a710ac1a945db8a8e11dc03b8369080e0e2a0d3cdf7034e176a4bbc4131ea51ec633182d385a61ec24bac9690cc525ce2e386b885a71ecc3d042d185a211ac16949718cda18a4343c3170d0d25be3558336861f123c248830e92d710a4313843a8dc71314371489587e202fa3dbc7b7112925a62a987a08f6f13143db80ff1e75259e2158f8c8f6f1edc44a47198f721c623dbc96f098a1edc4bc896d08b625c425986ad09991ede4b8896f1a6e25d44b5864512d2120c3cf87b90f6e33bc19689730d5e259c19c496992ee25d431489688b9b17347994f418126) (ReplayFast.packedGroup 6 0x2cac3e0840115522ad41bd8aba86cf11d4255836701ce0b6c21d87550e560f143758c7d15310f16255847508761d7c38b837d09662bc435f437d95920acc5a043678c721e6456b8b4f179a2c7c18b826d0c5a3aca07acf9901ce0bcc16d80f509660d9c35286570eda11bc1be86a7087a12ac1e2843b0eb63dac57a443d95fa41121e2c6a709661a943b6848108de12ac556843b0ebe1c5c36282b3165e01d43ca437d81ea12cc1b386a50eda120423782f31f32039c32b86390f320b6c224837d078a2f3c5908ad9173603dc1368c3f06f10f1607a84b306ce1a9426784010eda120423782f31f32039c32b83c516162c645798b2b0f822bec6788b00878b0bcc7cc863901ea0d9c25980e70cae0b6c352876d08de12041be84491f1a1e641e29045178e09b41308e711fd2033c65b43c5897a0b6c07b871906f22aaa1bec44915c62d445968b3b01ee12f41bc436781ea18e41798f990f32039c16d83c5176611cc224836715c62a6c5a880f70c5612f44fe837909522bfc5964367889211cc214843d15b22a3c25e8c7d01ee1eec3de85530ed61b643b28667021e0d9c2a2806f06fa2aac3ab8481156e0ec42548a2c889319143218b20887b18ac23989fd0cc612143cf87a10e56154c21e8347171a04444b28c7d12090f167cc80e705e60b6c54883c508f60b6c0738a910c862e2448386290e22112447e490785b6039c548864317122a1c22489068e3718a482743c585b6039c3218b891f320bcc56e83c50222244207ac63905e63e643cc80e705b611ec82381110e3603d456f864516862a445a483c59f322a543148b3481eb0bcc0738f990f3218e438d82db208e04441e28bb315962f64315866f01e90f1617980e71f321e6431c871b08f60b6c5488643078a31f43de876b0cc618a43138abc878b0f1459e8b048e370b6c830871b0d4e412c58a471ba0c211ec5658b1317b22f0407b8af90c561c6c38c8553094e10ea830d0651685411e8239061123241963538b44a0c34184831cb130d4e2c52830c957209711ec3538acd178618a41598b032001411e82389130c8a411c23d8957120f2a4448383292095411e58990470956252282fc1eb03f207dc723505d83e207cc7414f8d80263e3282dc04b161b14947c3444982222c321e2cb050c562a221bcc42906f21d543af85530ec21b143d0810f06fa19921bdc3b707890de62148449087a0dec08786d50d8a1d843d5837886f70dec1c187610f3e19921c9c3a3072611b229bc5390a6e11b282cc1f103ee38b282bc521040a3e1a82ac473207318ac25489fc920f12ac4834439869210e2483d0390c861914483503988e640e44fe862b11e5411e8238948a09723ac4a890498c523e263358f890d21411e239904713fa40e43158acaa08f190c3228b14a073189c4fe500d8c3e3cba7ccc04501e6037c1854aad8c4e2ab275dc31b0b0a3c22678c34920251f0620a84ce8f6b33c4375c2db1792413423a868702221f02343d04d095618b480086eb0f6a1a1c48b4cf199e204444784cf1961a23c23e0c2db1792413423a84ab0c5a400437587b50d0e2c3448b47218e421f025e4c71d15a92ece8258ac2971b10a423980f515b22c845a8864501ee120c13689fd0f3e1ea461f8ebb09521d843668bd9176640343ab837b173503d6239864313fa198c254879f0f421ea439585530d9a1a4421e80f515360ca454740f58e5612f421480f518fa403407b8aff0ec20dec59640f5897a2c4c57d8757120a2bcc09480f52072043a5c4c4731693189c59ec4ab13f92cd659a905315292cd607382db0e222444586c12915cb03e4562c04501e51c461598c7d0e561c42548ca91158a2c3459e862909060acc38b87aa952311cc31384ab13fa10ec32286eb15222b943da897096071d7438a4afd88f61a943538bc9161a2cf45e187bf05662e3438a80750d9a403257acb1b162a1efc2678af50802106c20a807515fa3e64581471988f61a9416d8719087612a48248b4316922cd4595c41b099d2bfe5a1875716691c6625e864501ee10a423d87550ebe154c38c87610d8a1e843ca866506fa2be45a18b490f7e2cb257cc32919e12ab623d86a509561a9c21d8ad315222b343af87bf01ee1b145568075021d2bc623a86a520021d6c3af8f6b0e2e1b14578879505662d1c5a087bf00ea2caa159c31705652bc623a86a5162e2c443df84cf15e2100420d841500ea2be47cc8afe967301d45cc84cd17ad2c263528b3916122f3413680f70652191c1618bc5177e1c7c3df86cd171211e482a4657a08e195c31586291615195e82386570c5618a45e783291675195e07b86570d4a411c3158629167633c45e08bc70e3e1efc3668b8b20ab01d480650478caa195c35290450c4e2b2c56887bf099e411c55546bf8d4a2b545468ad708ea03dc25584bd0c8e2b3c56487bf1552133c214841b082a2ad455d834906d21afa829c48320a33cfc63e471d963a2f7c38e8b4ca09f1ec44b8504d96722c245e6871d98fa0ca407b826d0c8e1c72825cb0b179e2f2c59d80f70c8a31f4194826d0e3b1c743de5049865209b475c50478802106c03a86f9156d41165608ac50d4e2b0a821c36b08260eca26ac35901e21352820c457099140b681683aaa07f1b1c2c5503d85ce22d281dc6270cc540e61bd8760a06f17fc2645035882a)) (q (ReplayFast.packedGroup 6 0x2cec0f681f71b152cee6cd81f11c4d2ce61fc85d8966f037c1444b35830e051a597c5e706712cb673281f11bb92cae0c3818d1b2d2c862f08142963f057c3db4b0b81560bea584c69105f52c1653081dd152d2c0e0c98d76960307047c24aff95922d041368b1095fb14840aa47358a7a1cd2414c4af08fa1db2348c8290d2116e62dc8afb8d3e1936350864d0f2116e62dc85bf15f33ccc80c4af58ac2410a579c4e709f218da578c0b3015a00ba572c13b02720752571c04b088d2b76025804f08852b6627684f30bb12b5e27085d8958307747234abd896e110255dc47f20852ade25b83ca905302ac23e84af0eda1abc414882711de1a24558c0e11e76044407880fd1e8204aa30fc2830c42187c34e4aad81c203d479d8111025603c407e8c6695371a9c3358a998cc63cfc3474a95877a00ba1a9c47f06a51a5623f83b28d2302ac34a869095231aac19c43e9865a0fa253bc0450092110a34ac8ed008a12dc33343e98b5a0da41db83e90d29209618c8aca8d231a44476479f862240241854691904a208c07083b5012600bc07e8f3a876b0384096812b01fa0ed2161cf330d4103d625b8f3b01c2044422d80fd0256110c0498049005d02c6023905681570b0c05888ed01620b0c07a8ac9157a0bcc5448acb01561a44566472b812602f2348c111158e049c3558718815712ac3138645104a208c353866b09061e7c3d088ed0e561c2c08886910d0a0cb40958a61106202ac5588585140523de3c885cd8d3a173434f487d8a9a21d63b486e89063044425c81268ebf127c1f1471788b611a41d844f19e7611ac3ac44a7891e112608b831086fb13c431d430f98fa1c8457c411982220c42070c11901f204a2058c2c301ea0bcc05882db162225545df847501d621f443f81110c722f5c31690010ebe1c5c1be8c5f11fa35b407e812b0636024c527809f005d02c616180f505e611ec070887510ee129c0888639178218a40588c5f11fa0f2c07e812b061e0a1425c809309c613c45d0802f013e29142d18eba81632f043148111160a191459b88f708922cdc0888b05016204a4194832708d62f0c53b87591779129e16180e112910d9e39f834c81c30bcc16180e111fe03ac31c862b01ea35b416180e105b619144ab831b17120b0c46186a504b60ce2070c0eb0c560b0c07a82f301c218e4589836715be0c5c6b6436796260444418883318be23f46b680fd0256024c18d802f013e284a070c0e10c8a03ac31582c308f603d417982db0c72129c0df8d471ada0d9c149811d11fa356433bc2850cee0c42253c2db0c560d9c19c86a513fa129c1e543679686044409384ab06ce123c3528cf320c10386075862b01ea0bcc180826d0c72356414080e1023204a2547c1191ec12a367178a8783d639ba516c111025502c679d8eb901f20a02055c0b101563cec04f8fc6920f045c1e5848f0621241674780cf19c123f607c8c5e91f71a9419c48f785b61a9409384a70e362f0246fc67517de1a723dac3f108450fb61db83ec8ebb03f47e3471f8d5a1c643b6871d88b2116c5f647198922123c7f1869c8e2b171c30546eb89622caa229cf6b08a51a1e240841d09a10de605b812a858703d416d868905861a1c322871508e60de4375871d01ea1a2416186870e2a1bac38c84b3099a2394239871f0c4e23ca38fc349099e100480988ef0f8223a238cc37908e6191434482db0e321c7635286ad0d5e23cc31386630f3e1cac63e8ad28e331a2425988e7165623ba375c2f301ea0b0c343871506f212cc1e5862b04da03ac31c86ea86f31a2425983cb05b618e447089190c5611cc32280eb01ee2fec5c483790d4a133448547158d0e0b0c07a868909660f2c17988eb122209b431c894f0c520c5c0938eb302260a02343c0f50d12253417980f50d0e1a2447846878d1212cc1e582db0c7211d434387150c5a258238ac4b305b60f2c34480eb1ae603ac2598af112c11a1e35686868dd7356435fc2810226049a161c2f3058603d434489028d0f1a94343871c85870bcc07a8689058623f2344c4b30ccf044409342c381ea12cc1e582f30586237a1e5c117024d0f16254834907950b0e07a82f30c7218ac48288f7062e03ac6b640f581ea0f1417988ff05860f147cc80e705b611ec4a489570956189c21d875f122623b438b82b281eb199c16186890c5203d435684b30eda11bc26683c50c723e341798f990f32039c7f486bf11ee23ec18b807519a91afe31482db0c8a1afc485891101ee0de403a8bf28d7f0c5c1368eb28d13199c07a86ad096613341e282c30c723e341798f990f323fa448289191262253c13680750c5632da333c0f50d5a0f1419c826111dd195e12a8338890b19145c44449966e09b4582436797121c6c59b42c381ea0bcc161836712050b0e7cc82c3078a245a21ec5850d110b0e16180e7078a23c44a682db095618b415987150eba11d421d43c586ce03d21bdcb0305650b0e1618bd686cf2b944b642c381ea12cc356876d08b2116c5f6896081eb3e6407382f305b603d41b38b4d17922f7c5e58b1d15aa09b419486a508ea191c07b82c30e3e1b340878b3901ea0bcc7cc836709662f5a1b3c0e705b60dec1b38a8d0dd618b457884b316210dee560904d161212cc5df43678956039c23a83670c5a1ed4352867d159e2b2425984cf1f52) (ReplayFast.packedGroup 6 0x3ac37e50cf83d6372221ec4ad08790dd61ba8542a19b129404b83bea197116c6ec41e189be0782864cecb055636da5c6cb8d1b523a9414c8d5ca18f1d2c3158bc6a18b07940bd50c389ca13b42b250a389be428a6bdc4f709e60d146bd50c184a2401412246f980ee10242a386f8a17f139c2778564a17b0b9454449fd88e627f285dc013014942e604990b780b602e285ac2d705a2192c14350a78156429a518c04f146142ce07383ca86bb0d7c1ae8f77008614640ed50b18bca1a6a244c765091142be1d3856aa15b012c84650ab81be0a1a848c4b7088e259c848900a8ca7186431b84df0ca542a60ba817700d207927fcc47d06463edc6044d6186de1ec2634cc691ac13cf63568ff90ed90e6e1cd8f3c87b7149c1ed496b88e625aa853c25b0679429628a8563214713a42cd50a1809603ca84fc251066540963579024a13b161452343cf89c20f3a84dc05b00fd3d0e3568f42a1331ab419b507f8c8a41fa76aced51b66067c6604c698212043463450978a4601247e150958c9e1a82849c2030b41424628e851f088d35866b081071981423e1b783b295eb11fc57a508d8a423e1a845c5251f9141263219048a0df12dc4b3906ea113147431a50879c9a38b40fb8d92a10b12dc25250839602372281cc2ed207128ae0ed803d1456076a840c6ab028910f6336843ca0d7164c27e4a2b94560202832d06b1cc510f618c843c89ab096419c43f388264192078c953197a13545878b8f08f60b9c32283f3158e40e45de80f121050fce65e8b0f0c8a2f4c25683f3177a2adc59f871b158d41fe3218b1a89ab41fc5de84d52102420e43c887b01b9420643c887b01e941fe65e8b0f0c8a0b9c81c8ac681bb044479d812b0126037283ec16f0a853fe622c8ff8a00f1914803507b836a41e602f8082a0ef149431b507586160b1411e507387f60ffc1b58426a0e319d418849c180ea27023a5c6270c522afa1e4c70b0e9612b42c283c8a0df3ddc223506d85ce0bb45454eb78026005405c470d890210443864e3181de03c401742d385a61a12714c5570aba1e42562cac5024d37866ce90511c51345e7348f0903e237825b5c67508912a765b586290c4e2a725b5caa50c562daa686cd2d1a1a07c468b43079c62394c75b83071dc538c68368e47060638c2836c309060a3ac2835ce3b0cb639a2834c2350d45419e27084e90ad105c60b8817a92e739f474384351aa11dd61d983ad0a323f0a37bc05b0cd300f404146619ff225cc3ba43878dee0e1a225c661089619a2832c5c91fcd1a4e34983ed8ea60fb2057c0af1ead0df6270837ca0c3120420884ca87e712b41a483f2a07311ec0759038a0bb115c2654439895210e206ec0fd01ba00ba640c19919012a6e3218a9a8133123404c46f988e21be2332c47b0cc905c609d8170966b141c59a4bc185522f02828c1eb20b91e5616f8794980b148c6025001836a40ba590c53516412c060208b009f6711d4800414982620522604c47d18112a561fe83fb06e62a524bac6ab06691ec62158fb287e7189c4ba8436813302641f9456f8c861ec42b746658c8a0b9c3324dd9868213dc27284b71bb13a6e72f8e9b03da3be276cced920a20a8c1568db2a0a33b1c78482a71b85222670c88889db33b646f0829f1e111bf631686fd0875386643585850ff532361a08345191935fe0b58242895f11f4257844096070d0427b84e508fa12bc6ec47b996061ee40c9819f1afd376631b84409af719ec2524cf789ca13cc2ce80a30b3530de0e08156960733dc70c81851bb11e0e5818c370f0635ec0cb8c88878b10241e24a87950e368a812c25f067937de08884a49b370d141a19024986f2c0c6568d9b030a37da611c1c31f25110e25b8442983721441a48852981312bc2214c05887e0d8a4bcc47b20a225e2600cc051812308c0fb8c00981307b46044c05986e30140f88c1aa0af004c00e80a49f8b012428f8fc4a09f10245a9504d8b8616f427e504b8b5a2d925f2c0a912891b2e09986ca97c32f845f24c0983d63022823c51b039201040ab4fe3837a3f8a605c1cf17e318141354495892e12541884be197c22fc40cb8c0a97c306645f050458a7617d40a14c39874e020a0b8c4ed02e200ba5f2cc0517ca067c61c50438a7605ea809c05f00b608fa804c9210692246a7f1c53b00be05ea7e3c57303c52f860d28be09f8314f40bb4f9980ca05d27b0c5710b153d1e1f38f4694f71a9c53d4c15981230dc0c08c149e83017c0bc4c1780be05d2608c53b02f12ff66088f4117fa066460b4f41831a06046054c11980a30e40c38c109e7f1a9c4eb4ebb930a16b44e64eb99fea319a738c329121135ce02a8bf29aab14f40bc4cf180aa059a670c3850a9932de2ba81e2970b10142048b849903141c296887d028d31ae296854c98cf015c1178bf28b1315c43408588987f097c3584bfb897e2db25f9c53102c92fb604980ba97b3015c2978164979f05945e6c54d0ed21bca5e4c05b01752f0e29e8fb097830a841528dc6977f00cc7964bb39f02162a5cdc4d309b2162a5c6cb8d1aaa0aac6d04b8d852a0a4c6a14b518b820dc41fb4b4f8d4e3f025a0c3a10a32010c1b143c588e20f1254cc64315312cf61bb856296072c0c0cc818d034a31aa581cb03033e061c6404b03960631ba59dcb3b1c8a37040f58e809677)))) (q (q (q (ReplayFast.packedGroup 6 0x13e0278ae295c31d7423643ef86d2101c1f746cf8c4e190c7c440d78d9e035a556c05b1ed12a2e2e9869e92030d241c4457f92022ba21dfc57f077d299e41486391db9240641a8900906f455c07a4835961e20dc41a912f15c22c5c23d871f20fe2c6c58c8a8b20da1a9c824871b065612ac5338aad160d0c361f8830ca2f3226c19588ae9f4b14947d2830aa0e3276c195832d113632f44c942d1827a04ec16849f18a0a27c2794c11d20e1136e26d816683c714c42ba822303c53c7e3948f91018213642224e559c8a382c1108d2a8da71b4c0b24cff99fe3ca41c18f1e993739541c18c9a9b9b0e0c6e651779e1a39341118e12a2eb02dc351849f09460ffc234812e93fb1aac86d462b8c560bb44fe51738042009c05e51718ae63f628b2d16722c9176e7b685daa2df22e48b6c24d136145ae11e80bea2d3459c4785165a2ca23ca8b3d16712c218b44a651678c5218ac4a74c1b9836213a8b2c62711d5440608887c70f8a045287bc4df22012da61be8100953b2a745bd8b690c5a2a8a4fbc51121ed1d2e3a58bdb159e18b45e249f38c0e099a4f5c9f313ee27ac45c5051a2ca417c8288e1ea2cb365c6e181ef1b09458e1718073021d45867668dc90306384a864d0c90cba196478150c99e1e196c78249ed8336063c6bc479393da1e4c8644da1855a36828afc2971d510a468af8291054e368a8afcda905363a922eec5dd0d394576261864f08da126c34e438d86920e328adc03f0396426a8acc2170b65455e02280dca1d312c48745155836e30428a9c6af0d0d454622c876ca29f1abc375514da2822b128a5cf0b1b9207cc72651498b2a13f2044c2370f6a0fc4263872b061a108434c80889fb33f6422249bd80e626f27c0c3c307020d321c9c605072615aa003c45b0596001a2c4c50d0b11001e003817b00d211b275cc2b10edd36962fc81428b1307f42c48f810299359e75c814a9ab336946b39149055a0a4c6ac4da5a29636946e3829d1b45369614a82af1b49452e6a08d45052e351a8a4cd671aae0a6c6b64d6785620aac14c8eb293bb007400a807e93af275c01b803b1acd275e6a280391b79274e1668fe2939f0ea404349c3874615aa4d1c507029526660c1814a931f1bcc38081e382ca00240f147e1894604ba3cac5c51e66408236ac9d7136612cc36a89cf13ba1d9635787c08dab1b548a489c28dab26cc4eb88ab0e3e279465e89990c8e03dc25e847900ea0da48a587610eca1b543de87e113a61e544c747e1936622ac65e899913ae1c7c4f287e30fc244bc41489a30d4a31f28a5c9b313ae10a44e988290d5e27728a4c9d71f5227726d3c6af09a1356e02d872a9a9345246ad8d49052a369a6adc2ab0526356a8a4cdc91ade0a6475a514799ae0e0c77a51458052006c0525143804e00640525141803e009405e50558c8641525f0d0a902ee14ec5f0513f83b6074c02f817c97ab1a9c5ea50f3827243cc7e4513d8082056289dc98d0a8e2a9a141c61d050544e6280852f19c144de28286cb226b0d34899c7390dd927d603b8409001927ae4fa86af0dd627aa754d1331b4a3acc14f8ea8a26744cc6e3828d1d9544ce14582931b6d44c63568828a25f12cc4fc512d822240140974f5b87ee0fec1b980b89ac7015c10a8164810b017c0d78084816b02d420f4d43885610bc31e4ab196120be24fcc11111fa0f2c5588ac493e30e0c1a649ed9aba358c1568d4293d727b425989eb13e227be41486af117127ae4fc847b0c4e22e435786870f82133c4f589ef08020d24871807506d23d6a895c021004e02e2585cb0b05f102662508098887311c421c4763897a1d8a1f4c64707d10e36238838ca033193c80c46ef88061bba387d1090e1d44a606f90a0937b01d44de435b961a0d6c7c3512780ea270a892c431085e0a12891cf55046e444a815c42d205540c62e29030a2433c2472581ef1d0d42c62fd90b0964f0c54593511f87720fea88ec561075540c61dc90309db73b3476d81f51c79446e26083b9081e2d4451a85950b2232d2819c3b92065446612f8974a22f0f641e983f6a22b1ce43bc51138772102c7f3502389822d4465ac4fd1eba32d270bc64f204525a66758dd1030a385a21dc9690875444628f8fc293130bb41778988980b14340a3404d809a3012887c7330de544360258f84a217062c6b949679c62259a884c13d0615441e025908a87130da42018388a20b01940bd51038a3e147422050078c52401a880c4e90b39112e175844a969f2d3c2d2896aa1ff13d42ce46fd89561bf287ec6030d7143ee02d802ea07711cc81d50f98452079a87bc033029543d61ea8fbe9ea312347a850f389ca00ba1adc35b088d43c6258841b099543be289814ca1db019405c50eba1a617147f4c415091a123c1fb84670d3533be2018cee92d712ac4b5444b8a8e112a5c0cf8d1fd1272e5c0854713954176258840d20ba18fa874c40d0995439e0e6856aa1cb1aa437550e3869211cc2548436a1bf07a47f950c78902104426443619eee437c1b04ad1880a0f1a191c47d06451d2e863874b15a14386240836b08220eb2318c3430c61437e28f82069ff301241d64a77896611f453b8ff8a05b10441b58481205a1c3286ec51f0a2a0eaa86dc64f0eb1436604d80faa1af1aa43ac50d58b921832869c6a90f81434635487be8dfb) (ReplayFast.packedGroup 6 0x116c62f47c38f9e1f1c19d87c30c3e2c0c25987cd07963cf43ea847301ce1f5c32186a716921f4416d8a0c8f97202c1a488088f9301d44804759886a35aa30fc33b108e21fc016cb03022e12cc0168ac486770cec43f833b0c3e1f4a3a3c6a710e51b3e12f80a486771b3c19d87590faa1f3c8a787cb0682006c27b84e5004628ec58187c901021f3431a834900ea189c67346cf86761d6401480230c3e1b3c12c80bd14591b3e5488cbd02221314180842d1af612dc23d833306720b6c3528885110620cc43b83290d9d1c5e7218e2503ee362230fc75902221314180842d09660e1e38f8d7a86771d64180842d067612fc25987d10e3e295a19dc7d10eb200a401183871bb228b419d80ab14b60cca19dc75914be25b42358cbd0e2e1a8456c861f05f60cea38bc4e509da159452f8cf712da0c0401684f7197a0a241a0801b00461a9403f8717084a285c3a389cb1e2a3af41818ef6939703c44e54a5f997a297c17d87590d620cda52fc3871bb21d6435880ab0052008c516833b14b7095405e4a5188fe2af251dc34100360d0c0118481147610745284a57822235ea52ace4d1d1207bc7854a5180fe0eb2520c62710a528f6604905b095d1d6642d83010eb2215c25984bf003610b401191011af528ee1a0834314751d663ac88569477120420e911c8eb31aa400d8029004644043e38fcd08b2116c3ac80bd025d00c601880ff0fc128e611c80bc906b32f441a4a259d5228946d08290944b3aa41518290943705ec1224a1981ee404463e4a1786820d1425c83e2941f0d246744a0d8d5e0cda2dbc1c9227916d6133816b04d513662da84d90b6d282e2cb906a941308cc7d84a018e661c024fbc2a713ed27fe0e2908a9197080461148c989661d9245dc2070bc21e0a45ac45b1f99200e6538801819231723a0c09321761caa1f5c36906920edc1c4874107d5114e1b4845307111fbe039807513011fb635390488fd71a9c36747e998e6062c6bc47ad8f5a35740868c648f5b04240838cb88e430ca4323872118f91d563d687af00fd1cbe3979195142d1cbe3aa88c88e431c8439747618d5243aa3aaca091172294452d80f7100620040a2871f14be0c3c8978a248e5f03dc136872e8cdf08dc133461f846e28b22e7cff5177d0b9645c82e50b9e1c7c3ab8145197a187c51e8a0d0fde1fb451f80f7225e286c1878a008c3f173c7d48a57197a1c7c0a284ad0afe29543fc87fb20fe0b9c897847b14421c6c50245cf9f52231225dc4151b4d0b9651c87e90fd6051445d871f197a44bc51d8a0b143203dc18789fe828b051417291910d4a187c1f4c4b30eda0e1e22d8f3a828b295430f86a50d0e28e430f86a5028a231c45c91a913d6453c51e82e514ba10241c3845b18be288c33784b3197a1f0450a83e914810b9645c85cf05ca187c38f86a50d0e283c69c84bb0b8e27ac05f861f028a22fc20380a900ea348462d841b1fc912ee5078d391196173c30f871f0d4a425446488bf116a12ec1b4864501ee11dc30f86a51052453c46088bd0852189c3b0875521c5283e50785ce9a73187c38f86a50b9e1a1c45d4a0f8b8a39422e7ce170c3d0e1e2e7861e85cb187c38f88c5234a187c35282610f6e20a4343914f1196197432c82e51e86425469c8a171422282c5068387141d3d0e8d2861f0e3e1a942f984cf1e8640f2465c8cb0c3d394630f86a51a733fa48694387895a0e1a68acd15041e08647284d159a72083468a4add95ba2c3281ed03d118d0e1e238834908060da41c35189874e109a30fc61f231146a612c833aa34f01d465c519789d6194414382d493e300d44f849758d4a0cda30fc8b9149a469c13089750d4a46a4461871d143e1edc4f584c3140625b465e8461142642a430f9196a353237c46151a7917246960a286a506750dee31680eb1f660b7c1bd51a393da32124baca4d028a22e412c8974a34337c468c82211c3d467e1a486ee9bf7057c6fd519782be465a8cec43108561274562519b807e03ca095c12d025611ac251869ca33305dc7cc817509da004c1da519784da37ee1938dfaa31f104c7f3518b89d615a20a2c14523160bea896c111225a46360228126828b05148c748cb8e3e231a0a2c8b9231a05144f588cb232b32f44645193a29e168a465c6a71196296470bc71f1189232e35389fd197a232a0a2d18f028a32f435288c9117e1a9c4628e1711953d0e2478f42916f10048c34145a31a22e48c78cbd01520f94104918b0f6e1a9405f814523223d0c24788c9116622dc4628073062e1efc0438c5c828b1a940a2919191961a9c464518f997a231a8c6c6a52312193c34e84a30e5a230a8c5d18b05e622e28c5d18b0d4a20a4585518b9172293413088faa313293c52986a714a1461e25984cea30b20a405551838a2a17842ce51819eb602fa1cdc3d5073545fe28c900aa2fb08d46aa50c588da0b34862517b8a5a15343bb872904461b2a7fbc0491fee3fca7f0c6070d712f360c98bcc99e31ca43be8cf105ce153a5e6c52f0706142c5e686ca807300e47f050ed8bda09127c4c05d00fd2f3e0c3852f00ae2f3a76ec39d0101321e0db8c86986f14bc3694b1b808230da58cc3cf0b452c5e88a85508c670ddc040429d886a00e406d8617053a18ca587c6b31f992c1e11990ec8e7f1cfc0a44ae988fe021a571c03d0101)) (q (ReplayFast.packedGroup 6 0x143a487c8b1032a04a460f849d0936126424583310faa30cc610867f055a23ca45fc48b08aa17f481b48b1986210ac31c480b8c7230c20cac195183116ae21a8ac284e718b43148a48832b06546158199184207dc215812904e6307a0cacc2103ee04a460f842b032a303c0c082738f6e02ac45c4195984207dc0948c1f093a126c0dd87b7032e2f8c7f182c5184a0c4460e8293060627ea094c273181e04a40ca8c19027616ac5fa80cf14522f8a2d5c0c5019a2f8c61485a9807a017c0de8c38832b04a460c8195184207dc1398c0f02760b6c09f85a9040e1edc2d581da8b5304a460c8273181e04ec2d48be30b5728a40648bf48b5330ac0948c19184207dc16d813f085601bc0ed8a5707063f14613458987062d5a16ac5e70aee1762094c273181e04a461787bb117d04a62d38589025209cc60782d508ba12641ff832518560674487849d0936117c7cc872d0d4622ba2c4c12905aa16a42c488b117c6066c4cc89d1130e16ac4f0880b0c0630aa4ccc5a70936117c35148b1825216a42c485a705aa09cc607849b08be017c7a0853b1856067435189d113c2181c61483e70e562fd22c4c5a705aa09cc607849b08be30cc34d85891e8214ec615819d0cba27922c4cc211866169c24d845f0d36266422e848b08aa2f8c019819b0b12274461689e10bfe17e461484c90766101c4df45a984e6243c60741298252169c16a8273181e126422e88b1186616a41fb8f65121f06d445fc10d17c516a609488b118660b541398c0f117e30ac0ce852d0b52243c0da897e921f0674405c507133210ac48745a9917e30ac296819d0a0e26641398c0f085616b42d4880b036a243e5f1803313461ba43b4854b0a9a196c1bb838318623d2c613480b833a141c6108999139a181c2fe8c29141a30b40a386e90d8e1da4405854c917f0b541398c0f0a7606dc3018f4117c6066c75d48b185aa09cc60788b1117e14ec0db8f4117c6066c4bf85ad135922fe615865d209629ba458c6a50b4e09cc607849908ba122c22a83ff064a30ac3b6865d16dd04a661282d51842127424d84610d1a0c446198129117e0cac46c825f0bfa283445848bf8b4e126422e88cf0b5a243c48a860707ed0b561398c0f093a126c24c845d08c208d411983ff025e0c4416a8a5f121d0b561398c0f093a308416a825108c208cc097845d093208d41ff8a5f117e0c644a24669874e19a252fc273181e08d4617823317ea0f9c61482d504aa0964230849d025e22a40ce819b185642bc5f142d5984209cc6078c25093a126c1888461046604bc11a8c2f08be41a4217843105aa0a240b5889d125606743468c2b1866180c49242d5984a0b6c22f8461183a0b5418182b715b5296e1bb8383070a309c87a8c2894af26641398c0f19020314617880917e928ee6158fcb186128e60618bf493330a7c61045118a2e350a27fc0cf17c5134e0698c2884eb13fc2888d43186109ce21582730a2614346138fc5185909ce13986ed0dc2117c16d846102ba0b5c13a8183085626640a3803b184e3f145068c2084e7117c16d846102ba0b5c13a8c250576060c21582730dba1b7c51c8fb502ce30ac2698999007600cc6138b4117c528e60c1842b000201544cc89a317c6144c6158b41184d136e02b822b02c109d61469125183909ce6108c250576117c16d846102ba0b5c0c1849d093610bc218829f06220a2460e830304e609d400584da945300f42168431012643ea512ca0d181a07d45ff4a0d83fa07c4616487d830a20ce2988c67103b443c2d9481b90fa3cb240bc42b210900a60118029017120365b986a716e11f2e1a48bca8f271e4c3e58bc11a8a0a9c6b64291901a0a447544813956610245534811803e009405c480da2be28923e5c79317820a7c1518d468f7706d4419465f8cbe2042342c62721c5197e0168343068a204c20a83f70b4e1d8440e84e509ae205c40d880d0c861a9c335888508e6189c25587bb0f7a154c385876b086e1a1432f85810a8a211c81687ca93ff0e0c676434f87060d3a4fbc09307e2019451c400788d6001a287c035226d0d9e01d8366853b143c14e49cf8a163e02347c5130d1d272e0cd89f6920315dc8c148df83a2273a01cc50f007122163538fea810b010404246198c3218ba04cc4990131220e02089fe90ff07fc6114877840a2bf2439cd9b0059211e646802c8ec7092445c44b58d4e1d8a0b9c2d102e510ee239843a86b712d41ad475388f628a20b8c17102e91a3e01d835087df1a3c3a983ee82df05bc16b4843897212dc7e143678a260d9c0a4483380be45f2405c4090b151a560248fc507be1a5480a480984722f0a3ebc50d1e59069e6dc8db10caa36da0c4c1890fae069c0d181a119111f5e0c48c831bde06946ff418983121f5c0c5818d197d1f5e0c48ca5032639da0c4c1890322063c65647d5898a129423081288fa714345df47d181fe42d23e7c24f1f5a058a06ec111009604e407084c50252116c07980dd096e13941a0902b201e11023e1c9291242189c493470f89c63d4a1c3c5d322e90cee10481771bf500b619d802d070e20fa30fc42d1af50e1e3e1833b005a210c2598111098a10b41c3402d8f86187c0168883197a317c419845b0c8a0b9c6ec88770e1e039c5c486a50d4e237c442470f8f8613dc1e5848f0e1d1f3635388628f8f) (ReplayFast.packedGroup 6 0x268445487d105261ab41414293921e261c4bd428393060c9c4cb428191ee094412d82a70daa0ab407087d105020a0c4c982e11b560a4c7534283854e0c5c14142ad91ee096c15388ad062e226a153cebf1b76267415382a51dce0d946b24283934a266c170826d1b563afc75382ab055a1e641418d70933b3afc6dd828d1d551f4607080ff025a1f448cb8fb09163097c12d88b0933345e444b497d921e25ec4be89878652261a487c90f06560c9c4ce490f93260cb44d348f784b6097c19888b0917f096c17d48b191520fa44ea42c389be13a416146b38d66133a441c40d0f6712c4267478b91a223e41938908864712bc3d983228e4b1a8c2f8869c8e0b0fc421046e58a0e067c79643218a320c822eac02d0bb223dc2ea46dd840e41440a246d3999232541848cb28ce719c4339874305851b463c990ab052118ee66a8cd70cfa33422d5ce4d043e384a288c9e50ad510c677484311d6913fe09d823c88630c24726431d863a3212217c2df056510b6179901c884b015c29782150da50c7618e8e0a87b71cd47094363844208a4707431d833e35e2181cb7905732ddc3538b74852f0bc439286f0852b15dc08042758a5a140c0d1865b0a9506560d78f40826f084465b412fa22a1532005c49d09360c442178431050e30740978c19001613fa094c42b08ba11541d883b307aa28c2005c12f183230840058bff016230b40fd8047027216dc5148c2b17ea04dc0948c1f034606540d78c0f0a5e085415c87ce832b04bc60c8c2b0346002c5ff908b147504a66168c2100162ffc21581c5110604a435e8c3117f2309c34185aa826f002c5ff828b026e071460f4167885610c4850412f80162ffc0ff812e826f002c5ff8295052e2fe48838c30825f002c5ff81371ef204bc5f1800b17fe04dc82d8bf9037e042c60f4137825e002c5ff8c31026e06540bf81ab037e070c6078c1f1856140c32d83db185614bc5f1805508ba115461383b10706153c3bb872902ce0b7c5544195801644345ff413797f204bc0838be2825f002c5ff8b01001607fc5ff4129808210ac21880f2801710ac21884250016466c5fc400b86c62fd400580c91831002e0058129183e10940e5836317ea00dc2888c2b032a097c0978c0f030e015c13a86e10dda0c747da412f832a094c0948c1f084a072c09b8c16801712742308363025e002c6188425032a04a460f863b181e10b41288924826f309401b85111856141c0ca81e90252307c15a82c5183a0a640a686df0dba04dc1818c20885b017c0e5842f085610b40bc463b86c62fd401b85111856061c297805704ea1b7c39486e4885b137c31d4363801630c4212842f08561c1431d40ed80864442005c19503d200dc2888c2b0a0e0ac40a686e90ed21b7c39484250252307c0058c2701da303c1b181cb0da10d8e2888c2b0a5e061c21280430dd21da436f8729085630646b18bf50e0a10b41b1470589ce28a2368c511185614bc0c386d117ea015c372c16504563092368c42500861444615805b010610b61bb80da81db10b42188425008604ec02f802f0136065206dc507030e22fa005c19503d200dc2888c2b0a0e0ac40a686e70e7a1b9436886df0e5210940948c1f085e10c421a803906ee021c0bf81b9181e03b400580db1f6a307415a82848a2310940ca81e90252307c21581d11682309c01d85130e0a2fe42888c3105620534373873d09a600e2382c9d1084914ae24e8a2e89a70ddc0434425884a30a40688be2884b109460c8129183e134c0e6878b17c600cc24e849b08be18142958325181e30940c282750dbe1ca4458826906621a741889071130514ae5fa80c317c5134e5f18c2b13c230ac5f18033033e09d437487690a0e14ac61484d318d630ba295cbe30066067c13a86e90ed2141c2128c19032a04a460f80c717ea080c61691390a9a303c29581b31411134e5f18a39084a30642f98c2b17c6067c3c5890f0f6910965f184d317c610940628bf4884b2f8c4cc89e118561c142f583770f160fc4212499997c6065c0628bf50f162664615890f0e0a27362f587b48e0b2f8c3828c2e921f06540f4890e9333065c0198275018a2fd437487690a0e31ac61789f7181e22fe297854c8f171e2c45f8be2921f0f041ea8367184d22fe0678c188e0b00cc0cb82750dc21c140ca81e91faa3092405c21722151e2e5f18129183e1e2c405890f02fe07340d98c2b181e14bc01982750dd21da428389e10a99202e245845506621db23c5c033117e30b428689991856067c13a86e90d8e1da43c585f10c0e30bc614852d19c11e2e4cc8c2b117e30b40ca81e90856122c22a8c33099217cc617878b0cfa202a4ccc48b08aa180c30284c8921f2f8c134890f033e06146158c0f064a28e2487c03304ea1b7c39488b1147109d60ca81e904ea3cb2458c209046e08cc6178d73181d0656458817f139a2664487819509161154506826a916322c4019803717c627445fc48b19332243c45881950252307c4fd8c2b14ae09ac13381cb036608245f18c0f0d961bb437089a3055a308252bc9cd133206542458455141b181c26549fb839a180c13549e58a320eb24f0c42b14b527462158431233527360ca890f1332126c22f86b90d6a17c43514999921e30cc4cc89cd101b20345b749cd8936117c34e4999891611543b6450f8706))) (q (q (ReplayFast.packedGroup 6 0x2abc78545dba18e14ce05f89fd1a65086e3e38fcc8433086405986e304350f6e1bb841e8437086c1ed83370672098417d43db96de2b9c1738950843708645b68c63197a0cdc45f833880b314cc02c81648433254c49184d51246176c74488d70496229c81488d71d123ba410c821304360f6a2edc92304c2097c46188a711da05040398dc91162335a1ebc5c707ad02ce31183e901650de666b825f04ba2b7a059c623197a0de45a280b309aa176a532c1e901490de631180b3168a0de24cfcfe519ad0de665e837906720de412f8261145a3e647268e13166229944cf8b1f142529965348a6506523ba25a2c623197a188c05984f10c4602cc3678b44976b356c66b4b4594d62c8c57383271dd11b3e088812b0e32049c19c804501261b3a58ac1e904d52c268a38f048823120420840b38c460fa405986228bb72c8c5738b730e422a7a1bccee91266176c53540b396da02cc2118efd174a10145da40b3816604441bc8cbd162a3ba42ed8b08962b24cc7744b0994d20ca45324933968a2c541938a7e816732f408887190256318c04d812701660ce419b80e10502096c02281ff22b605c46e48cd7030a384a311cc330c4624ca36ac0730da927f648f80a911a124ce4918fa9121720a461548d384ae0bda3e0c0c9019e34cc37b8cd68c4727f461986231f563f3423e8fbf1dea12cc26787c11266242c26a80bf1a66032474482610c0a021c7748f05228e0cac469462393fa30cc31182591d12035406480cf1dfa34cc66b805b012600f405d84131ff927f661989fd0ec212cc7e68459099e435c05f8d3301923a242f986a093fb30cc4ab8913126e2554256847b13fa23fc17386451d9a1c6c58449fda12a27f42e288d7127e02fc0548d329217242c488495185f23b32499c93d12a20d24499462d8c5a3c3a631c5a10ca23c2a62dc9310692253a61fc923187320a47d58c2b9f7e30ac77a4c33924a254c6178f0b0b4220a48538fab214a15b47824c2f90523eac7df8ef5155e429c617808718633a240678cd6955f24e45578349172a1614557834905c930be1408829214e3eac616c0870ad607fc52d46518ca22f4a526c501186d19463288a4c8c47188c7744c2ba0122472328c585174905be328816e9853370c1468eb096bf2ddc2c28b5e984f30fc19b4adf80ea01cc4d445db86560cb456f444b8bb6112a349c5ad080a02a43494c258d5e20a2610c0a9076d307e31c8f0e87b73c341ed8d32983b3914770821f1c1530660628cd4981f15d402a8531044630360b2910f0b61267e0ee8adf02be267a5ffc65b1d010d761ae8ed293c305b44f04bf9954e0f8a5fac53122b12f8e8b29168979f2c0c8974a9593422a525e5c5011ec10d3e282834e8917122c8ce47eb88e61faa003c461000d273e0c991388dcb00cc37242958bc60a52249c035139d0e6e024839a8133124c04c4bc3846e22524e9c9d321d902262f980889783064c8bd4bbf827646625d1c507179d2c6628e8b18926b08a47a346fd88ea1bf2315c0eb0c55192e328864a8c6318c41d9464b88ce192c7f8483387ce08bc41944038f2e28f21dbc3b7080519ce79990b0868b0d0c1a289348b9b19cc2e64ba19d9238cc1148d1e8807100c7eb475588561d525adc5f31df92d2621591031f792cc65a28a7f03ba294a57ecfbb0b390fae238840307d5243677b8dbf030e3822485c90b0692243257bcf51218d1d3e206863e8873169421c45678a32159a1dac36908061d3c7be4387870e038401683b4870f0e1c05b846b02591f8629a8ad702b51e2668c87891c3d0f5e350869f08d61f821e6c3cd07ae129256eca8d040d1d0e2e9802d0e85172e2e580be95b73a946fe82c11d7d0fb62d6840507da221256cc48f22a12b0e39486ca956706046df441188221342557d09d178d2aa68398422954f16448a4493587fe00b2434c087198d219e5d08867154e1ab45ad4867954e1a9449a886910ce2e8c65e912f15ee2cc43908aae954f0fa449a432389ce2bcc19149f9a21227e239fc73f0d1d1f7e09c813b15ca1e0c3ef4aa3850a3562546c04702b1297e09e81391ab1296e66b8dc9033e3c1252bce330442347a51dccc50326380a4cac2df132928e64c48f3893a3262455149a783d6392a38bc71713a207c44d349d193a236fa517c4e32315283665381f1192110962818655084927ee4fd8299151927ee6a881eb1a9d0aae0f881f70556352a4f2c45708b2150a10ece49043a344a4f0c97b0479274638b81ed1b31269e72181eb1cfd269684389a5219e3a224d2d05903da367a4d0c343068a0fdc016499da0a226744d081ed03f636324d0cd9d03ea36024ced05120be07f46f0499b838e3e4a4cbc8ff12260ca44ac4993932636a471981eb1ce5264e4c98e1d03ee360a4c9c1f103da36524c6cd751aee07b46bc4987930e37ac0f58df0930f07dc0f88de692f71724016904c8c47244c46b832b12b1085610a8dea84fb13e4325802f04fa188a1dacf45076904264bd81070212324a4bdcc63021a3532487c041035e3e12154c2a91d1d110656e844091ef06c47c948b180823e1244fc28106651f4614087b68dab01d444f41e583ca3d0233bcfab08410ab641480f285030a0412f825b11510a06140829381c2047437182838cee0c2a140c25f04b626340ff825b04be094447b88b10502) (ReplayFast.packedGroup 6 0xaf4699430d939e1de439c89f113890af611b85f307e22f0c186872b01fa25b20a3c2350356202469980c716b60992000ce4d0ae60f040f982bd19ae1eec70981870f76384c2978e4d03e615cc2808fd91a66162c3c087850e523dfc3bd87d7028e152c00080371f6a35bc170915b1d990af628083c117661b92008c14d0012014c15e8e130a6a17b478583c110fe3724726857303e60d9c0bf818519ae2ab46998057011a111437d80110ace3bd2008c03b00210d9e43f8dc91c9a07cc29a85ed06ce34cc78f86df0fa6052466b8ef5039e159e1d0856686cf17b411b83671dfa034466b81cf0fa209a21b3c23710fe372429a85ed07820f541f88ef50bb20d9c2708b3c857b053400485ed00a608d40db80a304c9053600480531e1a0af40a687c119ae173c78286c71c26064c2968cd707820f7c77a91470a0a04be09789f08d8f002415e814d035621da2e7c009057a232c0a6c2bd00a637240a68f050b9e384c1ec83df0c463bf477a873d06fe1df406d46238a0e0f041ec83df1dfa3bd401d86228b9f3c340a68f050a5a372428382bd0012014c1e08e4d07b20f7c77e8ef500760dfc1a687370e7a1d9c3be89350a9a34cc3638a5a829b37242e782bd1e1a002402983c10bf21c9c709917707b20f7c77e8ef501d2335c0e780d881d3144c01d818500aa0e0489a8bf281b30994556824480233e2c7bf8131067e144c3478011029a10cc06c80e9233635ba2e7c2bd0406002215ec0091e16173c0f482bd1c9a07cc84142bd8b9e07a47868f0b0012014c1e08cd70d963934023887f1e0a14043bf8a6905791dfe43f8f051f060f540d58efd1c261cee1c28bc08d97452c2e742bd99ae0af477a45cf9e1a3c2c00480530782173c7828bcb0f023e4439d86cb19ae07040208e4d063e426c69946cb8e763c3402983c117961e147c587810e5227c477a877f1c261b2c1168ee88eff00240d581ff1f051cee786805307822f2c3c28f7f0f023e4439480091b921b9466b8e4d063e34cc3638e13030e078a363c233036a016c39591130ded173e2e7887f0011173e7858f0d0012014c2e78cd7039e37242868571078239343638d331ee60c7a363c50d0dee0ddc1d08ef51ec200ec39d834c8b9f37242868f0d0012014c72686c71c2645dc02a81850a62173c0b246c78a1a0f041928d33063e1c043638f608013002458d473f8eee1de4394873902ca00041a645db86fe2e8a244c1e9120102461bf80910699002615f8489001230c40298f0b1e0a29542808e890782163c709818d0a5e0164726458f8082017c0d7807e8b1b07a47c24489801216dc618435180b6020a047c3a70bb501662b9820b207e263a004ce89155e3c2c7448dc903f21434618805307820f5477a803b00123c140cc87d70e7e1ba421986c70ed22e6c2c7854b0c4e307a004cdc900763c2c74481f9189a31442d48e1303021f5c1b3873f0dbe11c43948f911c9a081c10587b71f8e01640e88009011e3b3215fc3d900a50af68a389f101234454635408f8ae6142c36f86e70dd21ca47c8873d0d8e05847e3877f06a2163415f82bd011e0244255866d0911176e2f585da87b70f941ed4003826e000c79642cd859a11b258fc6e90ed231aa1d2c60523110e567c48083072a0e948624b1b9d122abe06a8efc94d305fc7c249c58f2e3bd24cfc1ab1f09242e0f48fda917f082c297854d0ed2263a405c80b221e2fd2444c1e90f2d1f06290820116351bfe0f48b008daf061c78f86df02911b0e0f4908c8c470dfc1a645db8a6a072436b44c983d216821bcc51f2015086e66b8dc914b6061428a8c871c2508660c38f0481670aec7da4053843212cc059821b0bb61efc0438cd706f2188c0298e890d861edc45f84c88d87065c0d081a51b923b344cd8f048993082418084c880a7014c2ff918680a7188c10484b30f7e021c66b83011e161f044448e13046608d46998f0d1c9a014c0468571026a079c37f87010d8e242c7c18fa51dea28f4787833f006a26f4361843501b2011c0798d6e9217372452d850d03e618148bf858b1dfa0f0c77a4889830a064c6e4887f1e091f063db8e4d03e637247c98f831e0a451c4e285851371188e129862286f3086410d84b30166176c3df808719ae0de44448e890f821edc52a88bf90ee2692444c4b30f7e021c66b82630eca1d040618d328f83065c0c581a51b92384c782853b0caf146c2b443798166086410d85db06f2188e74484b30f7e1f021bcc4b30f7e021c1bc45db8bb6168478588890c4609ac8b78e888c4744248978c2e8bb7188c2ed82090602080c72681e91e161dfc37d8f7f1f5607a40438cd703fe37243e9856b14b5176e2ed82651d120ce48b745db8bb6188e7448fab0f81176e1348fab185a0a0210dc219096602cc08b8c4f18a6176c10d825712a2195c45c8a55134a3eec29085a28a67105405d44c99e163a247268a550efe1bec7bf84c91b923f940238cd7014a03140498d3289931f4c4cf421b843612cc311865712a214cc45c84150992115c7f68a550b4614844d2465789661efc10d8829214e242a311c21b04c230e22edc2190166176c32b86228bb708642ed88bf12a3461419e48bf81660864311c21b187d176e0598219043612cc31185db01660864311821b12151f1e0e081c31611188e10d8fab04b620a47df8ef50b42)) (q (ReplayFast.packedGroup 6 0x18e41278a9d0e06392c7088f1f1a6105ae0d7816b0f8e1f4432e8b7b164a2df45758a5b065233220c5c209008e05fc4fb8ffd0126076405281e905f218e415a855c810b0004406882902fe12cc25f8007010a06b414e837d022218e40c5437d94f6177c2758a270cf61094866429d912a04444f4408580022034414804702fe3ddc25984bf000e0df47fe80851fca020404d801f1f1a18e41df8425053a3d64088818a853b001c00085df09d619ec14384a5053a04444fe437d901a12cc0ec87cf0a7a27dc08885df06fa062a2dec80d09661efc41484bf022e1e043098415005a1f5c55785c30b7a2c040d6823b008e04e404c8093196a05440524b0183b208e40b587d10f8e197479c4aaf822e05fc40684b3097e1f3c0d689e914f6177c513876d08b629f6096818a94f73d641be842493d312cc8a647d7822e011c2598081003e2b123e7c80d097e076429e89f70bbe1f447ac837d2192311c625867d16f51e0615c880c829b05343c0460f83a614f489f455d953a3c0c708852f0f9d10966228c1317ee109462542b98bd6461a137c24b135d05962ae85b8800f059400380010f820ae4740860f04dd1b263648e870c933f3423e863884df3a0c364826f1d0d183e7408e830c92254430783028c933a0c465860f8d923a1c292864920ed0ae60b2860f05723eac2b542b9800e1f040d88df10392329c307895102fe059474280010572303c70f460f82ca1f0454681c70fad05960b287c10c16183c54647718c723a1a307c1c706790596305860f00021f040b2841b081e00b428d81390b7220320b2c7c10c16001c0008165038e0bfa0b2c60b0a36183c7418e7313d210743b88569010e14ec6538df1031e05923b8c60f13d21074739860b0a363a0c0bf81c90362329c0b2ce851be214c409980551eee39f4285833f0ae2011c70f8c0f04460594376877109ba185452d8f4903d228f4052863501263a1c11f86591509296e353807516ad27a6305851b0272207640688570b71150e2988c0c800f00043e0800714b6150c4f44619808e028c7c2454386722db47a68a7b0a86021c30c4543835a07145b688471e9a29ec25c813906061db42a1852516aa2ddc03a881c94f7071c2b58f4d16d927a619e800700021f0452d89e916da028c1818a7b0a4e149451e874b1e063b2c32e90951e7129ee18189e916da3d34051885b22de12e409c88290eda11642a18b7716aa1a6c0d780750ce218d440e4a6988be126c34d4a5b800e1f0430589e98a36028c4f446239f1a01fa30cc9b105fe06822a1c45708b2150c810418b953a27f469840078316001c3e080010c16186402383390c4526167d580868c4701fc84d9013043a29b230cc1c5067a182c0e28b6d105216de3a586391e06188c765418b800e16dc3e040098ae220ca003c0070f82000400486190316333c3f4c18d1909062e0d2818b1c15186600087c1000e1fa4004c0470c3208fc10e8009130a056430540098c320024305821d047e29e44a88a6c801318640e3821d047e296c4a8800894b70cf453549c594fe29ec53e48cb97a22f545e94649a01e192434d4619808e024c05281e9019e32546698c850416093c38387030d82159e7c881e28013011c0ac800916ee146c5ba85671ede1864807869a8013146c30785610aae04e4004856716f62a945ac82ed234d159e067881c80130f3c31c88290011001e2b380070f810a766968d271a0634c468e867d05391fa602387e8903b334433e8cd4800f011c40e8339008e1fa4305817f17f6011c7e484df000e3cec492481d8fd2068640e8ccf03423b1240ec1a5034632e23f4c17f02b1159e3e080010ace1fa4305881c9003033c400481d867226c23f4ca8d0acf06c40d685670c16461c3ebc33d16d9159e0d8860b035a011c2b380a50126025c3e387d10cba2aa44a88b748acf06c40d6813903d205442b347d19972031468f421d843a08441078d2e8f8f333c0628d2a8acf182c19a87c71d8a3b247638ebf1c6615c41068fd50ace1e723e3c62310b639147808ee104221a3453685cd16f11f0636e80008f2b032c68c46518ca2370a1cac05f007a0e523c2c03d02fe426a3c0cc5d019a33323bfc77f18e606946e0477f8332065c66747798fd2065c0c08c848e13033469546cb807a3ff2363c0d51df1188e32e8b748bb3197476445cf83720cd22c5c3771ff9036e289803b069a445406d45678e661c22222c52d0a62382a1b3c0c91a5908061008e7e843714345d987d28403031c68c414d81a6031469440538a6220746b9401381863462008c0c51a1d002620f880d10ae1e52000c009029a000400887c10402148466b8c231e0a014c0bf819302ae384c009917c80a70024000801100a61f0466b83c107be21fc43b8ef51e0a06ac0df87c70a0a27c47098ecd0e6e1cf42978cf080230534004800100a63724008817f0436335c3dd8e13030e2c84782430d807a3e2210dcdc90aee179c037818514b6086c7098535064a3d5480d40118002053400480530022335c72687bb1c263724101830d1a662404782852f0c4644cc060430d8406179c11b866f04ca0afe0e58336802300440a3c0d11df9004615f8001829a00240298f0b00223c140008dc903fe051c5808cd6828f00046e481ff0782051c7098367061a3bf21b3ce4d07820f5477a850f0442) (ReplayFast.packedGroup 6 0x29aa138c007034307fc02382571f0906666e28d09046236ea0b4c05b017300fc03f408b86fa0c72042c001000e02e430481990412094c12b8259028a45148a19057010a1a2c84a90270bba195c2f5839f0572068402b803d1dba0294041802501160ddc1ff85bd0826140419f852f174637146c285710b621e3c3c686c11eea3e840b4861503ce09c4144c2891b4517ae84a82c302f517760a28233155a06864d785dd03420ae615c8e0c882737040f98e4487ff3bfc6e18ba31c190df62ee81a1830e064c63941998002001c1be819904c202e43049057028a17ac32b81a1212a05d41b1812b212a3d3c0a288cf0d3e123c2518671024e2cdc46a88dd0b0a0c1a0d0d057138a0d8c0ba8179197a150405483ff0826250c0d0894487ff107c1ff8f570cef1234250918d0149195e29f8d2c8bd7098482b8fdd197a3e643678227138906661be8007000229ac0cc85eb1e0e391c1148d2c8bd70004003837d033229ac1318363036a177c0a280c30a7f34240f98d128333203405c826320ae024c7ee80a502224254022803d033205f429f8fa30d35177e64a8cd3045231722eecdc1199e061470542278bba089c707821f1c91177671f8ee5044638121bec00704ba097c000880d14d60df41b1855b94d2130c84a86a108b242a21bec00704be00044068a6b04ba26bc04f80b906f9155631c852888db382c6bc819d1bf90df684a8f9921361ee41be8227845a089c6f5437d9dc238140c98cc883330be40eb40b98c0a06647838ef91b86391c2ba837d04c2097c12c90571822383411180b91a5a0f9c43e8f6919a102e612f905704b23c1c05c8fdd197a044436783111dc61a34499437d9c8e15d43028ef91892311c1be820904a6095c82b85551c1a156c69683e7106621f40c18cd11d8e00f4041839707520c344e9846c8ab708245568cd11dc6061402a868d0a85155612b904321b620321bec37d04c606dc2aa437d8c0a3be412e837d0aab38341118a6a86fb0c9429d8f411a5a031c66841998c0a0df42ad826104be09640a285b70d3e415c0a281990aaa27140bc836301261d047ee80a5231e0444022848d024d06668bf85bd07862eac0cc8ba68ab70df4270c69f10190df6302849f06fa15847f3855b0aaa138409d914304be094c535917306c70d8c7078deb0452343a270c9a10f22203412f8259028a415c05c89c502f2177415c437d86fa139c277914304ba15a21bec49f0c0a0df42ef825f04b2051405c85b707f613822efc605134238a424f85df04a605142db84e107ee119c35045df893e29ac2e184e107f60c9484a82fd147238cc76482231bf9170e77d8e430452088c69483251c110d8e2e18363044634ba2eec5c3044607cc6e245c39c9208bc68945bd9b7a07cc72045b79c8607cc6df437d893e1814406826104be09640a289c50b6e415c0bc82b901720fec1be84e1970a138205cd057093e123c395809301720fdc234912c8b6f05145a8853b0e820ae41be84e10b0a10245c844e196fe101c5ce437d9df608bc69442b99af207cc6f5408584b22032003c2b902ca021400080071d06138429a837d0db913863648e8086fb146c1be42b982ca0ae4309841b083a02147408e8300021b747bb8e7d10521dc432a867d09c21f2c5d844e18caa19f45cc42b9800e0ae40b244258a5e152a0b2c16509c10efe0c28ca68607387c10f8e7a82cb0ce4000800706060594042800700020efc740880d0b8a29ac4d78e1f084a34641128e7a884b20246ad8df10326329a1dfc5eb1cfe20342e280d1194e032c6ad8d1882cb001c000816506720c0e2e3880c82cb0ce40b241a18d4e251a0ccc6a7175105960428001000e0b640b286dd03323a1c0d080a31f2906862e281650dba3a0453583031ce619745b280a903423462181c1ad034246820ccce811d06195433e8bd682cb215c0cc816485b32034000419982721b720c0c199030206346e041999af2066470540858002021416c8303077e0ce40508859070e24921dfc4e10146028436e83bf12a23e121dfc76314d90b662128085000e000416c86dd09c20ce41df81391362092c42d8a6d0b9a149c29284af05fe16da2b1c0cd1a1e060468442d98dba13844a882d90abb174c33b918685b3011c5ba885b14da1d8c04d8aa105da04e42ae81ad05f2062c3278cbd01f60b6440885dc8abb38cc1068ebe89c30ce45b64425810a0c0c00043bf8a36056a181c33906050df67d58562853b1d8c126897e84df137c2708a350bbd085608889228417131457041d98eba04b2042c007000202140ec85c70672028c0a286eb049229aa0ecc08500020ce4375880c810b0ce400387c1010a082c2e3820f096643440b5861309664344043816b000220a40ec84b30b8a171c14e420f84de29aa105c5c50b8e011c10581af1ab6062c53584b30f7e20a4040805d0c7229f2105c8010343171401685c702721d040a885b88317062c689820b1a1d021619c80848317083c10a40858f82001c000880d09661efc042808702d60bfc0d0818a853b22548a081111589076617f81a10fa21f1c32e89b2831726d44d986a7136d05ae29a8656810b1f04000880d09661efc00388290b7a1e043098415010a062c0b581c50c722a746988639153a30620b5c80d09661efc41485bd0f02184c0c5820902fe05ac0ec8fe503d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f432e8cbd12b5008e00380af02b6082c29e806b08461304213836b1f8205e403480230276001c00088cb0c9e40648ae8d6107320e8c2aa420b815e05940b4815b0002082c12d81b70366051420983a50cba001c0008a81175a232c5ed8f4f0b0a2b045a3420b815e13840ad40af82ca01ac0038423084e0dac0b4815b04a208d41198aa9015e19da035c00702ca00040ad81690416157c3dd88cb00d6096c467406b8a7a20247e081790c9e01ac34e849f0afa2ce22afc1650002056c0b4820b09c2096c0da88ce89c3001c27080008ab33e6465e8b0689c3156c465420b84a208cc10543a59c663b1c0f98da886ab030c338420b86aa05120adc0070002232c0ad816502d2138453c820b074a096c0a284130a321ed411345198002096c0a2812b0a22072c2db865d12b50e960b2816904b6415c8a29143000205140038427074a157c2ac879119e63f74288c6710457030c32b420b94f2082c11389cd04551386211800111962a2c2e9848f09464634860415b800e00040b4816509c229e40ad820b04b605141cf87b90fad056e2708007000205a40b2815b04b6073c467415b800229e446582650ad6027c113853502b61f84007851906d62944115909b0a22116438e869d1022123c2518ac489c3001c00088cb02d205941288255028a450c8a289d50b9a0ae416c8413030e194216cc00104a205141cf82d9046e1b7216cc39f04aa1a8436e845908ce2ab4288420b84ca027c4ea822b2136022a0ccc255155a022c4ea4169800e2db2097ce091c86088c77d412984163cc2042c085234637f2042c085030a27b46d4408598e6060c65c4007800e05940948261014602847c281650002001c04e80a3028a04a41308259010a10641cf812f0dba42dc0b48830825f001c0518001028a19c4042841905b102160b2812904c2001c05080a31f0a001c0b28129025e13840518001028a028413090790ce202142f9880910f9021620986cf04b209841e08609081e0f5418680850cae27c41c187370e7a1d9c3c3877d033e370c6e281991b76161c2c1879c8efb260405489ba8b0f370c6c285730b0d138600380a30002051405081650252098409790790ce21814192887c825f05940948261000e02840518f8502ca04bc2f985ed025209840008007014605141cf841309c21bdc36e44e1828a022c3388385137d04be0b2812904c2001c05080a31f0a0594003812904c20004051814509c218241ea8087025d13861308605010e23521aac6dd073d0b66068839e825f0f04045812e8253000400380a3028a059427085f3025208d43dd826303560e7c338880d0b8a031c186865682531df4003816509c217cc50b85ed0002028c25c82d90272203426185bf0b8e098c0e083af02520d543c882151fed0b6600380a302ca138416c85c704c6171400081450bda104c2f98a6b1266072c6ad86570b6e02a432e8b649267000446ac0a3119f05143ebc39f0f9f0344338477d800e059427085f30bda000405181450efa1f3c0d587bb073e104c338838516a51f3e0b2877d04ae13842f982d90b8a29ac3e786c99c12390c10f8ede87ff0ffc36447cf96a6101c5b1477d89c2001c051816504c6171c16c45d98b9a2032270c0070146059427084190c12158443f8001028a02841cf80d10f9e426c36e44e18002001c051814507820594270860907aa1f5c0bf88cf035606cc0da86710aa3104c04286cf070627c439e877d0a9a154429685d8919f05943eb825708db089c535412f8ce2104c15c80850d9e14bc1c1812e84e311b41388ec5030637023ebc0070146059413184e10c12103c016809d01421f5c09d823303b2248a3ebc007010e028c27080a1135e3e1404545c3870e248a270c001000e028c0a281650c0a21fc27081cf04ae19c453580d10b85138600084e10a321f5c40648959b5206146fe487d873e031c32b47d79a6e1a82270c00702ca181400084b907c6127c27047d19b8a07cc72447cf82ca21fc0008007014619c40a247cb80ea26e2186c0650e5502162de8eee800f001c042830d0f8f098412f8f9c8f830ffc77686c9870a332a1ffc37f0702333a186c085000e07fc023899f010a001c0ff830d04ae0ffa2dbca571bf90ffe02380a5012629ac115c22b0b6d0c360428f9f000d02160008007010a0ffc12c825f04c2415c6aa825f028a17cc1cf825904c217b418687c10ee217143a086c913051f060a287b9807a029404986dc8f0310244df477193b23cfc4ed430d828a0ae4209808b030e00f41868d851b76029408d821f11ad0ffe000800707fe02123b1cd2b030e34221ffc3ff04ba05142f9839f04ae20342e287410dbb032c32b46cf8a02141c6e1441388263bfa364c2b90cae08840638c9487ff0ffc40685c71f822024018c03112451a3677b8dbf033e33321ffc5f3101a17142e385ed0d1a356c4d78a6b1caa0ffc0c38e090196343a346c5ed011626ba115c22b1a1e087c689422b845608946f5467198e633440f98c94851f17746d1828f1a89177614682a51aad16de6928e05044238fa1ffcd851af20884684427184e211b21cfc5b71df10df67808e45045234aa1b1ce3f1b7607cc77142718322061c6d44085810a001c0ff804704e209847c24271810a011c00381ff014a024c138431d83fe3e12138c00703fe09c413181ab06c6) (ReplayFast.packedGroup 6 0xce45b6813b000e06640ed85150bee26842ec419996da01a409d80070a4220720a1c55b101900c60cc8069200201a40cc81df00623d0429e8c17212a0902018c1df0062050c10e8a6a8063066403481b9035e06f40ef860f028600c4406419983be01a400381990416089c393855b0ee2232c2ff8877041d089e105819903be001c113814d10ee17dc10e834e848308744e242278416077c10e8a78844b137c127420f8d1a03440658c5c841706640ef80070416179c101826484172c84105824113a906660ef80690276001c0bf8013036e06cc112834505aa09742ff826114d6203416684c314d2177c5d0865d0332415c10785df075e162411342d5844a01a400981b3036e05fc0ef800714f22db412d85a10bbe0df45d0865d033108960348013036e077c00385770a7a179c16a8a7916da096c2ce85a10a3e3d541cc82cd07fe390c69482251dbd0b366958ccf018e3bda105c5e50299077e0ef8069041608d41a2813b000e080c1668257101a17ac57d859520ad0b365b681df80d2082c11a83450276096412a81df00be17ac46541df84160954128825903be001c2d0887707be0f641d789d50d1a1f045c7420b83be01a4003820b067221dc4d7902f06390b2e16582cc8417077c1048069000e050c42b8b6d101a082c30883d7002606bc0dc8423028a2cec4c9865d124d108e2cb85930276193433943bf8a4208142d1414380d2173c00940af82862cec1c180ae848321dc18e420f8a3e0124421820f0b45080684a880c83bf001c0ef85e10bf209020efc201000e077c034420180d2001c0db81bd040217dc0a6420184022db20a1c143194d080603481b704010e661ec8426869f0c744c1424f89d2168a0ccc3c107be0664113cef11a4e08a472041d39d0e269c6e34143992a07ac63940af9b7a050c73e4035806a0d3a034c00700d20e6412785c70b8a02bc0e985970b2a1d020e9c39900d2093c2e285c7015e001c2f2917310e616fc2bb8af8815f01a4003824f0bc2179c06c81810732171c0578983000e01a412785e7015e082c003824f01b201a42f085e703aa108c0e980ab044e17940a28717167602bc2bb85a307be03541df42278a3e14742ca82268847001c12780690bce0e642e380af101e0e64034824f000e165c2f288730b71093e5b6800700d2093c19c820321260f7c132890107b229e419b81cb183a1b241d783ff87fe2e3a1aace411a9e10d4725424f8732001c03485d30ba2108c19c8255046e0944480846d13aa093c1aa446d800e0ce412883d90b41108e2bb81390a4217521dfcdf11a32365c73f85db1cf90e8e77b8ccd07063baa1ccc8cb000e2034597806884d701047e4422794a23f920a1c1eb1c810366058800680d3001c0588069067211b411e806981b2050c034420f822a3eea06cc0d904aa2db40a1c0d904ae098423640d981b2050c11e80d913aa036410782590287089c4c140d981b201ac01e826b000e3e240c0806b182a42fc8578143074628a45fb80cd1869050e0a1856b075214da01fc03f0c4503661358007040603643b984e91b49036606c808a84d709ac035823d007a3e241cc83bf12da42e21dfc00704d606042fb83a30ac61e521ccc9c504960efa135c007041e17e42ff825904be022c113880f138a00f44d085b90d42165422c846720ae4374041420f84d60e64535820f077f37c470f82231d090e8e73f8ab31c1106060c08df116563a02035c06b0ef237c21ccc23d04d72db413589af000e17e4556808a86ab1d8c687426b86aa001c101826a86ab001c2fc83551a1e34246958187135d0d564d780070bf217fc127c0cb1219000e108824f0e0e1c0c7bf8f910005087610e8788863b1dfc6cb8ca7033e3a02100c1bb067905360a68201194d0b660d883a7008241e2160c22f0ae2150a15fcd2d03de344a144c501139e15cc7e8422b85ce2b22009c0131005082e40685c714d5004e400801283330e0c58b89f083171f4c43a89ce82f3140402b865d045e30da0b4c0d11df1059602e87a482b7237c7c48536815f062c8d0406b8ef20efc6cb4023830a335a00fc7bb212a305a003c165003e008c051800700d609940df833716d901ae0b280070046007c5b682550c31007e0b28023013a007c03580a3000e08d40958001028a09940db841303660e9432e80af119504ae5838cbd0e6902be095895a80d7007c0b290010002008c05181450ce2007c1e0800702ca01ac132817f036e06cc2a883d50fad01ae0008023003e028c0a28165046608aa00fc16500d6000401180a3028a02bc2098007003e09940b48a791196146415e839f057e1f3a057c0010046028c0b2806b000e007c0a28265039e144415e87d680d7001c00f8069844e29e200fc1650002001c0b4801f0332232c0958952803f000401180a3028a0594003816904aa15ac89190c3217e02744ea88cb0b9a007c11b865706aa42bc16c401f800205141b182b904aa1c3c7a790950d4201a42bf846b155a0b044b686710176061400f828880d3095432b86dd06aa42bc1cf402382ca008c0ff8047133e0594011806b037e01a40ff804710fe02940498007000229e42db8e550cba2f42035c023008e0c740b240698046011c0b281ff000e3e1412a8b6c80470594003816902b60004057820b0a7a008c12d81b70366051482b8413074a)) (q (ReplayFast.packedGroup 6 0x258424a834502fe01744b284bd0c8612ec352895709661d948a9914f0eda20a44a289310daa24ec237894f0df2316c214810308a512ee321805d014623cc49d9039129e30944ab449580ba11c612f8a90868b11c402e825f014623ec16d834511e2255408386af105225321a2ca9102fe0d1422888ec868b0c5c1a291530d5e261436a8cd6868b24dc4ac847b095a0d12238c05d04be019c48984518d5e0ce2187c26d062e3ad202ec30f0502017465e8b0b096e044409380a3098a3cec06e845b1692081a187c17f00ba0ace65e82fa80bb256c4ae895309660174179806705661a94414876d099e3eac4c2874b0c72270c48a830f00e62702187ccf919aa0c5c21342b392a60174179806705b60acc8988915115211f423d88ef0c52257c321871b095a24e43ab90e9125e112c4a042b380ce017417982b31296041c47742b39222238429b889a820f19b4228405d80ba240c02e8b0b020e019c89888290d4a245c4b187211561041e4aa805d8afe2c2c25b806712a644c441486a501ee2ac4230805d12320c3c4b2405d956203dc41486a5226211f432282db0ea618a43d087130e1624541368317061e0acc4b88eb301ce041c25686531966017449e44618f321afa228c3170df911361be8f04885f039c21742c7862e18b211dc329061e11343f6423195921a9c566411d8d0233ea05ad0631621019e08e830b094e094488480b508a2045c09380a30892037c04f849b0f3e32f416382c9058a1444562823b00ce3d8a08ec0b508a20b6c11886e3023a1c7c8848bef18be116c230912f179e12cc24a81271f9a1394276801b0cbe0374357856508e21f943f187e70fba1fac196857e846302d422880a3092a08c445684b3022e049c0738f3d05b622bc45588971142120c1d888a5114611f425d88a8892b12cc08b809f024e0cc4185824b81be0ab2118c0b50462092c4a788290d5e2572125c0b509663cf411880a3022e049c073896505b60ce4352896111e6415449d4231816a12cc08b8f3d024e114424a83390d4a1abc4af895b11b201cc16d824b09c2135c20080d791de11ec31484730fda2a6c3d3823101ad13864758639007e459c6584495816a12cc08b812701ce3cf422882db08660ce431c803f0d4a1254241807317c6236c1258cb0892b258c29b88f48907190c3538b88835312043ba40b58906045c22881a9221212541288b6b08920c2c24d84e120ea0b1c13c82c50592028c11d809f21361444033853d0f6202d445383390d6222ec49b89f5125914f618584e1094e045c13c8ac48a6f01cc07541a988a2229c5b582db11ae2554476895912ae11ec3538073049618a43f6847301d62a6c3d389490b4e16b411686f512a624fc0d485450a8e24b44bb90b91575146636d847282ef11ec3f6417582ee05d42758f6688e311c43c18bfd1f121e9403f45118476024c2538495005e144487984e51f7a081a288c23d0476172405d4483997a120a270c1170f3e241a241c45105f511ce321875285a7190c33586a70c4e0b4c81d4471982e2f82236c7ed065a2362233c4b718be432c4fc445181560bcc08b879f156d10d61428290884f44ec56744238b2e081a075c2ed01d50e36254838c87ff06d400f439583720e521f6c0431db901a63538068853f0a7c2ee429d83d20a721ebc50118d50c36119830c86f30f7c1bc43b58f6e098445c433b82fe0cea155c2ab13f50ec605483ec84fb13dc13e43a3930e26321ccc0b7005a3d12003c0071d110df6352800686a738d40868c96869f0ed43a441bb88e206ea1a2c6430e350cd620a918685ab11e403a84091f1d0b364ad895d0d4e257a030c0611ebd05f6255817c81d711ec25580ea858703dc23d810f0db6120a02ec7af06a6017404040eb81d63ecc228862a849f161449c405d80ba01847b142419e760174571423985ba2bb2113c4bd1431087649382ed11c5083e3ae8f3a84170cac4684201925639c447c41d38836211c2f189a0837712a48cf417d895a219a0a1c4b31e76116c265412b89663ee4265411b87fa0fec22b80ff891a132a06cc91f125616b446840af80ea271a034c4ab0c4e11cc2b740318a0e2c7c37240018002001e0348031015e08cc00380d901fe179c0a18007015e03fc2f380d9006201a4119806504ba203484a817d09be15042ff85e704660c3488b8fed0b4503fe5b680d98062001c05780690466019406c85e70bfe098412f8a091f32137c27485410b4618fc05f80bd01fe046a06cc069006202bc11980d910123e6484a88ca81b301a401880af04660194003825b119643dc0be9095012604aa057c0d9006202bc55640d9867201a401880af1012080400380af10ee01a4018833900ca410c18e89ae815f02bc034803100ca04ec0e980d90e56203442b85c5212a0b0c0be40d983a6036405780690062019409d800701260cd40dd82f30d2202ac39a817d0c2213ac27683d903c2077c01780ef2121077e00b80451545074e5b6806900620194057872b000e0cd4179817d0a821cd488b90a2837b185c7e941998f820e8a057c03100d204ec0038239015e06f40dc8335007a024c5b6861107b2203442b80a50b2e1732057c069006208e409d800706722db40cc81bb035a203442b86a10b9a1164233851f0a3a165c1d88145167602bc0e9865516ad066601880690472) (ReplayFast.packedGroup 6 0x120c21d82db0a8e0ccc3db83b504aa27ac1968835118901e607a828105361cbc11d80e712d61d6c7b582c711720b9403c84b314b2453c3b28a3f0f92290a11dc0f50966049c08888c501ea22e417284b3024e044403a828104760a6c1bb8145229e1abc7df8fe5141e22f2140c8c705ba0a0407a87ff0ffa1cbc088872d225e2854511837b140d0b7607a87fd00f229740a28a07118e04443968bcf142a1c8451142c781ea11e4172427381c20e645164079917203d425991310e3e1ab479e88b305020b94397814504e618e41638a2301d60bb403c8a67230a1eda07ac2dd143e1fd43fb81450e5e0b845098a4f08f6280c1bd8629200e0a0446187a101ea1c4c21742e1997a230a16ec2dd14a63ca446142dd949e190c3978a03149e05143a987a10aa63ecc140846711850a7e313905285370a0411dc23b226222e211dc23b13de296211dc23b13de231211dc47d0e5e05144f787f90ff62c3c8978cbd106a2884836823b14090a2e26b83d518110a06522828114961fcc3f88145117212cc1728a4906ee11dc460912f022232f450e8127142231f407380f705ce25e43de85470db2291c3db810f0d5e453c1da80ab07060d72140ca4511721c7c460427983f607bc7228e4b0cb638ca12fca5503da07ec735425b83221092123d14b048e378c0fa8d92848f07c40fe8e6a82ef05dc6ba82291a0905de11782231a0d04260fa8d0681e3042463481f50f59035e3cb844080cf2e3414f82a105163502014d12b0052172a02ec0d700ba019c0789025197a257206bc05d00ce03c484c9025197a0b3402e806701e2409465e895b00ce32f4078805d204a427c84c82dd050211ec06b895f11de236448a832b02ed035e14082ef00e6091c02e90990966427c8128cbd022e0c2c13c8ac509ae10044af80d711b103c6078806704a332f44aa417d971e10245d24129813e436207ecac7177a041c59f40f181e201744ba40f18536028c02e896f01e22e92033c05d01fa40942bf805d12ea03f40be81290e3e019c445888d17be44bc5a6872115a9019e02e80fd204a05f405184b3013e04a4088812701360b9c128824100ce3efc12d807519762ebc1a48bc684b719145c18b8b20722aaa128c6450966044409383450e3e028c02e902520c200b412d825f05c209445dc42e19032455a12fc86f22ad096e016889322ad04a60be834501fa1c7c02e902504b61a941758fcd105204a4853898508b6057c1718073025a3e64641425b81fa12cc0be8111024e039c04f83450e3e028c04d805d204a12fc12d825f00ce0c8c5d682e10c3e0c9c1968a33172610e45e24327902a455a191c88f1122455a12fc25b09660d1438f805d204a418412f8bdd0c8e0c8c5408251176d0c8e02e902501461c7c5ee8b330e422ad212dc4b30222049c073809f0146026c02e90250c8a0b9c5c4832700ce096c55f40679606135c19180ef00ce1082193c4b30222049c073864505ce11ec1a2871f01460174812906104be0c9c12d833b15720ec4531433b805a20848ab4327864e12b45a5871b15a50c9e016887122ad0b8625981110f3e049a12fc4b320c200b4884912e82fb05f402e80fd204a2572128c32d0d2505f602e80fd204a12fc0be86a5230e3f347d58829067a04a4853898508aa116422d839305c601cc2b68cbe82fb03f40be805d204a256a0bec2e101fa028c02e90250966094412f83cb14ee05f447786450e4218ac488425f80ba409407388ef04b711ec32287530f521b3412f825a85c303f402e902512b603f405184b320c2094402e9025213e0b8447388cd076223a2170c47b05ce11b2128c0fd04a21ab402e902512bd094602e8fab04a204a2159c62905c21c4212fc0f722c5096e02e889e84a305fc171807310d104a602e8281067903f612880fd04b6119c14d84b70222049c3cc809f01360d14262842b00ba25b4516833308b611a423582811bb204a42778845102a20ac41c826d0675096e4aa80fd84a2109c14d809f08ce026c1a284c508560174238896d145a0ccc22d846908d603f412d828103fe080c6ec8129177e01fc17790bf15e60acc76a825f064e1a0c4164427884e0a6e02e829a884f017488c8952868b017484f423184622b2a128c05d04a20a6a12fca3b1dad094602e833705ba07fc04f80a30502096c128825f0986122c31c805d16d60c9c1a28111145a25b40708bbf158a426c22d846908d6123c35180890eea15ac213881312d10d1631c81ff064e23b216ec05d0665037606e8ac905ba2c42193c2910f321e4a187c07b211d0bae54086a715050ace44a8cb88537309c199417785d61fb206ec2eb2179019e57881d880bb017412f830f152204442628067056602ac22884b7024e187c19380dd1102455a06ec1111522131405584b70c3e049c65e84610d220b6c8ab80dd15e605dc18b8eab1b760a6c7734177908a05dc4254327861e0acc05584b70222017412f8a91098a019c30f8127197a114419c915701ba081c2f184ff064e20bc41d832b10090c9e193884085670acc1874327864e0ca419c86af14fd0c3e1a2805d061e22b44ab84518d5e4612187c05d04be11441a2830f08a70bcc453430f80ba019c16d82fb01561a441878c2512aa256448988ff0d4e08ea187c4b70d5644c4230891311fe0c5c1be830e884705442114345868a))) (q (q (ReplayFast.packedGroup 6 0x1d5c0348b93125e2e544328b97106a1a241ad80e716520acc14d40698eae01d40758401081a089c230895d12be250403480d785da0a6a034c6430966017403c80d712962e2403480e706320f2c48a40d780ea11e407b857f0cd612cc02e847d0516035c073829b08e618a4225844f153222a42a285ad085a236207bc4b301ee0b9c14f894b0516039c14d8519021d118623c8075197a20d4344907f01ee0b9c07383d5021e1b143d586630c4a12bc3a5422788f2017403c888717b6256c5ee8bb706b620d41208369168e0c645f3822681d712cc265845b01d63cec4ad40eb896601d4265845b08da135c79d894b01d60a6a14fc2e7053e1184242446d9e76257207ecb6d01fa20d44a942b586fa3b3207ec29b12a60ad408880fd11fa0a0a07ecb6d00ba01e45e9831b06fa21e400d80fc88cf0df47264461a16624521aac00b06aa07b40f58c0686ab30d40f88c0284db1a24100421392e60d540f787591ddd06b61d784190d7103d60df81c7038a06b40f480ab0d220bcc3cb85090866118410981e9096e035c23f80f5215a416c20181e90f2e2bfc233826d168618a4890446796262bbc3148f0319aa0e0c77942139cde3aac7568cb31bf23abc01a821315861cda230c0ab0d2204e418a831b00362462228c04502462e1c7f9444180e6449a21ecec70cb63bfa21dc1f51c4110e621d84391d3910ee0f681fb1cc50b1e163843b03ea44845ff8e72887738ac70e865b1c4d10e60fa8e2688631ca42b3442f86fa3c2a00dc01b106d04a600d8128884f006c57841d980360762212c01b0c95108600d85cc876b006c5fc43b180362a9a1bdc01b0b710d7600d8a0a86b7006c89743458036259a1a1c01b13f10d0600d911a8677006c65a432d8036408a195c01b22ad0c9e00d8e3081f7006c07d411f8036047a191c01b146d0c4e00d8ce28613006c799430580361e4208ac01b02290bbe00d8f5c85d7006c18942e5803613f2017c01b005d0b8e5ed854717290b8663e86bb08790b760f69064858f3a741708e78856f139c87f419b98da35d40c78d82830707f40cd8cc10306322a0cdc19b030a3802153c2a71bae07c473142a783fa07d46c5429983da31b2147c1f51c450a3602e8f9c84ab461c406424f85d22652105c20b1255083e18d89b4840f26244d94173813a02840a0c01b041d0296489831511d9028e127895c80ff2a3c1cc403f814601e2014c029103e13e409c801909ce04f401087c522021cb417c803e80cf019c147402b840e267403c402989f204e4015801909ce04f4052802900fe20a4156863d1ab101fe0148141014a13e409c84e7027a0cc401fc637052100a602e8079014a04f4185825509ea04e4273837d007e00a414682990862368c0f98f97060d00a600d813d061613e427a813900560064013813b09ce0b1c03f880700520cc41538173105e0adc56d402986fa04ec2d58028807f017403c80a5027a0c2c12a837d027200fc4d2425586360c54424403f8272017403c899d09ce13d42d183d30b3a300409e830b014a13e42fa86ab024a19ec52f86d102461f7c40b80ab007d050602e807909ea04e4273899d2326167203fc13d0616017403c81390032008412a87d9028201fc0398c72858f04f4185805d00f204e409d8eab1c5e37e46d1821f058e050440382550fb10a6614680a500ba01e418a813d061604e4015801906120a9c6dd8331053200a41568d64851b029402e8079062a04e40158019027a38bc6c2828d053238cc6a7833108620ab41be42c7827204f454340a58536017400c8027014a453c411429b8036209c56388ef22ae1a2211dc3191c65026e04d807883a7137c56b40b7891e1d7a016cb2d1e0900a61be8ee88037006c581829a8037006c430805d005a0a6c27984e5108e00a42ce402d80360b74430401b803600b414d805d09e613942ce8847228900b600d829b0d5e00b200dc01b14822172016c29b066a00b2014c1d30dd5006e14d84f709ca18d4016801b058e00a420a89a1016e074c4238f0f1cda16642f3807903da3a8a05bc29b09ee139431a84f310a2017403c86af0b463c3c73681f51e5500a600d8029016e0b7442840b7853600b427984e50962211c206859d00ba1aca014c29b09ee139431a802d09e60d0c1718029108e3d7c05b871f0b3a08ec1018f291d0e3a3c7158305107d0b8e163801b053613dc272863509e621442cd805d0d5a386479542c780360a6c35282e310d60b1c14d42e3805a1d84175914f0e8e21b200dc29b09ee139431a802d003613cc1e082e305ca1d84175805d00f2168c2c28e691a2e3c240f6815704c23a7a175c7cd10b90b9642d805d07824512171c3c105c60b7442d42e3853600b43b084151342169c17182e50d5e21744298863109e22142d2868485cb0b8c016829b082a0f0427b84e50c6a0d042798f211e4a0f0c79585a300ba306a171cfa90537215c16e829b10f50b8632d8e9e853700b420784b91342285c14d85e306710b7602e9144805300b427b84fb068613943a78f5f0e8600a2163c88300590a861bf8cdc853700b41a08343146a179c88b425f84be295471681f51d410a067108df30442346a11dc65f10b601741248078828b3b446b882a11dcd03d60238f9506b641ba03cc14501ea1cbc45c82e505020a6c31384ab0476039c03c8643169e) (ReplayFast.packedGroup 6 0x36c20a1c143078a0cdc41483f30286017405583d30826106e2ae825c88271a8456c869e87e70ce435683d3828601a21e2c6ad00d10e367338f0703e2377a19ec10d19a10bee68b81f503fa36420a1c6af02860cda153c2a70825050e17d8c250156454c3578061028623248c38985067a0f1412c8605071a02fc45683d300ee151c63043c580ba0f141f9824d00ee151c65685f709da07e21f9c0ab11590f161e2807502390f1605585810bee0fcc03b89bd0f96189c1e243f380ba0fcc18d801a867b1abc61280ab130a461c0a182fb22a60cf41c6833887e7333c66b865519a90e362ff86d502390cf60a1915312610bee61286388527100c02e401b8846006c35783390036108c1c686af04c20bec19b4017804a005c532423b8b1a055400b8f36845707d46ba42258836269207cc0f903ea07c46e540f99b0e07f472940dd89c63cba00dc8ed084603e4149801b0222122c262838d00ba0fcc06e822b1562098419e85f5227e13a427582250cf62e1a115c38d05f6108c07c829300ba2a245828a97045608ec5654429904a2a5a06ec42307e600ac130838d00ba0bec1d280dd13150fce211805d01f20fcc124828d04c21a44058890b09c20b1c564438d997a108c476915311da108c35788e5105210a444c807711e2151c476806111ce10244758be3071910a647684230d220984357833c88472a7c08288e2883702c412f40f9997a096455883328037044401486ab12da1c6407c801b15890fce466810514c10fbe27d8f68879f054421141df808e077a171c2e313bd036627780d881eb03d402e40b3832202ca1e3c03b21dd0c4e09d83ce85930b2480642e7a2120c4a161c13d0c3a0b920f5c2e7058501660f7805883a3063445f400383d6000a0adc1d102b50d3e1198558837710141a481bb018a0d3c1e342d18eb61d341a484a915a1050e259806100ba1abc45a846c820b1a24081c0290655018620d814300c103de5068c6e81b313ac26f825713c1018606c86eb00c23d7c22b90f080c301842e4905c80c3024c20d810300c20ee425891811d6e44ac40885f10bc617a41e78a3501ee00fc44481d482070ee420d84811eaa0dac1f9859321720eca06cc3ef229e0b4406c80f704ae247c20d914f08f6439449584d71f5224843e1891b085212ac1b484b5020a040c2414297852e058a06cc0d907df453c49443d397ca237206cc2d10dd61abc87283d312561a94335864313fa03641f7891e87a71bac357833b9f52246a168c6eb0d5e249a14fcc5d03ea316207bc619229e106c01f82ff230e03dc2fe8583074903de8a780f7083600fc0a1857705fe045c878845b096212fc015829f0b2a16441e982d102de0cea2bbc03f21e21204043914f083616643eb914f007e43c42408599010e106c2bb8c73192a07ac1378ca68aef43c4240914f15bd09be2fe918681ef43c4240808708ae453c258841b21ca461c01f8263014203dc01587170bc6445c2fa826f0aee0c7214fc2fd1472264a137c9a9080e26b207bc29f02aa21dc13780f68b3f0dfc1c28c9903e231d22bbc0870b060bfc56f85768b3b33040fa8c92874b0e942ce8d8303fa38ea2cec1f103ea36ca2ccc92906322422005ca250016311c0f98c06823b18ec2cc811d1a01166633f868319f9165e2f484ce8b27444c2f48f4c8acf159c1fb4589882a046a2c3c457082a3e6a2c1c20713a115de63881f7194907e62c181f90aee31ba0fcc1f903f631ca2c1ccaf18f607dc668457d935210244d5457783fa329a2b7c4150bea461a07fc0ff07ed159e22b8f9a8ac7073c13444f38aea023487c43cf8126019401740eb879e03aa174c1c509e5081e174820680c32b8c02d806085530aa46a94511841624220bac2c502e909de72782770a21157e21990888aab13146fb45518732076229ecfbb0a3e03aa29bc02902e51466280852f0326153221dc51908763a340f68e52887707ec21d45199dc638fc0f78e7a8a233a2c6fa821f1c49055e02e80f5067903de07b81570a36183207bc52102ae03da284c37d189d0246282809089ff0f648c3445186561a220f4c1e908a104860f48120856f07a47f7412983d20ada03cc12900f1108e211807880bb017403c422583d2089227ec1e9200913ee0f49056880707a420144f983d22bf227bcadd00f113ce0f488b089db07a44cd44e583d228f2270c1e91f2912f60f488f6897707a448744af83d21dca14ac1e905290d761ae8078892b07a42da448583d2443223bc1e90e8111ce0f4859e88e307a458c446f83d22fc2236c1e9225911860f4866e889f07a45b4442d83d227ca1f4c1e922850f260f48b0c820307a4080436186c201e21adc1e9208d0bb60f48c0a85c307a47c942d383d2416a159c1e91fc90a7e0f48f82851707a47b8426783d23eba102c20500f1053e0a7807884cb07a47c341ff83fe01e2101c20300f1027e04f807882ab07a40aa415783d2055a131c1e904c509760f4826484a707a413342278b2601e20a8c25d00f1043e129807881ef166403c40eb83d2168a06bc15100f1028e2cb807880d303f403482cd0d4a0fa2034c0fd00ba01e403480a3110e2f6c4ad8bdd175a0d6c41a82e1168d028e02e806900f203ac4ae80a312be24e406b84ad00ba01e4169894b09ae100414d84730c520f243d040eb80ba1a248a1832a80d3)) (q (ReplayFast.packedGroup 6 0xe92002c0051e76019a002c0b704b200144068247021d0016234845b026a096412b85ff0b2a437400240b784ae096408781350a42203435a82fd14723b6a033c1a1026a138c26f810f04ae019c2f3851d0b2a13ec0bd801b03be13f41224067832604d4271806704b610d400d40678456043c12c825700ce181c1074067826a148c087825900ce02dc07c84490401019e00b806702461e7c10080f880cf006c7fd80668457043c12c825704aa064c1158a3904de0e92115c255053e17c409a806109ce137c0878257002e011c27e8a9504550a7e8c38255882a17cc0308135021e095c26f822b89f62fb450d420f848e0e9400d820f06f9069e6958d0f053e2f34693419384b2234a0aac0cb073d04fe09f83370326108a09ac25904ae28e417e822b0bfa17fc09a9187056904d6087825704b228e417e815506a608ac19e83d30bfe17f41048363026a0fa42108254826b17f41b185e7078201841ef880d135e1a2c1b88d831b6a36b409a85750a5a0cfc1bf85050b621e3c3bd8f8b1eea15241a586150abe069a1b8c18703e2067c6f4900119250d8e71e81f11b7108ae12b822b021d0d4e08782570bf208ae0aa83a4827f07f40f8813f054e067c64f4193832608aa1a7c37d1b7e181c6e4433d874a17fc7618daf03e238da11cc7d10719083e18d8239041d0016002904f16b900160438adf00090cde6be8dd7032631ea198cbdb04c22dea149c04b0859074e77f850f1ddd01b684c805d052601b40e941839f561102036d099105202ac209806d00ba106c2f9918680db426403681831e9a12c403082c30e3e0174414876d099e02ac4e1833683a70b0c0154183808e060a036c7b3081a139c7a684b100c20b0c84c871f00ba130c19c841310521db45e181d30156115422c845b046a0e4c043806d06620cde2b682a6866320a4055805d008e121419142938526011c190c0ab0b190bc6220811d823a0b8c07842c389fe03da15bc31b164d019e0338b8c855b39f46538e810a1e37c2155c087017e27f456f8c5c8533016c0174165893a059408a42958a0214bc02c4285850a31520b3c1670a550a160fd8c3a834f069c1428de50cba376a142c65b0cb2377212dc18f01be087e148801a8307099402e40f780ba0fa405680f70662060c19584c90bfe461c000817d0035078663c81f11939060e483805d09920adc00b80b108e2006c1438d5882fb0c6c4ab4101808a017400b82ac81ef00a408080b106720cac04240eb81ee07dc07541259ab2006a080c05d0162005c15b84c9003611c46ac8285197a021419c40eb853231ba056c21f066d02160c181e100960174042818306aa3004056851d024a403c5c382b6815b012c02e8085015a17ec38b85f50d5e060c28e829506aa300424884a303d203ac1e083df0b220b0c00d82ab1676045c0be80a51b8a36f44eb809081d71474075805c815b012c02e8085030613241ef81010af202b41aa8c0103d2113c6048952843f012c199418383060f144a981838096060c199418f8f26006a0c1c05d009602142fa8b3b0d5e060c0c7817d82fe2cec052831d165605f47b4418f80ba129c185844907961884797801b058a255c1d1831b1655060e3578183094e0c2c22483cb0c42114c797418380ba1aac35788a70d220bcc4ab8955014a18a44cb8ee682fb017c1d140ad87c21322042c02b0097012c0c1833100ba087c0c78363010a1aac0568a2d1e76116c234825b073e0bc427e817d007a3fe2178cf3b08d2044425c83b90c7e1a5c3ea425ba12604a40b940ad898202b41a99093025212e41dc80a1223e0fe434b845d06e607a419140ad84ba13040498fdd21722c1c03184fb06e6075c25c83b90c7e14d4244869900160c841f1408585e202b41b1825b0096060c198805d04ba17f407c839f13320cf404990b9160e0212056c25b031e012c0c1833100ba28b465e80ad05e20974556834f0bfa03e4042897c85e309841784363843e181c35883630c0e087c4a98a2d1e760af423586a286c7123c25181270206181c10f895284b7063c10f81832212129c2248b6b0796127c33c832b04b60a5c30386b0852f0fe41fd83710be2175a12dc0930d6217c43038f5a831f01740c1818f0d56087c14b418f8096060c12d82f10c0e01740c7805d06a70cf41cf418f831e11da19ec0cb02110bc610f86b0852f0a5c23b846c852f063c236425b843e17f4358421f8d5e0f120c7c0bf22e605ca025c7c7009604e41e2816382e6254a078ccf5199e07d464e404b81620a340d581c1038605fc198805d01e20b4c025818f02c607d41a9821f0b3a13f40618d10843f01740868ca1193a31fc151865b09fa0aec1788c590e461ca426d416382c63afc0868cc882c70b4c0b18dfd1d8a32e4719821f179a22247604163821a333c66a8c85192a140c32d82bb0a5e087c0b186f30ed2096a0c7c297031e066e19e8ec6831f01740cd818f021a33ea14bcecf021a337a0c7c05d033604340c78c9f043e322a0cdccc109fa030c691418f821a0a8c67a8c8b0cb60aec2978296830709641f980fc80db115c22d806c81f303e41b141099a1a14fc0fe8108810b0e9404281830846066c0c781f51af90e7e1cf848303ea07f46c444839cbe07c46e9446d945a254a211cc6d03ea31ea084c1091a190fce12c83c487a738e476281f110ee) (ReplayFast.packedGroup 6 0x3bbc289803d0dee056c1bb82411e16180c0078f090552405c01c42fb9d063bfc1928e0c85c3073c0b48cd105233b1c11582879b8630a415280291ad6037c14c42458dca052477f839b1ddd08be1ca8ec68453033477c41cf839e0d9c74141cf9a5a370c6238c4900de334401e82871c8e0c7c37d8f7f0d82073c77c8229045e091470685a920f60e5477f839d1d8e141c777819d00763cb2117c17f036a08ba122cc67030e42bc77f42298c0e0544217841d010d073e1438d2d1c8e0c7c3808733045215d40378cd107ce24d477f81cf000a16cc14885311c19073e0378cd1050e391c696831f0e021ccc49a8eff039e1bec7bf82bf007a370c6238c4904d2091429d8fe320f60e5c1d483a105963bbc0078ed9078d09162d38244850f01bc66882bf1a5a0854143817f036a3be470688330aea391a15fc04b04f610bc130806d00d10a1e0378cd11a5a370c09882ed042a098c77f817f036a3b1c283852d1c1a319c3768fa1057e005c27d8e4707da15d42798eef06020cfc01d84dd1ace18541438c28857f05fc6968e0d18ce1bb439c8ec71b860f041ea8eef00760d343478d6706ee10cc1528b811ad501be0378d2d0186334213dc04b130a10ba128c215049f012c057842e83bb0e845a0824f03b9090635284d106f908be6338e0c83fb461c21741f9834a065c77f82e11b85050e7bb8a3102861ec20eec7a3085d06862f385fd0d3505de6ea8efd03e239820b9c7811391057e15f8d1882ab011c2c6890b02aa06fc37f8ec5021a333a0aac90b016204fe77f8e8103de391208ec52f0e7e153203bc0850d71005600a802b0c0e00141cf8077021f034406580b71ab6042203bc015005617c4303839f004a027400283b9231e3d6c0688241016d0096015802509fa042400a860702a9009601580150c0e009200ec01d073d0056015801500ee091c1be82fb0cfe043c05b80d1073e1814153865517ad043e10a8263039e0e94153865d066101de03b88b700c213ec0828015005600147ee839f082a02d64fe810880ef041400a8061016a01dc19d837700ea0e7c159860703f102d60308015123901de00a810508120cea039ca7114de1a9c539402784f62c2a00ac02b014a012c123837d05f619fc01388810029009e01580730c0a00961cf803d003b034405b401580e600ac00286050bda012c052824706fa0bec33f801514ca05cc4ab4015821e0e7c015801d002a0094013809322aa2a5408483e714ea05dc117822903fa37b2039c02b054e00140258261048e02941be807305f6007400a8025004e024c04b86550cfe042454289e3015225845dd81a101062e6403b80b6814b00ac130804b00c20472039c02b0096091c13082a706fa01cc17d86550cfe278c09f9001014a07f40c381f11bd9029601e802b04c2278c0028a850096091c1be80a503ea07746be8b4d16d602d2052c02b04c2278c0028a85014a35d405ac02b0096091c0af825101690296015826113c60014542888b0096091c1be83ff1aea057c58e9081014904fe05b802b0096091c1be813f01860344084839f081e0c3209fc13f054d01ce015804b048e09841f48a65009200f429480b706f601cc3b842f1800a1c52171c3831cc90a6601e809305310b0e0708bc88523017c8aa426b84520c7c1f38a0109b1092e0e2826a8307139c27a859b041d050e22c90028203018400b40af84560214414810100ba3f3c1588143030602ac08e8061015d060e02e81011f9e02141488793008a092a0a1c0850c91047602e81430306261405b40af80ba091c0368f4d010e15ac08e82a705e202bc35382e285630214161410182020174201836302a5040608080f70052137c271833d010a12c402e81df099d0406042838d105212cc27182b10c7214a41b88061020204921c6c8290966133487a84ce86e3021441484cd0ad60d8e05580ac86a717fc2fe87a28697373463b433d876203da15bc2b715260c645524337907a0c6442f40a582820292150c2a119b63c441c18f1485430a8466c83851e250a861c082a08667021435a4327863608aa190ce2503ea39fa042c04b010a0cca141c337064d021602580850056011c02e8283022e03d42c6428380960214015828300ba011c09384b706410a0e02e8123090a02ac17980f501de0a0a16ec1ed193d0b1e06a8e8284f30b1c19b827905ba10f2193d121064e3a7a19bd12103f607b4734432783ea38aa042c0f70a6e02c404242f580ca3f72158cb9f024e037c56242a9855e0ac46e1429f80821b0a14dc57303a109be1b9811e84c7072c10a42598bda158a036c6ad00d9095e30181cd162909561548e74849f180c873422b80360a6a10ac263000a2c52107c1390055077e1ec84c88343109c2434193813a0c9a002c1a1000902be03980ae82f734b41e18d26826b011c27e410f871a08e40fa81fd1b1d001609a82591246043c65e84f10009043e0bd8607021e17f4068839e82f704d412c821504ae043c2fe817b04b204d40c980051f4e248a0c9c25704b2043c09a85fd016e3da401e80210b8505ee55680b6826b043c12c825700c213ec0828f69026a17f405b8073113904d612b810f00c213ec7b484b304b21efc8c385ff15be02de338842303fa07c464f406788b2115c83e4005800a04140334005816e00142fe810f04b2095c00d82f5049e)))) (q (q (q (ReplayFast.packedGroup 6 0x17144048e130be204766ad806a811f00ac0188069007200dc1be80c1023a0174044cf650c062ab4092808a806301a401c803706fa00ac04480c100ba023c08e8f650c062ab40928d791c1e38247058c85070a00c2092cf9914120c345a8849f1ffd04762ad8e12818308543558246811f0224015803706fa1a2c007808f018210043038605069e3c3466b844d0ae21f4c10d86df0dd20f043b3876900de0f6c28c40c1811e0224015803706fa1a2c00781250c06030408e857100a2150c1118d850ae2150c1118c950ae2150c11187d304361b7c3b3806f080a390a092cf0d19ae303c726411d811e0224034868b001e1cac1f280c100de1e3c3c686c11f42078c7218d851c8a062c64a40c19b8a3bec780818b19a501be2b8806e811f00e45564089805601a401c803706fa003c2e285f10bda17cc4048dc9048e113477e8e1303162ed2037c5310b5d01b609282c5031d00e601c8069800a00aa026c057058100e601c802a808314345d98c0480730544130803902fe00dc1be868b001e091c2f88fe10c0608e41cf82a70ae214042968041016e0e141eb87770ece16c42d783e702120c3415c873b045a38fa020c00f0ae205fc0da8d5b021220cc15c4039806e0df42e28039206200ac130815107d2005c12381091fc22a5401e839f018e02da01cc03902a200aa01cc5c507ca05fc01b837d0d16003c11c802b048e15c43038603073e0a9c29685af0f1e1dec1eb8377070a1b2c05b4037807212cc86886a9020a1d840368061001e24a448e8585095a0104744891f123606ec01b4039820a01b4493806d0ec2041401c891e808300140a882aa8073003c08286a90ec201b425990d11252018448e867d080a246c03a803908f61aa403682f121b6151447c838b1eda199201cc06d123624744fe83eb006f20a4490400f80823a0c1b38041005600e40078f07009a10bc2f787b500820f544fb8e0d01263a0c7718e47041a0fc41e0820f006e074c66882c3053100de01c800f1e0e0104741808f006d01360208e8306ce010410784510072003c78383f100823a0c0498bc9006d00e601c8041801e3c1c020804b085e461c03685f300d100d60df80348083003c7838e4700823834026821502fe01bc69680cb0186088477c8cd10be60bb401e826304a63bfc763852f1dc6030415d86f10e620cbc183813d04e62492037c04d001e3c1c15e84610be207f2026c0411c1a003c783806f19a2013477c80cb1a5a016c11b872b011205442f886f7082210ba044c0411c1a003c783806f19a2013477c80cb1a5a047477f852f03fe370c2838237011200f413481cb1d8e0a1c59a86e90ed2162c2a68efe823b08dc12c4089801e3c1c0bf818704d217b477f404d83fe370c0078f071c8e0224696804d010e0e9c1ce8eff0dae3bba026cdc302fe072c78f89911d8e1b7c76c82a5029235ac777839d0099022602d823707e21caa037c00f1e0e311c62480d101863be469685f3007e1ed438280891f5501060078f070f76334402089f700dd01060078f070f7605a4668400f801e3be4020815b01a23342020ce830d8e003e0078cd1030a033c741400f830a3a0c1b385a7001e047402e80410272024c09a8ffd222605045e4411d801e010409b8ffd030a003c0cd81c91dfe065c70681371d06391c108857502de0ddc1ce811c8337065c706813700b606147418e47042215d4007804102de0d443348377073a3bfc08eceef0a0a04740e883c10269065e2c7800e826f0614723800f00823a0c0b78d2d011a065c70681af20f20b641bb839d1dfe3bbc2828c6b0eee3e4425d8136832f34b47418e470aea05bc00785a702ba14c46b1823f1fb21bcc14e835b0ed2071477f8ec704ea138478441859c8e003c0cb800f008e056c66881c30356383411180c31a5a024c0ff8a6501060f040e9415b801e07040ad416f82de05fc0cb800e82df05fc741816f19a206940fc84f71dfd05be0078e8302de34b40bf858f010e38340c68eff074e08a20b7c00f02de33440bf81851d06065e12881fe830b05fc0d28a8d1dfd05be007817f0082426a0adc27b006b08540ff400f9b86073c007803502b6334402d817f188e31243348eff030e06741178e0c82b7067c0cb818505f503ee07082f4806b00d4015404388163ff201bc0cf19a100d601a803719a2003c0e78dc301f6017412286df1c8e10c4706830d008606cc0cd404384d23d9402140fb849e094c216842f00c2105423b40359b8600dc6688033001e073c09882090466383472385311ae615d404986ed0dc209140418eef067e144c26e814b0c2a00a412780351db2085476381d718520a9428b8d6b008a3cbc1b28b9f01f605bc17340359b86082401b8cd1039e08cc7068d730dda1b8400782450106093c37987330ed2391c2ba85311dc600d4785879d1dfe073423740359dde0cfc39c86e1006604c4352804b04ae3bfc28389a303a60e0c01a84a909ba153c320862a81070f5402484fc806f073c01b82908087105421740379b86073c8ad8d6b006e0afc131800f00860ddc1d38eff0a0e14b440d404383961bda007c1cf1b863be40b48cd100b60b843c28039057e456c0e5800f04c635ac77f80370a0e14b47bd86e90ed215341bb837f0106010c7774039858e3be2007cdc322b635ac01b82bf04c6311c62488df03ba) (ReplayFast.packedGroup 6 0x1e406b82ef09420c4203cc067082a01e41b584810d7a0eaa03cc04b015e01cc033841500c2021c03c800d0a8e27d45b0400d8096105403080f50afa003203cc41501ea32b463080cd19d501ce20a876100220014039816700c212fc02390df03fd01ce24f867907f20a5c8204011802210542c485f1099d00460338003082a18342e487610022012c0958511087500460338003082a18342e48061002241847bb80af0ec210540958087004d0046830804b00c23ddc057801b00ce000c20a860d0b920f3c2e087610256144426b80270c7206541258b8104aa023c00840678096105409c876100c212fc28d906100e6019c0408499093e12841de83bb0146155c0e481c305ca011c86f84d7025618e418880791f1a02141008a9d120901e60e180788147146c2b4816b0a720ff203cc04b0a3604e43b08415038e07240a6801b0c72023c136842500f20b5a040c41507f60fe42f4904080cf10542cb841500ce024c26b8105102246042508ac480e706c406e4067800a17240238159036208f2001c56f0005009e02585110541000e20a91870bc617f4013870d082a01841bc800301520efc2bd85668007009c2f185fd082a081403980930102161c1fb848d093e128404f810509ae028c093800300ce0d747c680858c7209f2033c9e500ce0bd2001c04b01461054013870d09ae041404f85e30bfa0814040807301260de4001835d211202144f282fd00ca096c0b8400380961c3427580c103b6441451c80f50f0631c46528cc31976324c2898002814710542f1858701fd02160ea816d05e90206025813b15ca1e0c3ed4073882a178c08d4027882a00f401385e300e6009c2f180810146018420a84d72059020601e8061012a13f44bb4027882a01843d18081004e40b404a82048103139c051810105322bdc04a407381023ff41b983fc804f10543d18061205a03b404a82270406105430885c1007a1e8c030902d015e021c7fe8081145606e4082802105ca01cc013808480e7012c81a87610a2240d420a8761016a01cc7488d3b019a3c5a05ac281016a3452039c04b00e502d613b828106fe033469a409580c20aca005c04b0016128c250849d092201842aa8922803f22241ef8005003e002c02584a3094212742488555022e144407c401f801602541ef8139003e045c08e4095824a002c25180950a3e164418481a0812b02542e2804b0016049400284a3094212742488555017e222405a4095801602541ea8125000a128c250849d092215547ad8889021e0e7a092c3df111200aa08ec04b066d002e44483df002a0f74005843f024d002e1ef80150016148c30d863c80170f7c08e8167001504761e883dd00c2129402584c5124503de1be8b0881eb012c56f40a9815203ae1d780ae81bf0ee47f380ae81bb419c517853b0a360b92060c04b05f102e602582f91ce502be057804b1236012c4268450815f012c5a940ad80961ae400040ab9cfe329c1c08e7c81531c5c59d838501d60662052ce1b07063852048c04b1139023e0a282a3055e357a042c11705d5017602582f6809b248c025c085009a0ac402680f700ba012c09481628097013405680f700c2012c04e80a109720f2c26a859522120c2c19c844901be0b242f385f904c20bbc0ba8375005d0136026805d048e023c02e804d014a012c1be84a716d608c41a1817c811f013402e8247011e02bc025408fa212129c5b583cb06560b32044c03b01210136026828c80df0a14284404f987a314c0fd8c56809b013c18580ad05e60132027c0f50159013602e888904ce08ec05584b7009e111c06e826480970174036837d0096013404289a4809b0174025804d02a5012e025805d000201b6214831b062a2d0a034cf69155a00840ec405980b20b74657405983ea07ec648404d810a055a01ccef71cba07c46e8403787b200aa018c1050a6500460088d13019a390a008c04702fe00dc7048011019a00c201bc0370e123bda01bc00f0ae6140429781d100b23f641bb83c11a520d840bd40319a1e065462e4023860637c200fc037001e1a2c01c8023003e00c4355801321fa17c47f08215011e0854044804d19a63174666826b1929013610a819f0dca1ba43b4804d1a5e34a41c283d6809b01340638efa809b085437286df0ece15c429685b1015216ba018c0370001007e018802300d200e401b837d0d1600ac00f85f10d563f84060804d1a1e383c704826b1bd501362618c171e82193c26f84eb0a821c94247849b009a079416582cf043e1d5431a404d80be02e45748a2700d9007e1be801f1c2500c6037802b004600dc1be800f006201346998f05048e14bc8b88466809b00c40118069007200dc1be868b001e17c43558fe101820224297804d1a5e45c4724404d809a344c111898280df00dc1be802b006201bc2f8803706fa00c4037802300721a2c060805d1fc202240c3808f869e34246e2826b1b0902266958f011dee09ac722406f84323722018c023007200dc1be868b0c0618142f68f0d1a663bf4060826b1c99008e015803700d200c4047811d00720df4345800f018201740118d5b07ca02240ae8dc91e1a45840c3806f22b63c143c78d6f1efe3ae43b78f0f1fbe3522011c15d0116180c0118dc8823b05741be85c5023a17c42f68dc9030e1132047c03100d200e401b837d011e)) (q (ReplayFast.packedGroup 6 0x88c00f405f994e06047404025801a0f5420c80af012a17bc04c8217078217ec0078607003e0092029cca7190a333c64a850103de0a6a020c0af1eee107c04a809907ca15c42228041194e325410b8bf50e6607bc4c7404180a6202c1118e1e803f15c402a85430d160cca006c00d00e605340248093003e02c409c85270c1a01047bb8a31157611fc1d9863108d20dbc08980ef228203941a2861d12f5010603980b1001e0f04005802500823a046f88e7f0512387a020c0d31c123bdc14a8e42804b329c6428ccf052a325200fc00d002b0754018400d8be217f40068157001e00541bb809b001e03440554015801a055c01f801f001a01cc1af80250f460052012c073003e0d7c00680050be2135c0b98ccd025e1fba00fc04900e500561be81731df900360398151003e00340248f77202a3edc00a400d80e6054400f800d14623f1484b8024801b11fc1d98463061e279c039835906ae10ac0a8801f07d2299442181151e6a0c1429e8fa900e605441be800d0666091a006c88902a1002600282db00be00340208073011617c42fe800f013e055c00f81d714623ddc57a8377016611dc0048069018e34ba059cccd0157382477d8ef70a022f04721409f801a010404581510061026e6428ccf19a60f5c3bb84311929022e1be814719ad0106006837d00be0b6c30385ff0be6113466b8e13001e3c3402a815d02a2075c02083d70eee1ca40598ee880830ddc07b801f1eed0036020800c810f000c0be4069818e343c69585010e76344a004cc8519a633340048c5c808301a42fe800f00be181c03985f100c20b6c1bb8f7703ae055c07a8cd318e633340ca857108120102034c00300c2017c16d8005096604143df80af00d23ddc0eb819a80d3001405f805f00e62c2404a85ff0be6003c04c807500d101ae69583831a4d01a6667817918b9017e00285f90c0a17b402f800f000601a46428cd3199a15c44198c5d020a02fa034c60300d2158403a80ae80d31a1c07a405f8c060df466b860306fa18140a3405d818e344a01ec0d50f2900c602e803d00d6017c04f809b0062021c0348fa9009900c601e80ab00d6017402f809b013e00c430380050c0607fc04580b9199a032c62e80fb062502e60688dbf033e3bda055c091020a0572018c03100cb050c0c440318026083c30080b9019e333c05580cf020a00c404880650fd102e61078ca70156107407a40ab8282013202fc15707de004c09a802a80bb00f4030804d007e028404e8157001601a402e824d02b901766538e7d01a239fc20c860100be02ba01ec03d00ba00fc0ab818b194e034473f83d51cfa02b43ab80af0ad6017e1c18e8080bb00f4055806b001e05ec04f809b01da0444396805f032e017405c80cf197102ae09d8139217e022c0ad405f829e03842a8403d9ed2017c055811f007a046c138403d810e00f44ee8069009a1d5c1f78f6900be02ac556811f03fe060c0ba811b02d1060e74080c91a5505d60d181911be105a67628e73031a37f208fc11f010d01ae035816902ea004a0c0c3831cf905d60b488771ed2021c02f80ab0302047e1d383a913ba00f40348f9b009902ae4ee803d00d20242035c0ab02d221dc556831d208a01aa055caad023e02ac7e283df0092147c4218091085613140888fbc815705a4049811f01560f640ba809f030605040484175823e1322055c169023e02ac05783af0a2a05d20c4ce7f01a2329a0bac0ab015e0ebc0ba83ad06da15920bac48101f905a60ab8202815702ac0a1c0d5019e333208fc11f0bfa050c06a80d1155a329a0a1c11f0bfa17ec73f80cf155a333208fc5fd0bf6047c06a80c91a51047e3ca8e7e81af39fc740837f1cf902666698ef107063c0204acc851c0e0e0c705407b9cfa0a3c74b407982ea10ea039c3af033202ba033c48109a1018e1c180ae809701ec0574027899a02ba008c481015d000e001800d9f5202ba001c37700220034001802b012a05440434011882a135c20a806100223efc024836b0351004631c800d000600ac00883350be2180c87080af000a1d8420a809b020a3d6c013849f08910046006800300290036259813900061d8420a8061097e019c008804b00e607fc30681050b7602641fa8fdd21720bd4031870d028602bc0138117065a035c08d8189001901ce00290d48097004403081348023019c20a81390006018400880730c1a16ec03c804709f6299408f83bd07220cb47bb852509ca05a41414035809600d20d0c04b04ad067602582b68337012c1554197809628e20cac04b040d063e02581ac8317012c8b641878096082a0c2c04b043905f602589fc82f7012c5af417580961e2a0b8c04b101905be025849482db012c237416b809611820b4c04b1539059e025866082c7012c42c415d809626ba0adc04b0fb50566025885482af012c10a414f809609a20a4c04b04a50516025891c827b012c48f413780962d8a095c04b16cd04a60258b70824b012c591411d809620f208dc04b05fd043e02586b68203012c53540ff8096249a076c04b1249037602588f8819b012c49040c18096242205ac04b11a102a602589288147012c495408f80962dba042c04b16e502060258ae680f3019c001841500e618342dd8011027201e406b814f01020fe4137832c810300440338003082a01cc30685c10272) (ReplayFast.packedGroup 6 0x19c1ec801d04be17bc0324041801e37c40f78dea807711941e64005800a0192019c03301d500e602a80648067010401d40038006019200bc6e300d1004e00980170065005601c801501d50216305806480bb116c234805c81072dac034407d8cea0cca038c61300c901ae306806480d30494060811d08a1019e030806582c603b422880fc80c7125c0b2405980b2000202fc4e1005501761d580ae80af01f40574055883a02ba029c417015d0036006843a809310e409f4045803a2692020cc9b06fe0e1464c403b9cba395c1c08c9c800f0ebc057803b0082001c655404186fe0e14654403b875e02bc74c8cad07023a5201cc00100720ebc0578c9b03e20d2a00bc017000100d67938cfd07063c72019ce5d1e4607d477b40158002005401983811b9e07c472b403383c2000200ac59f0001004e000801301e200541c081f51cad008e1908e9a803f007404281250e42020200ec01f003a04a200fc1711e52013200ec0fd00360df418b8124802f326c0fa89ff1e31005667a83811e35004e1c2837f19ca07d464c400d830e0302004c0a5191d001e74983831d31000600480ad00260004003887f00e600ec29284e5002a0f0420b80af001a00748948032802b001c00984e50012011c00b80f3004500360038001002621fc01a8157035600240a48209003e003c00a803b02aa14940bf809500e20e0c526865b1de500260008013000e21fc0398157035605fc01a800d0012107465c8ec100c63b1201dcfcf0025007600f800f003a0004009800710fe055c0d5817f006a332c6698cb9199e3354632850b088a196c3cd91150a9500ce00f800f003a0004009800710fe055c0d5817f006a332c6698cb9190a333c66a8cb3067e142c22285710266196c0de40238002001c009887f00e6007402384fd14ca025c55484b3027213ec08a8126803f0004003801310fe00ea00ec0070002004c43f80730be6007429083d908e500760008007002621fc03985f30292082415e8157035605fc01a800f034e007464a8cb9190a333c2b9808d00ae2f643768fa103ce0c04369828b19aa196c526401d8002004c003887f00e6055c0d582bd0be60524104800f0186069a00acec51d822f346fe4013800e00040098015046a007403985f30291007611a85ed036e097200ac0150002004c2f6805f016e05ac01140158002004c00380730be6077c00380730002005400780b7054e0ae45e685bc8027001c0008013003e012400e8cd31de20104289803302ae0524264817f039a06dc10483c107b23b247078efb00aa0e04029834c8083001c00f803b809201a200ec01f0092004c003801d00d2001c665803b0a262fac5f480490002055c264817f039a06dc1f08cb9190a12bc2bc81e918ca0a940a586df0e52038c664401d803e0124009800700020104039801d02ae05240e681b7041213241e0810b00c9007600f8007008201cc28a8049003a03446218c411a5235a4049804514ca0f8409184f8803b029c00e4041803e0f6402484c8803f004c0038001001e02dc11c81f31c82007c72680410526008c104815702fe0cfc00781f30a1a15c40988233057201545e6853117e60a9c37681a10dc213741d28615139618bc7254041801e07cc0008007016e007c7268e4100e6390c30183c300ba0c940a482b9041203a200fc6a506fa007c0358067015d007e1be86a500ea02bc20b801f0045004e6e280071b7a004c041800118e601041cf816d039a04341d240418082003c24980c70e6e3424394832502ae052415c817f041235ca020c6050c0636fc12380c706fa01046844083800e36f4009800f0a163614639800100e60a9c20083830a5a055c0578bc102fe35e41eb87771f221d9c041841d069d020e2ba814902de0824119857f0b62042407c832909e5004e0038c730092004c034c1df00e5004e06880131b7d01967618ec11d9203a46fe405f8a2a0482029c7370e7a1ca4373816105be052a024c007000217fc2fc8072801b05fc0d581bf03860034029401d81a2030c6944007911201241ea800700390126444804880a7002415a4049809213f400380b70047030c084400780020f7c00384c90bfe17e434a40079f8a0de41ef800106de0dac1c784c9000a17f41a9872b06fa34cc77e80c719ad0006000802307be1324032800100460de41ef80068047008c032404181260184001810509f602ea011c00107b2004c034805f015e001c0ef800080270f642fb84c8800f17ec20e80068003004c020802b004612f4029805f015e019409a8417031e0002029c0650106004a020c02b004612f403280690106057c0628052804700ac00780410026033c485802b026a0f040328083004601a415640418082329a035ce410702390a034c07300d2033c03583d900a501ae264805280d301a40308003020a13ec5f6801280d30df403980cf19ae17ec029c00f008307bc64a4025883202ba00fc4fb09fa12cc022868900ea2fb486380ae800f0df40038cd7134a031409a8d32802b08241498149002a007c001841d020a021c23b80af00d6317200fc209052605242ff837d048d005620c806101ee02ba006c00d0c0e005400685ef0c0e007c0018013020a45aa00fc01f004a007c00686070bf6003c2f7804106ee033c029401f801a181c2fd800f0bde329c6f88e851c3e))) (q (q (ReplayFast.packedGroup 5 0x34246e480bd0082037a004c00702ae00240e581c1001a012c01480a1013a00bc1918061032618e2006c001000e019c00e81570012070400a800d002500560bb8043073d004e25c800b00ce101c032801900a604da004c00700ce007400581570036000407580150066004c0d5803b0086002467f82230201001e01a800b0036000400f8007064e035a003c0010016006c00f8007004200d4033802b00d601c40118333004a356c0418319007900ae005801b0002007c003829f003e00d40058067003600041e0804518020d5459d8717006e00ac18c801900d22e1a015ce7d0062365c742817f0111007e0338159006a002c00d8001003e0c9c039401f80ce013400f80470002002c00d805d0259007e0238067049a0574025809d00ae0924080802b0176013c65e8387003e08aa027c3990972002c000810300fe013c028805f00b1014624f8062808f00040158047049a019c0ae8137080e0324694805103ee06bc685405180ce09240808001003a34fc69481fb1a7a00dc121404780b60284319402b8492019c01080a10202162c02a4021800212e4005805100ce007406f80370449006e01f8021008e006c485802a808f019c48580448043019c00e8021008e21fc123803e8003000401f406980fa01a200fc301003d0196180806c8017002c0324063823201a2030c25b00c9017e06c806480b30ed40324055a0660192029c065068201a2028ca3500c9013e13f806880931aa403240478c060192021c5fd00c901062f880648077179c03240378bc60192012c5c700c900862fc8064803717d40324019822e01a2006c021003218ca000c3d90036067400780010142011c0068209006e242c024805f02a612ec174850102fe010413c8c3700ca014431980248037019c08b801b007600340b38117003600741ec804700860f34199804e808700741ec8047066601ba01dc45f0075006e00e80010142011c1ec800d0cea010c12f80250bde404c31940018142011c1ec820f001a09cc032800100360c6c0544047800a003201ac5370151003600681490bfe0184303801d048e00340a48061003a002c01286050c0e17fc37f8001006a07d472d82e31945003601b800d008e00da006c6c3001a000402c805507aa07b40fd806500a6396202ac3d5001a016403d806500a70184012801d0706097c300804880870074087825e801b0f6401b835b00aa0214006802500a601da006c0a107b2083c02a8043013a076401b835b010a0f5425c84d3038a021c093811700d2003403c864f079202a4031844705060c6426382131291021e01b82d307b209e40338954808702840218d5a80ab) (ReplayFast.packedGroup 3 0x2af40738625045607ac22580dd1afe0242006c00d0ea21d1401c8369020a028c16a804910520332006c7510e8a1dac01c8369020a002423c807505aa0e24066834708fa2af431280ff030a407a004c0090d4a00742598027020a11e4414800b8002051406684a906920b445f1843680130074003c105000604f2000c03f000e0014003815700360004033800b003a002403981c1002a0284009800d0c660dfc02d80cb1a4d00360038067003a00240ab80010016006c03981c1036a00640098015013a0f0402580cb001a036c00740199c26010c15c4013805a010c153400f9dea390402181f3001d0036033801d0002)) (q (ReplayFast.packedGroup 2 0x204803808e800b00240008003025604a4083801700020132001c0030002040c0264003896e0004333804c8003041407f847b0002001c082801108fa002a000c4b3099600040828145020a000c09e81050072003461080b519de169c1db810508f2002c23e80ff000a01d40538009015212b437783470886) (ReplayFast.packedGroup 0 0x1158001000604ac23a812900123ecc2a987a1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27633 : (runProg 6 (evenMask 217) (s27633,get4 s27633 0) p27633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h56 h70 h76 h78 h85 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4362 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,(R Z5435 u90 90),Z1134,Z1134⟩,⟨Z2049,(R Z6300 u85 85),Z2049,Z2049⟩,⟨Z2883,Z7527,Z2883,Z2883⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4702 u48 48) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),(R (R Z5581 u56 56) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2273 107),Z6794,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3173,(R Z7655 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5254 u15 15) u56 56),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R Z5691 u126 126),Z1466,Z1466⟩,⟨(R u49 Z2523 49),Z6883,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,(R Z7788 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z990,Z5331,Z990,Z990⟩,⟨Z1850,(R Z5792 u56 56),Z1850,Z1850⟩,⟨Z2734,(R Z7411 u85 85),Z2734,Z2734⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4438 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R Z5460 u56 56),Z1160,Z1160⟩,⟨(R Z2098 u72 72),(R (R Z6414 u85 85) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2937 113),(R (R Z7570 u85 85) u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z5200 u15 15),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1319,(R (R (R Z5613 u32 32) u56 56) u90 90),Z1319,Z1319⟩,⟨(R u109 Z2326 109),(R Z6816 u85 85),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3262 u95 95),Z7684,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5271 u15 15) u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1543 u14 14) u32 32),(R Z5707 u126 126),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u113 Z2555 113),Z7131,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3579,Z7832,Z3579,Z3579⟩⟩,⟨⟨Z1006,(R Z5369 u56 56),Z1006,Z1006⟩,⟨Z1879,(R Z5823 u48 48),Z1879,Z1879⟩,⟨(R Z2784 u126 126),Z7434,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4534 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1198 u85 85) u95 95),(R Z5491 u124 124),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2202,(R Z6578 u94 94),Z2202,Z2202⟩,⟨(R u43 Z3002 43),(R (R Z7598 u85 85) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z351 u72 72),(R Z5216 u15 15),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1371,(R (R Z5640 u90 90) u124 124),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6844,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R Z7734 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z894,(R (R Z5294 u15 15) u56 56),Z894,Z894⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5744 u48 48) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),Z7191,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3652⟩,⟨⟨Z1027,(R Z5386 u56 56),Z1027,Z1027⟩,⟨Z1943,(R (R Z5855 u48 48) u126 126),Z1943,Z1943⟩,⟨Z2819,(R Z7456 u94 94),Z2819,Z2819⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4584 u32 32) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1245,(R (R Z5516 u48 48) u90 90),Z1245,Z1245⟩,⟨(R u107 Z2234 107),Z6743,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3074,(R Z7622 u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5236 u15 15) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1417,(R Z5659 u56 56),Z1417,Z1417⟩,⟨(R u113 Z2507 113),(R Z6861 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R (R Z7771 u94 94) u95 95),Z3489,Z3489⟩⟩,⟨⟨Z957,(R (R (R Z5310 u15 15) u124 124) u126 126),Z957,Z957⟩,⟨Z1780,(R (R Z5765 u32 32) u124 124),Z1780,Z1780⟩,⟨Z2673,Z7253,Z2673,Z2673⟩,Z3716⟩,⟨⟨Z1064,(R Z5414 u56 56),Z1064,Z1064⟩,⟨(R u70 Z1989 70),Z5972,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2867,Z7484,Z2867,Z2867⟩,(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4388,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z5441 u90 90) u126 126),Z1148,Z1148⟩,⟨(R u8 Z2062 8),(R Z6316 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2887,(R Z7533 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4716 u56 56) u126 126),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1306,(R (R Z5593 u48 48) u90 90),Z1306,Z1306⟩,⟨(R u45 Z2312 45),Z6801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,(R Z7659 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z5258 u15 15) u32 32),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1477,(R Z5695 u124 124),Z1477,Z1477⟩,⟨(R u49 Z2527 49),(R Z7073 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3551,(R Z7792 u94 94),Z3551,Z3551⟩⟩,⟨⟨Z994,(R (R Z5342 u32 32) u90 90),Z994,Z994⟩,⟨Z1859,(R Z5804 u124 124),Z1859,Z1859⟩,⟨(R Z2756 u56 56),(R Z7417 u85 85),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4456 u56 56) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,(R Z5465 u32 32),Z1164,Z1164⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6426 u85 85),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2959,(R Z7574 u85 85),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z5204 u15 15) u56 56),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1323,(R (R Z5622 u90 90) u124 124),Z1323,Z1323⟩,⟨(R u45 Z2334 45),Z6822,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3298,Z7695,Z3298,Z3298⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (R Z5275 u15 15) u32 32) u126 126),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1585,(R Z5721 u56 56),Z1585,Z1585⟩,⟨Z2574,(R Z7139 u94 94),Z2574,Z2574⟩,⟨Z3599,Z7847,Z3599,Z3599⟩⟩,⟨⟨Z1014,(R Z5373 u32 32),Z1014,Z1014⟩,⟨Z1883,(R (R Z5830 u48 48) u126 126),Z1883,Z1883⟩,⟨Z2802,(R Z7444 u94 94),Z2802,Z2802⟩,Z3863⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4546 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u8 Z1204 8),(R Z5496 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u43 Z2211 43),(R Z6588 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3037 107),(R (R Z7602 u85 85) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z5220 u15 15) u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1390,(R (R (R Z5644 u48 48) u90 90) u124 124),Z1390,Z1390⟩,⟨Z2482,(R (R Z6848 u94 94) u95 95),Z2482,Z2482⟩,⟨Z3335,(R Z7738 u94 94),Z3335,Z3335⟩⟩,⟨⟨Z906,(R (R Z5298 u15 15) u48 48),Z906,Z906⟩,⟨Z1742,(R (R Z5748 u56 56) u126 126),Z1742,Z1742⟩,⟨(R Z2649 u56 56),Z7201,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3671⟩,⟨⟨Z1031,(R Z5392 u48 48),Z1031,Z1031⟩,⟨(R Z1967 u6 6),(R Z5859 u56 56),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2823,(R Z7460 u94 94),Z2823,Z2823⟩,(R Z4220 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4628,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1252 u72 72),(R Z5537 u48 48),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u107 Z2239 107),Z6760,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3078,(R Z7628 u85 85),Z3078,Z3078⟩⟩,⟨⟨Z469,(R (R Z5240 u15 15) u90 90),Z469,Z469⟩,⟨(R u12 Z1427 12),(R (R Z5668 u32 32) u56 56),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2511 113),Z6868,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R (R Z7775 u94 94) u95 95),Z3496,Z3496⟩⟩,⟨⟨Z962,(R Z5314 u90 90),Z962,Z962⟩,⟨(R u43 Z1789 43),(R (R Z5776 u32 32) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2678 u124 124),(R Z7259 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3722⟩,⟨⟨Z1095,(R Z5421 u32 32),Z1095,Z1095⟩,⟨Z2017,(R Z5994 u94 94),Z2017,Z2017⟩,⟨Z2871,(R Z7491 u85 85),Z2871,Z2871⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4404 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1152,Z5448,Z1152,Z1152⟩,⟨Z2080,Z6356,Z2080,Z2080⟩,⟨Z2891,(R Z7537 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z213 1),(R Z4728 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1311,(R Z5597 u90 90),Z1311,Z1311⟩,⟨(R u109 Z2317 109),(R Z6806 u85 85),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3234,(R Z7666 u95 95),Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5262 u15 15),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R Z5699 u48 48) u124 124),(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (R Z1516 u85 85) u94 94) u95 95)⟩,⟨(R u49 Z2531 49),(R Z7097 u85 85),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3563,(R Z7797 u95 95),Z3563,Z3563⟩⟩,⟨⟨Z998,(R (R Z5350 u90 90) u126 126),Z998,Z998⟩,⟨Z1866,(R (R Z5809 u48 48) u126 126),Z1866,Z1866⟩,⟨Z2763,(R Z7421 u85 85),Z2763,Z2763⟩,Z3822⟩⟩,⟨⟨⟨Z35,(R Z4494 u48 48),Z35,Z35⟩,⟨Z1168,(R (R Z5469 u32 32) u56 56),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6442 u85 85),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2970,(R Z7584 u85 85),Z2970,Z2970⟩⟩,⟨⟨Z343,(R Z5208 u15 15),Z343,Z343⟩,⟨Z1327,(R (R Z5627 u48 48) u90 90),Z1327,Z1327⟩,⟨(R u109 Z2357 109),Z6827,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7701 u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5283 u15 15) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,Z5726,Z1669,Z1669⟩,⟨(R u49 Z2588 49),(R Z7143 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3610⟩,⟨⟨Z1019,(R (R Z5378 u32 32) u56 56),Z1019,Z1019⟩,⟨Z1887,(R (R Z5835 u124 124) u126 126),Z1887,Z1887⟩,⟨(R Z2809 u56 56),Z7448,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4560 u32 32),Z88,Z88⟩,⟨Z1229,(R (R Z5501 u48 48) u126 126),Z1229,Z1229⟩,⟨(R u43 Z2224 43),(R Z6599 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R (R Z7607 u85 85) u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z5225 u15 15) u32 32),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1407 u95 95),(R (R (R Z5648 u56 56) u90 90) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R Z2486 u80 80),(R Z6852 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3417,(R Z7746 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z922,(R Z5302 u15 15),Z922,Z922⟩,⟨Z1756,(R Z5752 u126 126),Z1756,Z1756⟩,⟨(R Z2653 u56 56),(R Z7229 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3683⟩,⟨⟨Z1035,Z5402,Z1035,Z1035⟩,⟨(R u70 Z1976 70),(R (R (R Z5863 u48 48) u56 56) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2831,Z7474,Z2831,Z2831⟩,(R (R Z4240 u15 15) u56 56)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4646,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1267,(R (R Z5549 u32 32) u126 126),Z1267,Z1267⟩,⟨(R u43 Z2244 43),Z6783,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7641,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5244 u15 15) u90 90) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1435 u32 32),(R Z5677 u124 124),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u113 Z2515 113),Z6872,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7779 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z981,(R Z5322 u48 48),Z981,Z981⟩,⟨(R u107 Z1827 107),(R (R (R Z5781 u32 32) u48 48) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R Z7270 u95 95),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩,⟨⟨Z1100,Z5425,Z1100,Z1100⟩,⟨Z2032,Z6012,Z2032,Z2032⟩,⟨Z2875,(R Z7503 u94 94),Z2875,Z2875⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4414 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1156,Z5455,Z1156,Z1156⟩,⟨Z2087,(R Z6402 u85 85),Z2087,Z2087⟩,⟨(R u113 Z2921 113),Z7558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5195 u15 15) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R (R Z5605 u90 90) u124 124),Z1315,Z1315⟩,⟨(R u109 Z2322 109),(R Z6811 u85 85),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,Z7673,Z3242,Z3242⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5266 u15 15) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1528,(R (R Z5703 u56 56) u126 126),Z1528,Z1528⟩,⟨(R u113 Z2551 113),(R Z7109 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,Z7819,Z3572,Z3572⟩⟩,⟨⟨Z1002,(R Z5360 u124 124),Z1002,Z1002⟩,⟨Z1874,(R (R Z5814 u124 124) u126 126),Z1874,Z1874⟩,⟨Z2776,Z7428,Z2776,Z2776⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4502 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z5478 u124 124),Z1193,Z1193⟩,⟨Z2177,Z6476,Z2177,Z2177⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7592 u85 85),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z5212 u15 15) u32 32),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,(R (R Z5634 u56 56) u90 90),Z1362,Z1362⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6839 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7710 u95 95),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5288 u15 15) u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R Z5740 u124 124),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2604 113),(R Z7147 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨Z1023,Z5382,Z1023,Z1023⟩,⟨(R u109 Z1918 109),(R (R Z5848 u56 56) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2815,Z7452,Z2815,Z2815⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4574 u32 32) u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z5505 u56 56),Z1236,Z1236⟩,⟨(R u107 Z2229 107),(R Z6735 u85 85),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3065,(R Z7614 u85 85),Z3065,Z3065⟩⟩,⟨⟨Z406,(R (R Z5231 u15 15) u56 56),Z406,Z406⟩,⟨(R Z1412 u95 95),(R (R Z5652 u90 90) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u49 Z2495 49),(R Z6856 u95 95),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,Z7764,Z3434,Z3434⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z5306 u15 15) u48 48),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,(R (R Z5759 u32 32) u126 126),Z1772,Z1772⟩,⟨Z2664,Z7246,Z2664,Z2664⟩,Z3710⟩,⟨⟨Z1040,(R (R Z5410 u48 48) u126 126),Z1040,Z1040⟩,⟨(R u70 Z1985 70),(R (R Z5868 u48 48) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2836,Z7480,Z2836,Z2836⟩,Z4270⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4694 u48 48) u56 56),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1292,(R (R Z5577 u48 48) u56 56),Z1292,Z1292⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6788,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u109 Z3151 109),Z7648,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5248 u15 15) u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5684 u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2519 113),Z6876,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,(R Z7783 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z985,Z5326,Z985,Z985⟩,⟨Z1840,(R (R Z5785 u32 32) u56 56),Z1840,Z1840⟩,⟨(R u113 Z2712 113),(R Z7402 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3794⟩,⟨⟨Z1108,(R Z5429 u126 126),Z1108,Z1108⟩,⟨Z2044,(R Z6182 u85 85),Z2044,Z2044⟩,⟨Z2879,(R Z7513 u94 94),Z2879,Z2879⟩,(R Z4354 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4364 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u70 Z1137 70),(R (R Z5438 u48 48) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2050,Z6302,Z2050,Z2050⟩,⟨Z2884,Z7529,Z2884,Z2884⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4704 u48 48) u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1302 u90 90),(R Z5583 u56 56),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2297 45),Z6796,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3176,(R Z7656 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z5255 u15 15) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1467,Z5692,Z1467,Z1467⟩,⟨(R u49 Z2524 49),(R Z7044 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,(R Z7789 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z991,(R Z5335 u48 48),Z991,Z991⟩,⟨Z1853,(R Z5794 u126 126),Z1853,Z1853⟩,⟨Z2743,(R Z7413 u85 85),Z2743,Z2743⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4450 u48 48) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z5461 u124 124),Z1161,Z1161⟩,⟨(R Z2099 u72 72),(R (R Z6416 u85 85) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2942,(R Z7571 u85 85),Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z5201 u15 15),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1320,(R (R (R Z5614 u32 32) u90 90) u124 124),Z1320,Z1320⟩,⟨(R u109 Z2327 109),(R Z6817 u85 85),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3263 u95 95),Z7687,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z5272 u15 15) u32 32) u48 48),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1544 u14 14),(R (R Z5712 u32 32) u48 48),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u113 Z2556 113),Z7133,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,Z7833,Z3581,Z3581⟩⟩,⟨⟨Z1007,(R Z5370 u124 124),Z1007,Z1007⟩,⟨Z1880,Z5827,Z1880,Z1880⟩,⟨(R Z2785 u126 126),(R Z7435 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4536 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1199 u95 95),Z5493,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2203,(R Z6580 u94 94),Z2203,Z2203⟩,⟨(R u43 Z3005 43),(R (R Z7599 u85 85) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z5217 u15 15) u48 48),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1383,(R (R Z5641 u90 90) u126 126),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6845,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R Z7735 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z898,(R (R Z5295 u15 15) u124 124),Z898,Z898⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5745 u48 48) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,Z7192,Z2626,Z2626⟩,Z3653⟩,⟨⟨Z1028,(R Z5387 u124 124),Z1028,Z1028⟩,⟨Z1955,(R Z5856 u48 48),Z1955,Z1955⟩,⟨Z2820,(R Z7457 u94 94),Z2820,Z2820⟩,(R Z4212 u15 15)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4588 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1248 u72 72),(R (R Z5517 u56 56) u90 90),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u107 Z2235 107),(R Z6751 u85 85),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3075,(R Z7623 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5237 u15 15) u32 32) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1421 12),(R Z5661 u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R (R Z7772 u94 94) u95 95),Z3491,Z3491⟩⟩,⟨⟨Z958,(R (R Z5311 u15 15) u124 124),Z958,Z958⟩,⟨Z1781,(R (R Z5769 u32 32) u48 48),Z1781,Z1781⟩,⟨(R Z2675 u124 124),Z7255,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3718⟩,⟨⟨Z1065,(R (R Z5415 u124 124) u126 126),Z1065,Z1065⟩,⟨Z1990,(R Z5978 u85 85),Z1990,Z1990⟩,⟨Z2868,Z7485,Z2868,Z2868⟩,(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4392,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1149,Z5445,Z1149,Z1149⟩,⟨Z2076,Z6332,Z2076,Z2076⟩,⟨Z2888,(R Z7534 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z194,(R (R Z4722 u124 124) u126 126),Z194,Z194⟩,⟨Z1308,(R (R Z5594 u56 56) u90 90),Z1308,Z1308⟩,⟨(R u109 Z2314 109),Z6802,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7661 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z579 12),(R Z5259 u15 15),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1513 u85 85) u94 94) u95 95),(R Z5696 u126 126),(R (R (R Z1513 u85 85) u94 94) u95 95),(R (R (R Z1513 u85 85) u94 94) u95 95)⟩,⟨(R u49 Z2528 49),Z7076,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3553,(R Z7793 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z995,(R (R Z5347 u48 48) u90 90),Z995,Z995⟩,⟨Z1862,(R Z5805 u126 126),Z1862,Z1862⟩,⟨(R Z2757 u56 56),(R Z7418 u85 85),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4458 u90 90) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,(R Z5466 u32 32),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6430 u85 85),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2962,(R Z7576 u85 85),Z2962,Z2962⟩⟩,⟨⟨Z340,(R (R Z5205 u15 15) u124 124),Z340,Z340⟩,⟨Z1324,(R (R Z5623 u90 90) u126 126),Z1324,Z1324⟩,⟨(R u45 Z2335 45),Z6823,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3299,(R (R Z7697 u94 94) u95 95),Z3299,Z3299⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z5276 u15 15) u32 32),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1587,(R Z5722 u124 124),Z1587,Z1587⟩,⟨Z2575,(R Z7140 u94 94),Z2575,Z2575⟩,⟨Z3601,Z7851,Z3601,Z3601⟩⟩,⟨⟨Z1016,(R Z5374 u32 32),Z1016,Z1016⟩,⟨Z1884,(R Z5831 u48 48),Z1884,Z1884⟩,⟨Z2806,(R Z7445 u95 95),Z2806,Z2806⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1207 8),Z5498,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u43 Z2213 43),(R Z6594 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R (R Z7603 u85 85) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5221 u15 15),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1394,(R (R (R Z5645 u48 48) u90 90) u126 126),Z1394,Z1394⟩,⟨(R Z2483 u80 80),(R Z6849 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3337,(R Z7739 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z907,(R (R Z5299 u15 15) u56 56),Z907,Z907⟩,⟨Z1752,(R Z5749 u56 56),Z1752,Z1752⟩,⟨(R Z2650 u56 56),(R Z7215 u85 85),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3672⟩,⟨⟨Z1032,(R Z5393 u56 56),Z1032,Z1032⟩,⟨(R Z1969 u6 6),(R (R Z5860 u124 124) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2827,(R Z7464 u95 95),Z2827,Z2827⟩,(R Z4224 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4636 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1253 u72 72),(R (R Z5546 u32 32) u48 48),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2240 107),Z6779,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z7629 u85 85),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5241 u15 15) u90 90),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1428,(R (R Z5669 u32 32) u124 124),Z1428,Z1428⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z7776 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z967,Z5315,Z967,Z967⟩,⟨(R u107 Z1815 107),(R (R Z5777 u32 32) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2679 u124 124),(R Z7261 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3737⟩,⟨⟨Z1096,Z5422,Z1096,Z1096⟩,⟨Z2018,(R Z5996 u94 94),Z2018,Z2018⟩,⟨Z2872,(R (R Z7492 u85 85) u94 94),Z2872,Z2872⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4408 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1153,(R Z5449 u48 48),Z1153,Z1153⟩,⟨Z2081,(R Z6366 u94 94),Z2081,Z2081⟩,⟨Z2892,(R Z7538 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4730 u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1312,(R (R Z5598 u32 32) u90 90),Z1312,Z1312⟩,⟨(R u109 Z2319 109),(R Z6808 u85 85),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3236,Z7667,Z3236,Z3236⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5263 u15 15) u48 48),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1517 u85 85) u94 94),(R (R Z5700 u48 48) u126 126),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z7098 u85 85) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,(R Z7798 u95 95),Z3564,Z3564⟩⟩,⟨⟨Z999,Z5352,Z999,Z999⟩,⟨Z1869,(R (R Z5811 u56 56) u124 124),Z1869,Z1869⟩,⟨Z2764,(R Z7422 u85 85),Z2764,Z2764⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4496 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,(R (R Z5470 u32 32) u124 124),Z1180,Z1180⟩,⟨Z2155,(R Z6446 u85 85),Z2155,Z2155⟩,⟨Z2971,(R (R Z7588 u85 85) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z344,(R (R Z5209 u15 15) u90 90),Z344,Z344⟩,⟨Z1330,(R (R Z5628 u56 56) u90 90),Z1330,Z1330⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6830 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7703 u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5284 u15 15),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R Z5729 u124 124),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2591 49),(R Z7144 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩,⟨⟨Z1020,(R (R Z5379 u32 32) u124 124),Z1020,Z1020⟩,⟨Z1888,(R Z5837 u126 126),Z1888,Z1888⟩,⟨(R Z2810 u56 56),Z7449,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4568 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1231,(R Z5502 u48 48),Z1231,Z1231⟩,⟨(R u43 Z2225 43),(R Z6600 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3047 u124 124),(R (R Z7608 u85 85) u95 95),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u8 Z372 8),(R Z5226 u15 15),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1408 u95 95),(R (R Z5649 u56 56) u90 90),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u49 Z2490 49),(R Z6853 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,Z7753,Z3418,Z3418⟩⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5303 u15 15) u48 48) u56 56),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1768,(R (R Z5756 u32 32) u48 48),Z1768,Z1768⟩,⟨(R Z2654 u56 56),(R Z7230 u95 95),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3684⟩,⟨⟨Z1037,(R Z5405 u124 124),Z1037,Z1037⟩,⟨(R u70 Z1979 70),(R (R (R Z5864 u48 48) u56 56) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2833,Z7475,Z2833,Z2833⟩,(R (R Z4244 u15 15) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4648,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1275,(R Z5550 u32 32),Z1275,Z1275⟩,⟨(R u43 Z2245 43),(R Z6784 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3145 109),(R Z7643 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5245 u15 15) u90 90) u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1444,(R Z5678 u126 126),Z1444,Z1444⟩,⟨(R u113 Z2516 113),Z6873,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7780 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z982,(R Z5323 u56 56),Z982,Z982⟩,⟨(R u107 Z1828 107),(R (R Z5782 u32 32) u48 48),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z7292,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3769⟩,⟨⟨Z1102,(R Z5426 u48 48),Z1102,Z1102⟩,⟨Z2038,Z6023,Z2038,Z2038⟩,⟨Z2876,(R Z7504 u95 95),Z2876,Z2876⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1157,Z5456,Z1157,Z1157⟩,⟨Z2089,(R Z6404 u85 85),Z2089,Z2089⟩,⟨(R u113 Z2924 113),Z7560,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5197 u15 15),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1316,(R (R Z5606 u90 90) u126 126),Z1316,Z1316⟩,⟨(R u109 Z2323 109),(R Z6812 u85 85),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7674,Z3258,Z3258⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5268 u15 15) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1537,(R Z5704 u56 56),Z1537,Z1537⟩,⟨(R u113 Z2552 113),(R Z7110 u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,Z7823,Z3574,Z3574⟩⟩,⟨⟨Z1003,(R Z5361 u126 126),Z1003,Z1003⟩,⟨Z1875,(R Z5816 u126 126),Z1875,Z1875⟩,⟨(R Z2781 u126 126),Z7429,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1195 u85 85) u95 95),Z5480,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2178,Z6490,Z2178,Z2178⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7593 u85 85),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z348 u72 72),(R Z5213 u15 15),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1365,(R (R Z5635 u90 90) u124 124),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6841,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3318,Z7716,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5290 u15 15) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1676 u80 80) u95 95),(R Z5741 u126 126),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2605 113),(R Z7151 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨Z1024,Z5383,Z1024,Z1024⟩,⟨(R u109 Z1930 109),(R (R Z5850 u124 124) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2816,(R (R Z7453 u94 94) u95 95),Z2816,Z2816⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4576 u32 32) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,(R (R Z5506 u124 124) u126 126),Z1238,Z1238⟩,⟨(R u107 Z2230 107),Z6738,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R Z7617 u85 85),Z3067,Z3067⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5232 u15 15) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z5653 u32 32),Z1413,Z1413⟩,⟨(R u49 Z2496 49),(R Z6857 u95 95),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5307 u15 15) u56 56) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1774,(R Z5762 u32 32),Z1774,Z1774⟩,⟨Z2666,Z7247,Z2666,Z2666⟩,Z3712⟩,⟨⟨Z1041,(R Z5411 u48 48),Z1041,Z1041⟩,⟨Z1986,(R (R (R Z5869 u56 56) u124 124) u126 126),Z1986,Z1986⟩,⟨Z2837,Z7481,Z2837,Z2837⟩,(R Z4274 u32 32)⟩⟩,⟨⟨⟨Z177,(R (R Z4696 u48 48) u56 56),Z177,Z177⟩,⟨Z1293,(R (R Z5578 u48 48) u124 124),Z1293,Z1293⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6789,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3153 u126 126),(R (R Z7652 u94 94) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z5249 u15 15),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5685 u126 126),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2520 113),Z6879,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3521,(R Z7784 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z986,Z5328,Z986,Z986⟩,⟨Z1841,(R (R (R Z5786 u32 32) u124 124) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2713 113),Z7406,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩,⟨⟨Z1110,(R Z5432 u90 90),Z1110,Z1110⟩,⟨Z2046,Z6227,Z2046,Z2046⟩,⟨Z2880,(R Z7514 u95 95),Z2880,Z2880⟩,(R Z4356 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4374,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u70 Z1140 70),(R (R Z5439 u56 56) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u8 Z2053 8),Z6304,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2885,(R (R Z7531 u94 94) u95 95),Z2885,Z2885⟩⟩,⟨⟨(R Z191 u76 76),(R Z4708 u48 48),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1304 u90 90),(R (R Z5584 u124 124) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2300 45),(R Z6797 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3179,(R Z7657 u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z5256 u15 15) u126 126),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1468,(R Z5693 u48 48),Z1468,Z1468⟩,⟨(R u49 Z2525 49),Z7068,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7790 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z992,(R Z5336 u56 56),Z992,Z992⟩,⟨Z1856,(R Z5797 u48 48),Z1856,Z1856⟩,⟨Z2754,(R (R Z7414 u85 85) u94 94),Z2754,Z2754⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4452 u48 48) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,(R Z5462 u126 126),Z1162,Z1162⟩,⟨(R Z2100 u72 72),(R (R Z6418 u85 85) u95 95),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2946,(R Z7572 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z5202 u15 15),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1321,(R (R (R Z5615 u32 32) u90 90) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2328 109),Z6819,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3264,(R Z7688 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5273 u15 15) u32 32) u56 56),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R Z5714 u32 32) u124 124),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u113 Z2557 113),(R (R Z7137 u94 94) u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3585,Z7842,Z3585,Z3585⟩⟩,⟨⟨Z1008,(R Z5371 u126 126),Z1008,Z1008⟩,⟨Z1881,(R (R Z5828 u48 48) u56 56),Z1881,Z1881⟩,⟨(R Z2786 u126 126),Z7442,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4542 u124 124),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1200 u85 85) u95 95),(R Z5494 u48 48),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2204,(R Z6582 u94 94),Z2204,Z2204⟩,⟨(R u43 Z3009 43),(R (R Z7600 u85 85) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z5218 u15 15) u56 56),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1388,(R Z5642 u90 90),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6846,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3326,(R Z7736 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z904,(R (R Z5296 u15 15) u126 126),Z904,Z904⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5746 u48 48),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R Z7193 u94 94),Z2628,Z2628⟩,Z3654⟩,⟨⟨Z1029,(R Z5388 u126 126),Z1029,Z1029⟩,⟨Z1964,(R (R Z5857 u56 56) u124 124),Z1964,Z1964⟩,⟨Z2821,(R Z7458 u94 94),Z2821,Z2821⟩,(R (R Z4214 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4606 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1250 u72 72),(R Z5527 u48 48),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u107 Z2236 107),(R Z6755 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3076,(R Z7626 u85 85),Z3076,Z3076⟩⟩,⟨⟨Z455,(R (R Z5238 u15 15) u90 90),Z455,Z455⟩,⟨Z1422,Z5662,Z1422,Z1422⟩,⟨(R u113 Z2509 113),Z6865,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,(R (R Z7773 u94 94) u95 95),Z3493,Z3493⟩⟩,⟨⟨Z959,(R (R Z5312 u15 15) u126 126),Z959,Z959⟩,⟨Z1782,(R (R Z5771 u32 32) u124 124),Z1782,Z1782⟩,⟨(R Z2676 u124 124),(R (R Z7257 u94 94) u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3719⟩,⟨⟨Z1067,(R Z5416 u124 124),Z1067,Z1067⟩,⟨Z1996,Z5984,Z1996,Z1996⟩,⟨Z2869,Z7488,Z2869,Z2869⟩,(R Z4308 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4400,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1150,Z5446,Z1150,Z1150⟩,⟨Z2077,Z6334,Z2077,Z2077⟩,⟨Z2889,(R Z7535 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4724 u124 124) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1309,(R (R Z5595 u90 90) u124 124),Z1309,Z1309⟩,⟨(R u109 Z2315 109),Z6803,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3220,(R Z7663 u95 95),Z3220,Z3220⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z5260 u15 15),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R (R Z1514 u85 85) u94 94) u95 95),Z5697,(R (R (R Z1514 u85 85) u94 94) u95 95),(R (R (R Z1514 u85 85) u94 94) u95 95)⟩,⟨(R u49 Z2529 49),Z7078,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3557,(R Z7795 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z996,(R (R Z5348 u56 56) u90 90),Z996,Z996⟩,⟨Z1863,Z5806,Z1863,Z1863⟩,⟨Z2759,(R Z7419 u85 85),Z2759,Z2759⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4462 u90 90) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,(R Z5467 u32 32),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6434 u85 85),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R Z7577 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z341,(R (R Z5206 u15 15) u126 126),Z341,Z341⟩,⟨Z1325,(R Z5624 u90 90),Z1325,Z1325⟩,⟨(R u45 Z2337 45),Z6824,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3300,(R Z7698 u94 94),Z3300,Z3300⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z5280 u15 15) u48 48),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1590,(R Z5723 u126 126),Z1590,Z1590⟩,⟨(R u49 Z2576 49),(R Z7141 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3606⟩,⟨⟨Z1017,(R Z5375 u32 32),Z1017,Z1017⟩,⟨Z1885,(R (R Z5832 u56 56) u124 124),Z1885,Z1885⟩,⟨Z2807,Z7446,Z2807,Z2807⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4554 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1213 8),(R (R Z5499 u48 48) u56 56),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2214 43),(R Z6597 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R (R Z7604 u85 85) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z5222 u15 15) u90 90),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1395,(R (R Z5646 u48 48) u90 90),Z1395,Z1395⟩,⟨(R Z2484 u80 80),(R Z6850 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3339,(R Z7740 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z908,(R (R Z5300 u15 15) u124 124),Z908,Z908⟩,⟨Z1754,(R (R Z5750 u124 124) u126 126),Z1754,Z1754⟩,⟨(R Z2651 u56 56),(R Z7217 u85 85),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3675⟩,⟨⟨Z1033,(R Z5399 u56 56),Z1033,Z1033⟩,⟨(R u70 Z1973 70),(R Z5861 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2828,Z7468,Z2828,Z2828⟩,(R Z4232 u15 15)⟩⟩,⟨⟨⟨Z139,(R Z4640 u124 124),Z139,Z139⟩,⟨Z1255,(R (R Z5547 u32 32) u56 56),Z1255,Z1255⟩,⟨(R u107 Z2241 107),(R Z6780 u85 85),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),(R Z7632 u85 85),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R Z5242 u15 15) u48 48) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u12 Z1429 12),(R (R Z5670 u32 32) u126 126),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u113 Z2513 113),Z6870,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z7777 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z969,Z5316,Z969,Z969⟩,⟨(R u107 Z1818 107),(R (R (R Z5779 u32 32) u48 48) u56 56),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2680 u124 124),(R Z7263 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3756⟩,⟨⟨Z1097,Z5423,Z1097,Z1097⟩,⟨Z2020,Z6006,Z2020,Z2020⟩,⟨Z2873,(R Z7497 u85 85),Z2873,Z2873⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4410 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R Z5451 u124 124),Z1154,Z1154⟩,⟨Z2083,(R Z6368 u94 94),Z2083,Z2083⟩,⟨Z2893,Z7551,Z2893,Z2893⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5193 u15 15),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1313,(R Z5602 u90 90),Z1313,Z1313⟩,⟨(R u109 Z2320 109),(R (R Z6809 u85 85) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7668,Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5264 u15 15) u56 56),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1524,(R Z5701 u48 48),Z1524,Z1524⟩,⟨(R u113 Z2549 113),(R Z7102 u85 85),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3569,(R Z7803 u95 95),Z3569,Z3569⟩⟩,⟨⟨Z1000,(R Z5353 u32 32),Z1000,Z1000⟩,⟨Z1870,(R (R Z5812 u56 56) u126 126),Z1870,Z1870⟩,⟨Z2772,Z7424,Z2772,Z2772⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4498 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R (R Z5471 u32 32) u126 126),Z1181,Z1181⟩,⟨Z2175,(R Z6458 u94 94),Z2175,Z2175⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7589 u85 85) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z345,(R Z5210 u15 15),Z345,Z345⟩,⟨Z1360,(R (R Z5629 u90 90) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7704 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5286 u15 15),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5730 u126 126),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2602 113),(R Z7145 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨Z1021,(R (R Z5380 u32 32) u126 126),Z1021,Z1021⟩,⟨Z1889,(R (R Z5843 u48 48) u56 56),Z1889,Z1889⟩,⟨(R Z2811 u56 56),Z7450,(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4570 u32 32) u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1232,(R (R Z5503 u56 56) u124 124),Z1232,Z1232⟩,⟨(R u107 Z2226 107),Z6698,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3063,(R Z7612 u85 85),Z3063,Z3063⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z5227 u15 15),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1409 u95 95),(R (R (R Z5650 u90 90) u124 124) u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u49 Z2491 49),(R Z6854 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3432,Z7759,Z3432,Z3432⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5304 u15 15) u48 48) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1769,(R (R Z5757 u32 32) u56 56),Z1769,Z1769⟩,⟨Z2660,Z7238,Z2660,Z2660⟩,Z3707⟩,⟨⟨Z1038,(R (R Z5408 u48 48) u56 56),Z1038,Z1038⟩,⟨(R u70 Z1982 70),(R (R Z5865 u48 48) u56 56),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2834,Z7478,Z2834,Z2834⟩,(R (R Z4248 u15 15) u126 126)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4674 u48 48),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1276,(R Z5570 u126 126),Z1276,Z1276⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6786,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u109 Z3147 109),(R Z7644 u95 95),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z512,(R (R Z5246 u15 15) u90 90),Z512,Z512⟩,⟨(R (R Z1460 u76 76) u90 90),Z5679,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u113 Z2517 113),Z6874,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3512,(R Z7781 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z983,(R Z5324 u124 124),Z983,Z983⟩,⟨(R u107 Z1830 107),(R (R (R Z5783 u32 32) u56 56) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2694 49),(R Z7398 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3774⟩,⟨⟨Z1104,(R Z5427 u56 56),Z1104,Z1104⟩,⟨Z2041,(R Z6118 u85 85),Z2041,Z2041⟩,⟨Z2877,Z7506,Z2877,Z2877⟩,(R Z4350 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z5458,Z1158,Z1158⟩,⟨Z2092,(R Z6406 u85 85),Z2092,Z2092⟩,⟨(R u113 Z2928 113),(R Z7568 u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5198 u15 15) u32 32),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,(R (R Z5611 u32 32) u90 90),Z1317,Z1317⟩,⟨(R u109 Z2324 109),(R Z6813 u85 85),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u95 95),Z7678,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5269 u15 15) u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R Z5705 u124 124) u126 126),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u113 Z2553 113),(R Z7119 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,Z7829,Z3575,Z3575⟩⟩,⟨⟨Z1004,Z5362,Z1004,Z1004⟩,⟨Z1876,(R Z5818 u48 48),Z1876,Z1876⟩,⟨(R Z2782 u126 126),Z7430,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4514 u32 32),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1196 u85 85) u95 95),(R Z5485 u124 124),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2179,Z6492,Z2179,Z2179⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7596 u85 85),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z349 u72 72),(R Z5214 u15 15),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1368,(R (R Z5638 u48 48) u90 90),Z1368,Z1368⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6842,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3320,Z7718,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5291 u15 15),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5742,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),Z7159,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨Z1025,Z5384,Z1025,Z1025⟩,⟨(R u109 Z1931 109),(R (R Z5853 u48 48) u56 56),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2817,(R Z7454 u94 94),Z2817,Z2817⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4580 u32 32) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1240,(R Z5507 u124 124),Z1240,Z1240⟩,⟨(R u107 Z2232 107),(R Z6739 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3070,(R Z7618 u85 85),Z3070,Z3070⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5233 u15 15) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,Z5657,Z1415,Z1415⟩,⟨(R u49 Z2505 49),(R Z6858 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,Z7768,Z3439,Z3439⟩⟩,⟨⟨Z936,(R (R (R Z5308 u15 15) u56 56) u126 126),Z936,Z936⟩,⟨Z1778,(R (R Z5763 u32 32) u48 48),Z1778,Z1778⟩,⟨Z2667,(R Z7248 u94 94),Z2667,Z2667⟩,Z3713⟩,⟨⟨Z1044,(R (R Z5412 u56 56) u124 124),Z1044,Z1044⟩,⟨(R u70 Z1987 70),(R (R Z5870 u56 56) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2838,Z7482,Z2838,Z2838⟩,Z4292⟩⟩,⟨⟨⟨Z183,(R (R Z4698 u48 48) u124 124),Z183,Z183⟩,⟨Z1296,(R (R Z5579 u48 48) u126 126),Z1296,Z1296⟩,⟨(R u107 Z2269 107),Z6790,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3169,(R Z7653 u94 94),Z3169,Z3169⟩⟩,⟨⟨(R u107 Z556 107),(R Z5252 u15 15),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5686,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2521 113),Z6880,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3522,(R Z7786 u94 94),Z3522,Z3522⟩⟩,⟨⟨Z988,Z5329,Z988,Z988⟩,⟨Z1847,(R (R Z5787 u32 32) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2718 113),Z7407,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3799⟩,⟨⟨Z1113,(R (R Z5433 u32 32) u90 90),Z1113,Z1113⟩,⟨Z2047,Z6296,Z2047,Z2047⟩,⟨Z2881,(R Z7522 u94 94),Z2881,Z2881⟩,(R Z4358 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z5440 u90 90) u124 124),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u8 Z2056 8),(R Z6314 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2886,(R Z7532 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4710 u56 56) u124 124),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1305 u90 90),(R Z5592 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3181,(R Z7658 u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5257 u15 15),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1471,(R Z5694 u56 56),Z1471,Z1471⟩,⟨(R u49 Z2526 49),(R Z7069 u85 85),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R Z7791 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z993,Z5339,Z993,Z993⟩,⟨Z1858,(R Z5798 u56 56),Z1858,Z1858⟩,⟨(R Z2755 u56 56),(R (R Z7415 u85 85) u95 95),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4454 u56 56) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R Z5464 u32 32),Z1163,Z1163⟩,⟨(R Z2101 u72 72),(R Z6422 u85 85),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2958,(R Z7573 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z300,(R (R Z5203 u15 15) u48 48),Z300,Z300⟩,⟨Z1322,(R (R Z5621 u56 56) u90 90),Z1322,Z1322⟩,⟨Z2329,(R Z6820 u94 94),Z2329,Z2329⟩,⟨Z3265,(R Z7689 u95 95),Z3265,Z3265⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z5274 u15 15) u32 32) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1583,(R (R Z5715 u32 32) u126 126),Z1583,Z1583⟩,⟨(R u113 Z2558 113),(R Z7138 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3598,Z7845,Z3598,Z3598⟩⟩,⟨⟨Z1009,Z5372,Z1009,Z1009⟩,⟨Z1882,(R (R Z5829 u48 48) u124 124),Z1882,Z1882⟩,⟨Z2787,Z7443,Z2787,Z2787⟩,Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4544 u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1201,(R Z5495 u56 56),Z1201,Z1201⟩,⟨Z2206,(R Z6586 u94 94),Z2206,Z2206⟩,⟨(R u43 Z3018 43),(R (R Z7601 u85 85) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z5219 u15 15) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1389,(R (R (R Z5643 u48 48) u56 56) u90 90),Z1389,Z1389⟩,⟨Z2478,Z6847,Z2478,Z2478⟩,⟨Z3328,(R Z7737 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z905,(R Z5297 u15 15),Z905,Z905⟩,⟨Z1731,(R (R Z5747 u56 56) u124 124),Z1731,Z1731⟩,⟨Z2648,Z7200,Z2648,Z2648⟩,Z3656⟩,⟨⟨Z1030,Z5389,Z1030,Z1030⟩,⟨(R Z1965 u6 6),(R (R Z5858 u56 56) u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2822,(R Z7459 u94 94),Z2822,Z2822⟩,(R (R Z4216 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4626,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1251 u72 72),(R Z5528 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3077,(R Z7627 u85 85),Z3077,Z3077⟩⟩,⟨⟨Z459,(R (R Z5239 u15 15) u90 90),Z459,Z459⟩,⟨(R u12 Z1423 12),(R (R Z5667 u32 32) u48 48),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u113 Z2510 113),Z6867,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R (R Z7774 u94 94) u95 95),Z3495,Z3495⟩⟩,⟨⟨Z960,Z5313,Z960,Z960⟩,⟨Z1784,(R (R Z5774 u32 32) u48 48),Z1784,Z1784⟩,⟨Z2677,(R Z7258 u94 94),Z2677,Z2677⟩,Z3721⟩,⟨⟨Z1068,(R Z5418 u90 90),Z1068,Z1068⟩,⟨Z2006,(R Z5993 u94 94),Z2006,Z2006⟩,⟨Z2870,(R Z7489 u85 85),Z2870,Z2870⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4402 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1151,Z5447,Z1151,Z1151⟩,⟨Z2078,(R Z6350 u85 85),Z2078,Z2078⟩,⟨Z2890,(R Z7536 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z211 1),(R Z4726 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1310,(R (R Z5596 u90 90) u126 126),Z1310,Z1310⟩,⟨(R u109 Z2316 109),Z6805,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3232,(R Z7665 u95 95),Z3232,Z3232⟩⟩,⟨⟨(R u12 Z589 12),(R Z5261 u15 15),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5698 u48 48) u56 56),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u49 Z2530 49),(R Z7086 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3559,(R Z7796 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z997,(R (R Z5349 u90 90) u124 124),Z997,Z997⟩,⟨Z1864,(R (R Z5807 u48 48) u56 56),Z1864,Z1864⟩,⟨(R Z2760 u56 56),(R Z7420 u85 85),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5468 u32 32) u48 48),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6438 u85 85),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2968,(R (R Z7579 u85 85) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z342,(R Z5207 u15 15),Z342,Z342⟩,⟨Z1326,(R Z5626 u90 90),Z1326,Z1326⟩,⟨(R u109 Z2356 109),Z6825,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3310,(R Z7700 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z5281 u15 15) u56 56),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1593 u15 15) u32 32),Z5724,(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨(R u49 Z2579 49),(R Z7142 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3608⟩,⟨⟨Z1018,(R (R Z5377 u32 32) u48 48),Z1018,Z1018⟩,⟨Z1886,(R (R Z5833 u56 56) u126 126),Z1886,Z1886⟩,⟨(R Z2808 u56 56),Z7447,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4556 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5500 u48 48) u124 124),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u43 Z2223 43),(R Z6598 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),(R (R Z7606 u85 85) u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5224 u15 15),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1400,(R (R (R Z5647 u56 56) u90 90) u124 124),Z1400,Z1400⟩,⟨(R Z2485 u80 80),(R Z6851 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3395,(R Z7744 u95 95),Z3395,Z3395⟩⟩,⟨⟨Z921,(R (R Z5301 u15 15) u126 126),Z921,Z921⟩,⟨Z1755,(R Z5751 u124 124),Z1755,Z1755⟩,⟨Z2652,(R (R Z7218 u85 85) u94 94),Z2652,Z2652⟩,Z3680⟩,⟨⟨Z1034,(R Z5400 u124 124),Z1034,Z1034⟩,⟨Z1975,(R Z5862 u126 126),Z1975,Z1975⟩,⟨Z2830,Z7469,Z2830,Z2830⟩,(R (R Z4236 u15 15) u48 48)⟩⟩,⟨⟨⟨Z141,(R Z4642 u126 126),Z141,Z141⟩,⟨Z1258,(R (R Z5548 u32 32) u124 124),Z1258,Z1258⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨(R u45 Z3121 45),(R Z7634 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5243 u15 15) u56 56) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u12 Z1433 12),(R Z5675 u48 48),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u113 Z2514 113),Z6871,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R Z7778 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z980,(R Z5317 u32 32),Z980,Z980⟩,⟨(R u107 Z1819 107),(R (R (R Z5780 u32 32) u48 48) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R Z7264 u94 94),Z2681,Z2681⟩,Z3763⟩,⟨⟨Z1099,Z5424,Z1099,Z1099⟩,⟨Z2021,Z6008,Z2021,Z2021⟩,⟨Z2874,Z7502,Z2874,Z2874⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4412 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R Z5452 u126 126),Z1155,Z1155⟩,⟨Z2086,Z6384,Z2086,Z2086⟩,⟨(R u49 Z2902 49),Z7552,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5194 u15 15),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1314,(R (R Z5603 u48 48) u90 90),Z1314,Z1314⟩,⟨(R u109 Z2321 109),(R (R Z6810 u85 85) u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,Z7669,Z3239,Z3239⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5265 u15 15) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1526,(R (R Z5702 u56 56) u124 124),Z1526,Z1526⟩,⟨(R u113 Z2550 113),(R Z7103 u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3570,(R Z7807 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z1001,(R Z5358 u48 48),Z1001,Z1001⟩,⟨Z1873,(R Z5813 u56 56),Z1873,Z1873⟩,⟨Z2773,(R Z7425 u94 94),Z2773,Z2773⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4500 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R Z5472 u32 32),Z1184,Z1184⟩,⟨Z2176,(R Z6460 u94 94),Z2176,Z2176⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7591 u85 85),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z346,(R Z5211 u15 15),Z346,Z346⟩,⟨Z1361,(R (R Z5630 u90 90) u126 126),Z1361,Z1361⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6837,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3315 u124 124),(R Z7708 u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5287 u15 15) u48 48),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R Z5738 u48 48),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2603 113),(R Z7146 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨Z1022,(R Z5381 u32 32),Z1022,Z1022⟩,⟨(R u45 Z1892 45),(R (R Z5847 u56 56) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2812 u56 56),Z7451,(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4572 u32 32) u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1234,(R (R Z5504 u56 56) u126 126),Z1234,Z1234⟩,⟨(R u107 Z2228 107),Z6700,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3064,(R Z7613 u85 85),Z3064,Z3064⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R Z5230 u15 15) u48 48),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1411 u95 95),(R (R Z5651 u90 90) u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u49 Z2492 49),(R Z6855 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z7761,Z3433,Z3433⟩⟩,⟨⟨Z932,(R (R (R Z5305 u15 15) u48 48) u126 126),Z932,Z932⟩,⟨Z1771,(R (R Z5758 u32 32) u124 124),Z1771,Z1771⟩,⟨Z2661,(R Z7239 u94 94),Z2661,Z2661⟩,Z3708⟩,⟨⟨Z1039,(R (R Z5409 u48 48) u124 124),Z1039,Z1039⟩,⟨(R u70 Z1984 70),(R (R (R Z5866 u48 48) u124 124) u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2835,Z7479,Z2835,Z2835⟩,(R Z4252 u15 15)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4676 u48 48),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1279,(R Z5572 u48 48),Z1279,Z1279⟩,⟨(R u43 Z2250 43),Z6787,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3150 109),Z7647,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z5247 u15 15),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5681,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2518 113),Z6875,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3517,(R Z7782 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z984,(R Z5325 u126 126),Z984,Z984⟩,⟨Z1837,(R (R (R Z5784 u32 32) u56 56) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7399,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3793⟩,⟨⟨Z1106,(R Z5428 u124 124),Z1106,Z1106⟩,⟨Z2043,(R Z6134 u94 94),Z2043,Z2043⟩,⟨Z2878,Z7507,Z2878,Z2878⟩,(R Z4352 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4430 u32 32) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,(R Z5459 u48 48),Z1159,Z1159⟩,⟨(R Z2097 u72 72),(R Z6410 u85 85),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2934 113),(R (R Z7569 u85 85) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z5199 u15 15),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1318,(R (R (R Z5612 u32 32) u48 48) u90 90),Z1318,Z1318⟩,⟨(R u109 Z2325 109),(R Z6814 u85 85),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u95 95),Z7683,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5270 u15 15) u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1541 u32 32),(R Z5706 u124 124),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2554 113),(R Z7128 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3578,Z7831,Z3578,Z3578⟩⟩,⟨⟨Z1005,(R Z5368 u48 48),Z1005,Z1005⟩,⟨Z1877,(R Z5819 u56 56),Z1877,Z1877⟩,⟨Z2783,Z7433,Z2783,Z2783⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4516 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1197 u85 85),Z5487,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2201,Z6527,Z2201,Z2201⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7597 u85 85) u94 94) u95 95),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z350 u72 72),(R Z5215 u15 15),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1369,(R (R Z5639 u56 56) u90 90),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6843,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3321,(R (R Z7733 u94 94) u95 95),Z3321,Z3321⟩⟩,⟨⟨Z883,(R (R Z5293 u15 15) u48 48),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5743 u48 48) u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),Z7162,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩,⟨⟨Z1026,(R Z5385 u48 48),Z1026,Z1026⟩,⟨Z1939,(R (R Z5854 u48 48) u124 124),Z1939,Z1939⟩,⟨Z2818,(R Z7455 u94 94),Z2818,Z2818⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4582 u32 32) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,(R Z5508 u126 126),Z1242,Z1242⟩,⟨(R u107 Z2233 107),Z6742,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3073,(R Z7619 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5235 u15 15) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z5658 u48 48),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2506 113),(R Z6859 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R (R Z7770 u94 94) u95 95),Z3488,Z3488⟩⟩,⟨⟨Z941,(R (R Z5309 u15 15) u56 56),Z941,Z941⟩,⟨Z1779,(R (R Z5764 u32 32) u56 56),Z1779,Z1779⟩,⟨Z2670,(R Z7249 u95 95),Z2670,Z2670⟩,Z3715⟩,⟨⟨Z1063,(R (R Z5413 u56 56) u126 126),Z1063,Z1063⟩,⟨(R u70 Z1988 70),(R (R Z5872 u124 124) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2839,Z7483,Z2839,Z2839⟩,(R Z4294 u48 48)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4700 u48 48) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1299,(R Z5580 u48 48),Z1299,Z1299⟩,⟨(R u107 Z2270 107),(R Z6793 u85 85),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3171,(R Z7654 u94 94),Z3171,Z3171⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z5253 u15 15) u48 48),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5690 u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2522,Z6882,Z2522,Z2522⟩,⟨Z3524,(R Z7787 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z989,(R Z5330 u32 32),Z989,Z989⟩,⟨Z1849,(R Z5791 u48 48),Z1849,Z1849⟩,⟨(R u113 Z2719 113),Z7408,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩,⟨⟨(R u70 Z1133 70),(R Z5434 u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2048,(R Z6298 u85 85),Z2048,Z2048⟩,⟨Z2882,Z7526,Z2882,Z2882⟩,(R Z4360 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27633 ok27633)
