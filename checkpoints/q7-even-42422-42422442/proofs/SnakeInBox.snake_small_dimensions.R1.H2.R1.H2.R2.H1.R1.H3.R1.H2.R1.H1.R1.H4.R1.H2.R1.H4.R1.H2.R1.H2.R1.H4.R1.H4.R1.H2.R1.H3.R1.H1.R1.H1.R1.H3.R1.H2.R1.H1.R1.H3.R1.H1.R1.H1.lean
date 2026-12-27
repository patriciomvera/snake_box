import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 116561118134336) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 10738565132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 9003074050948594499626) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812062219) (lf 3506553) (lf 1812062219) (lf 1812062219)) (node (lf 8929043885775664726162) (lf 1116992771199516702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 7231925395697705566222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225344864161882050265136) (lf 12752224318) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114909770817673) (lf 954870334661230632) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115288703145) (lf 9150512902146787754038) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 1071947981517602854) (lf 2056413) (lf 2056413)) (lf 13872496543863466164312)) (node (node (lf 88255274414894044026257412) (lf 9298113855443775946768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115490054304) (lf 13959323728) (lf 106115490054304) (lf 106115490054304)) (node (lf 1876069) (lf 855787294299766820) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 123158993305676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297806) (lf 101164465389580) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 104466221613104) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 9150395800859894513704) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 1098966279941685268) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 123158389325896) (lf 98966046916740) (lf 98966046916740)) (node (lf 139101174472885) (lf 9298239982621621616704) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241820749) (lf 103366039699506) (lf 6241820749) (lf 6241820749)) (lf 1121530463204868280)) (node (node (lf 127004935774343) (lf 98967321215016) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 103364831543304) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 801731996492890150) (lf 15906676901) (lf 15906676901)) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 7449436199) (lf 131956428636256) (lf 7449436199) (lf 7449436199)) (node (lf 44535388905489) (lf 8707745985290935238668) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 103366442500146) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080514063) (lf 13087604776) (lf 2080514063) (lf 2080514063)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 1044916484390125588) (lf 2023575) (lf 2023575)) (lf 139104664576181)) (node (node (lf 153937533648916) (lf 1135039060579942512) (lf 153937533648916) (lf 153937533648916)) (node (lf 8523358271) (lf 9372081013107238862932) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 15570567272) (lf 1843297) (lf 1843297)) (lf 1711436586065690716)) (node (node (lf 57727649128457) (lf 112161729380396) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1044909887320358920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 104464745218086) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 2751602697) (lf 3195245) (lf 2751602697) (lf 2751602697)) (node (lf 26941055115281) (lf 819749693805658142) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 738668407435853838) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374758) (lf 12752191550) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398543) (lf 13826023502) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642841239) (lf 9372026947921477763116) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 9002893894868871446548) (lf 136354476007636) (lf 136354476007636)) (lf 2023543)) (node (node (lf 15033704592) (lf 131951059927056) (lf 15033704592) (lf 15033704592)) (node (lf 17047216310) (lf 122606686961702) (lf 17047216310) (lf 17047216310)) (node (lf 106994141370981130044981282) (lf 801730896981262372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 1044936279962452104) (lf 136351522422836) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 129751499767816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 103366442434602) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 138551351017536) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 7010501415318493364236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 103366038798384) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 131948912115742) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 8707745986390446866446) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 15839232108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936836693155233928) (lf 1116999921515298860) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 864792845495992488) (lf 9371900852629469298742) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826971) (lf 103365502828586) (lf 1826971) (lf 1826971)) (lf 1693419988264484952)) (node (node (lf 99517145063557) (lf 12214255646) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 7674476113383164837896) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1062952877159186468) (lf 7852630117) (lf 7852630117)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 3288686631) (lf 139651667968076) (lf 3288686631) (lf 3288686631)) (node (lf 44535523156041) (lf 9395634188) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 1540144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743115) (lf 878294295977984016) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702859493557) (lf 927833887450136616) (lf 134702859493557) (lf 134702859493557)) (node (lf 974871) (lf 90169885884436) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 129756331606096) (lf 2007157) (lf 2007157))) (node (node (lf 116560313360516) (lf 1080976073842098252) (lf 116560313360516) (lf 116560313360516)) (node (lf 138551351550132) (lf 1008922871206674504) (lf 138551351550132) (lf 138551351550132)) (node (lf 15101305037) (lf 127555698163816) (lf 15101305037) (lf 15101305037)) (lf 1040507)) (node (node (lf 8486322021408760414342) (lf 112161460944936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035941177349128326) (lf 738665108900970504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944167) (lf 1044926379994775590) (lf 7449944167) (lf 7449944167)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 7449600015) (lf 136355548954736) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192777) (lf 129751768203276) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 12349489202) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 13087703092) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11437260579116744491030) (lf 954857684640268332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385289) (lf 846774596413046804) (lf 5973385289) (lf 5973385289)) (lf 136905641205973)) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 122608164110348) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 16375873652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139105067245757)) (node (node (lf 128104447402149) (lf 131952938975276) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 855785093397463048) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 129753513033766) (lf 66527500509225) (lf 66527500509225)) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672337) (lf 954857684640038942) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322190992) (lf 828755799454334990) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1144045712696983758) (lf 13960151120) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398537) (lf 15033983072) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 9150449850652492824628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 9003056024455457079316) (lf 1007709) (lf 1007709)) (lf 8523800631)) (node (node (lf 123158188531856) (lf 774698303697960976) (lf 123158188531856) (lf 123158188531856)) (node (lf 21475369022) (lf 14161362986) (lf 21475369022) (lf 21475369022)) (node (lf 1876163) (lf 882795691481890852) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718)) (node (node (lf 94569476931722) (lf 12214403126) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082829) (lf 7010402336126691033100) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621465768) (lf 882808892466692138) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 130304812884139) (lf 14227767368) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644899552838074382) (lf 91268860657676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 11945787440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460461703204) (lf 1080980466318344222) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8117540287063797563540) (lf 87970862727188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 129755123646526) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 1135014320561684532) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780456) (lf 1144019866924679232) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056395) (lf 1098971778305130538) (lf 2056395) (lf 2056395)) (lf 136905641238713)) (node (node (lf 8412526040113757855906) (lf 13825064990) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 78074452492296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 104464611000356) (lf 7852564517) (lf 7852564517)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 4228259879) (lf 136353267253326) (lf 4228259879) (lf 4228259879)) (node (lf 53331750412361) (lf 1062950676525318156) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 936856480001851440) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 918841536031588368) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 8265069178910537269288) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777863) (lf 8707610881700160389140) (lf 1777863) (lf 1777863)) (node (lf 66528305913909) (lf 134155988795496) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 450583) (lf 1008922877850550356) (lf 450583) (lf 450583)) (node (lf 4362592311) (lf 8855446073854818779212) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 129754989854828) (lf 16980353229) (lf 16980353229)) (lf 17114816755)) (node (node (lf 22542605918217) (lf 131952670539816) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 90169080578056) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 7010564480006927826982) (lf 15638257863) (lf 15638257863)) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 7583703085) (lf 139654620758136) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 828743704826249230) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 12617924658) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 13087801408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091763) (lf 7600977387255553949740) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 1062950677062189076) (lf 8120967257) (lf 8120967257)) (lf 139104664461493)) (node (node (lf 10403070090) (lf 98965710602256) (lf 10403070090) (lf 10403070090)) (node (lf 4228309023) (lf 116009215361044) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 8560036937906308562980) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139104664395965)) (node (node (lf 101716168319113) (lf 100067638165556) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 12349145096) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 855777391849898026) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391797))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446929) (lf 819754091852234782) (lf 62126769446929) (lf 62126769446929)) (node (lf 696403) (lf 801718802353356814) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 1099008063799459948) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417992845) (lf 16913031292) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651826838) (lf 9371873829932193398836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 765702107344224292) (lf 679963) (lf 679963)) (lf 16712130743)) (node (node (lf 1368227) (lf 9371720687753653223440) (lf 1368227) (lf 1368227)) (node (lf 106115691421881) (lf 1826864) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892547) (lf 846774597486788644) (lf 1892547) (lf 1892547)) (lf 1148555360443678942)) (node (node (lf 128654337392778) (lf 123157516910646) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323533) (lf 6567707499954620760076) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255283307) (lf 1071960076816597034) (lf 8255283307) (lf 8255283307)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 16912449608) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 7010528436916257636364) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 129754720993328) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 1144037459110920222) (lf 134702591025331) (lf 134702591025331)) (node (lf 778329) (lf 855771900063236116) (lf 778329) (lf 778329)) (node (lf 132507124957392) (lf 8707800059272789360708) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 1414197357364789290) (lf 9150539929242110165056) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1810525) (lf 129753110380592) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 1368103) (lf 16643981342) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 9002677715489687502856) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241477) (lf 6567806593440074252326) (lf 15638241477) (lf 15638241477)) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 7449600049) (lf 131955623329876) (lf 7449600049) (lf 7449600049)) (node (lf 53331750412305) (lf 7231979437793722482700) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 15570108464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 1144021517400522768) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 6936804533563976614036) (lf 9371900844932887904296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728663) (lf 7010528441314304147476) (lf 1728663) (lf 1728663)) (lf 139104933028083)) (node (node (lf 100065692762246) (lf 1080987068958376032) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592311) (lf 9371954912317672259668) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 1062957274937262148) (lf 778271) (lf 778271)) (lf 68727732084845)) (node (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 846770197561163784) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 12349390886) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 4362477585) (lf 1008898681950502942) (lf 4362477585) (lf 4362477585)) (node (lf 132506252353743) (lf 87970460073998) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 107764757495876) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 13691543628) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 8855364991469339918380) (lf 105015777091735) (lf 105015777091735)) (node (lf 991321) (lf 855787293226024980) (lf 991321) (lf 991321)) (lf 9298276040563618382004)) (node (node (lf 10551960982613777367054) (lf 112159850332176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 116010423418930) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976446263456) (lf 846770199440212004) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139548161054572732)) (node (node (lf 828755251310133384) (lf 113261777895476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 7674728314962298044424) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 828760199379959850) (lf 136905372803301) (lf 136905372803301)) (lf 3473719))) (node (node (node (lf 92368641532036) (lf 3408249) (lf 92368641532036) (lf 92368641532036)) (node (lf 133602945179827) (lf 864791188308672542) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728659) (lf 882783596853985294) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 882809993186279486) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114909770817679) (lf 13086818334) (lf 114909770817679) (lf 114909770817679)) (node (lf 136901614297269) (lf 9150666023434607001652) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 1062939682751217700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783927)) (node (node (lf 29140078370853) (lf 954842291477479440) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305118368) (lf 1827004) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 1044936279626416164) (lf 1990851) (lf 1990851)) (lf 9408965512754617893054)) (node (node (lf 59926672416811) (lf 139650191573046) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 765699906978791436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 104465013653546) (lf 15906726091) (lf 15906726091)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 123158187999296) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 6272631652368769122316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033287691) (lf 3539321) (lf 5033287691) (lf 5033287691)) (node (lf 1089970077883973778) (lf 1144014369366392862) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762089264516544363790356) (lf 12349194254) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 13154877508) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 720655664502898824) (lf 810742501865848876) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184565) (lf 9371873831031705026614) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 11141382182) (lf 1810587) (lf 1810587)) (lf 1693419988264583272)) (node (node (lf 99517413531813) (lf 11274616862) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 5460866824533992112136) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 882808892064038948) (lf 7315726437) (lf 7315726437)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 131955086458956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125265038) (lf 103363488645132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 107764756545584) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270329483274) (lf 10939924496) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134702322573477) (lf 9371756729744811786280) (lf 134702322573477) (lf 134702322573477)) (node (lf 778263) (lf 10738630676) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 8707908152260916215888) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 131954482479176) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472877) (lf 9372026958916594040896) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389369941) (lf 855781796473192498) (lf 8389369941) (lf 8389369941)) (lf 2056315)) (node (node (lf 819747502366670982) (lf 100066832859176) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 10738532360) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 101166210220070) (lf 16443547845) (lf 16443547845)) (lf 3490065))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 7449436175) (lf 136354475212896) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192781) (lf 107761535320076) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 1062950679075455026) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789811215) (lf 11544059948) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424645268) (lf 9371765739143089799212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002143725928598) (lf 1098959680723877908) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104933028069)) (node (node (lf 1261056275651919880) (lf 1144046259834699888) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823350956063) (lf 9298240000213807661152) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1099008062188847212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347548)) (node (node (lf 10920940892388331929608) (lf 113261241024556) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485861384) (lf 9127198728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 114360350015526) (lf 66528037642313) (lf 66528037642313)) (lf 3227941))) (node (node (node (lf 4899086345) (lf 3244397) (lf 4899086345) (lf 4899086345)) (node (lf 62125695672361) (lf 94562832187422) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 828753600431046670) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796814) (lf 1044942878038360132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175837705) (lf 14228414548) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322675) (lf 9372062976718496792620) (lf 135802505322675) (lf 135802505322675)) (node (lf 778333) (lf 107762072190996) (lf 778333) (lf 778333)) (lf 8523817079)) (node (node (lf 15033958561) (lf 136349106503696) (lf 15033958561) (lf 15033958561)) (node (lf 1581121) (lf 1004407181648838694) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 101166076002340) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014)) (node (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 134149546344456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063144) (lf 1062950678538584106) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 139650862661696) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 8707601870102859120652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 855781789896425520) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 136347495497758) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 114358739402766) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 15973449838) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155217544) (lf 1135014320024813612) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9150449853405433594024) (lf 9371954895824997842998) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1728715) (lf 882798996190953514) (lf 1728715) (lf 1728715)) (lf 1693419988130267224)) (node (node (lf 99517413499013) (lf 12885426206) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1071960076413943844) (lf 7315693637) (lf 7315693637)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 4228259883) (lf 116562057658446) (lf 4228259883) (lf 4228259883)) (node (lf 53331750412365) (lf 97865930522636) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 882809985133166640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 878300893047848976) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973625493) (lf 954855485617012776) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038938879508502) (lf 828753600833699860) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415221) (lf 130855843250256) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 1117004870861127756) (lf 1237015) (lf 1237015)) (node (lf 138551351550124) (lf 1080980466318344264) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980386013) (lf 129754721419372) (lf 16980386013) (lf 16980386013)) (lf 17114833147)) (node (node (lf 1035927981061849222) (lf 113260972589096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 828752500516749320) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 11140464678) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 138554572243056) (lf 3288703017) (lf 3288703017)) (node (lf 53331750363153) (lf 130851279847436) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 855787295239290930) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113809185431691) (lf 12215148598) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544503578662) (lf 1008900880974020652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901717) (lf 7010564470111323176980) (lf 8120901717) (lf 8120901717)) (lf 136905641205941)) (node (node (lf 2080595987) (lf 9663922192) (lf 2080595987) (lf 2080595987)) (node (lf 516127) (lf 122605076348942) (lf 516127) (lf 516127)) (node (lf 1585320401457315920) (lf 747687701318516772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139105067180221)) (node (node (lf 101716168335497) (lf 136350985551916) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 882806691161735176) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 801734195516145706) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416572945) (lf 1080958476085461022) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906966672) (lf 846770197963816974) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 1062977067757174888) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 16107724912) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 9298023803242437673012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 127553281785876) (lf 761883) (lf 761883)) (lf 16712130803)) (node (node (lf 303139) (lf 7822176171160722800656) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 14966816816) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 1044925280483147812) (lf 1876131) (lf 1876131)) (lf 140204578889967)) (node (node (lf 128654404575394) (lf 112162400469046) (lf 128654404575394) (lf 128654404575394)) (node (lf 130305886871693) (lf 7231763265011608305676) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621449384) (lf 936852087995236394) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 15033172040) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 765688905688498188) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 12617973808) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460461703188) (lf 1117009263874179102) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003002018649834406036) (lf 801728704534691860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 130854635290686) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403094675) (lf 107215269199936) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120764072) (lf 9150512907644345892928) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1663131) (lf 11409817642) (lf 1663131) (lf 1663131)) (lf 136905641107641)) (node (node (lf 8412490009117514285188) (lf 14227767326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 720657313366704136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 127554355527716) (lf 6778560549) (lf 6778560549)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 3288653839) (lf 138552290541646) (lf 3288653839) (lf 3288653839)) (node (lf 62127843434569) (lf 12349177868) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 1044942872669356080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774698310208405636) (lf 1008913528579162128) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460773) (lf 9150512894450206359592) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023641) (lf 8781397857995132813332) (lf 2023641) (lf 2023641)) (node (lf 68727329300533) (lf 134156257230956) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691241495) (lf 1080980471888609364) (lf 3691241495) (lf 3691241495)) (node (lf 532543) (lf 8855392031758801862734) (lf 532543) (lf 532543)) (node (lf 794719) (lf 1540256) (lf 794719) (lf 794719)) (lf 17114816747)) (node (node (lf 57727112241189) (lf 136350717116456) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 747672308155727880) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 936849888703545382) (lf 15638257831) (lf 15638257831)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 4362477609) (lf 139654889193596) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573325) (lf 8781316789903305113614) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 104465550524466) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113259362508938) (lf 1335368) (lf 113259362508938) (lf 113259362508938)) (node (lf 101717107957927) (lf 8265060173910305767468) (lf 101717107957927) (lf 101717107957927)) (node (lf 794713) (lf 1071957876316946452) (lf 794713) (lf 794713)) (lf 139104664330421)) (node (node (lf 10551960965571011592206) (lf 100065222246416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 122606285127700) (lf 8523341879) (lf 8523341879)) (node (lf 8302034753247350751392) (lf 91270471270436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139104127525053)) (node (node (lf 128105521160357) (lf 105565196386356) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 855787292420718600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 1062942977795948586) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))) (node (node (node (lf 756683911430455428) (lf 3309941) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91882494649641645356941328) (lf 918833285130780702) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1745107) (lf 101164599607310) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 15839199340) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697059469) (lf 17046986878) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007691) (lf 90170691289124) (lf 1007691) (lf 1007691)) (lf 17114783987)) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 106115691421857) (lf 1540179) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892515) (lf 8707664933691781955620) (lf 1892515) (lf 1892515)) (lf 1148555360443547838)) (node (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7231790286609372577804) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 1098981674580869162) (lf 7315742763) (lf 7315742763)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 17046683720) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 8707628891700623392780) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623227781164) (lf 130854232637488) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996995749) (lf 1117024657037197342) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 882793497827508244) (lf 729159) (lf 729159)) (node (lf 132506990739664) (lf 114362363281476) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5704687637) (lf 1135014321366990912) (lf 5704687637) (lf 5704687637)) (node (lf 1414197357364789274) (lf 9298113881832055013440) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 6510321749) (lf 130852622024752) (lf 6510321749) (lf 6510321749)) (lf 1121531563521802424)) (node (node (lf 3691323431) (lf 16912449566) (lf 3691323431) (lf 3691323431)) (node (lf 1026932878448541828) (lf 81372987424776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 828755801064947750) (lf 15638241445) (lf 15638241445)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 7449485327) (lf 136353669906516) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434513) (lf 8707718963693170966540) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127393965) (lf 15838576688) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 1335326) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 9150593959243499175976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023647) (lf 101165002260500) (lf 2023647) (lf 2023647)) (lf 136905641320661)) (node (node (lf 1543675913) (lf 1117015865977405536) (lf 1543675913) (lf 1543675913)) (node (lf 35738356211743) (lf 9150666041026793046100) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 13154648132) (lf 1843423) (lf 1843423)) (lf 14020088513050675347548)) (node (node (lf 26940786647049) (lf 100067101294636) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 101164196954120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 855787294433984550) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 1080956277062172702) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573265) (lf 1071944681774759950) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735759) (lf 129754990051436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9346855575561) (lf 13690830915) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 8265096202707324796972) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1098981673104474132) (lf 15101272277) (lf 15101272277)) (lf 9150688575524852891828)) (node (node (lf 86441664369572064459407374) (lf 113259361976336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886466742) (lf 122607493185586) (lf 12886466742) (lf 12886466742)) (node (lf 843877) (lf 7010528450110397169700) (lf 843877) (lf 843877)) (lf 1139548160517701820)) (node (node (lf 1044936279962468516) (lf 116560312827956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 107761266884616) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 846774597889441834) (lf 132506789388457) (lf 132506789388457)) (lf 3506487))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 133602810945683) (lf 927841584031383582) (lf 133602810945683) (lf 133602810945683)) (node (lf 1744981) (lf 1062927584633159694) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1044939579771912254) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520417976457) (lf 819747502097350696) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115288719529) (lf 9371810780636921724982) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 11007164452) (lf 1827037) (lf 1827037)) (lf 16577781943)) (node (node (lf 88253503491431971867082756) (lf 1080943082922901520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 1071979319612260414) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 1062950678135930916) (lf 1990819) (lf 1990819)) (lf 3162371)) (node (node (lf 24741897609229) (lf 12885491776) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 87970325856268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 107763548586026) (lf 15906726059) (lf 15906726059)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 131954281152576) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 738667307924226060) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 134151828045866) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 1144019866924613662) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 12617629710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 13960183888) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936828446616682632) (lf 918841537910636588) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136901614280873) (lf 8265096208204882935862) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827019) (lf 93469226172458) (lf 1827019) (lf 1827019)) (lf 1693419988264583256)) (node (node (lf 95119098552453) (lf 11543085086) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 720652915320127496) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 936852087592583204) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 855760899175481356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 127555966140464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270128132100) (lf 13087408144) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 819747495990444072) (lf 103916265447589) (lf 103916265447589)) (node (lf 974919) (lf 828752501322055700) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 8781695128555888640080) (lf 16846315699) (lf 16846315699))) (node (node (lf 116560313360530) (lf 136352529055816) (lf 116560313360530) (lf 116560313360530)) (node (lf 139100905971885) (lf 9298276011418640646208) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369933) (lf 11946688562) (lf 8389369933) (lf 8389369933)) (lf 8523849851)) (node (node (lf 1035927981128999074) (lf 105564391079976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503843527) (lf 6125057697579801018376) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 103365233475622) (lf 16443547813) (lf 16443547813)) (lf 3293461))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 7449600039) (lf 138553498501216) (lf 7449600039) (lf 7449600039)) (node (lf 53331750395921) (lf 114358605185036) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 1071957878330212402) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5301739535) (lf 13087637548) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 918828887084433452) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9932505108) (lf 1777753) (lf 1777753)) (lf 139104933028053)) (node (node (lf 153937533648904) (lf 1135043458626453624) (lf 153937533648904) (lf 153937533648904)) (node (lf 516151) (lf 9372026976508780085344) (lf 516151) (lf 516151)) (node (lf 12986944728738600517712) (lf 15839002732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436585663037532)) (node (node (lf 101716168335525) (lf 116559775957036) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 97865662087176) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737416605713) (lf 918828887084204062) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 8707610878401625505806) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374734) (lf 13154844740) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44531361882121) (lf 14228676692) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 7822239241346715402292) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 9002947938064399990804) (lf 761939) (lf 761939)) (lf 8121147447)) (node (node (lf 123158188531856) (lf 138548129792016) (lf 123158188531856) (lf 123158188531856)) (node (lf 175926223028272) (lf 122608164356138) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 103365099257892) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102)) (node (node (lf 368683) (lf 139650057355316) (lf 368683) (lf 368683)) (node (lf 100344827939109294114947084) (lf 720654015100207116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461608) (lf 1098979475557613610) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 13690830920) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 90169349013516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 882803388063301680) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412501) (lf 954876376337989662) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 8781713106670514438158) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 16376103028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 954870335466537012) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780468) (lf 1116998268757803072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056403) (lf 1044928582776586282) (lf 2056403) (lf 2056403)) (lf 136905775554745)) (node (node (lf 125906229502117) (lf 589854) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 720654014831771656) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1098981674178215972) (lf 7315693605) (lf 7315693605)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 3288686607) (lf 123159127523406) (lf 3288686607) (lf 3288686607)) (node (lf 62127843434573) (lf 103366442188812) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 1071961172301299760) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 878307490117713936) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 1008898681950765096) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 7231871355800711905300) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 134154378182736) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 188435) (lf 1135019269370642508) (lf 188435) (lf 188435)) (node (lf 138551150149804) (lf 1117009263874179144) (lf 138551150149804) (lf 138551150149804)) (node (lf 14832804045) (lf 134152767930484) (lf 14832804045) (lf 14832804045)) (lf 16980599027)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 846766899026231304) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 828760199111524390) (lf 16040927463) (lf 16040927463)) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 4362477613) (lf 139654083887216) (lf 4362477613) (lf 4362477613)) (node (lf 62127843385361) (lf 134149814779916) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523751535) (lf 1071960077353467954) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174434898054) (lf 13087719478) (lf 79174434898054) (lf 79174434898054)) (node (lf 11437512784544503578646) (lf 1080958476085690412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729173) (lf 97866467393556) (lf 729173) (lf 729173)) (lf 136905641074869)) (node (node (lf 2080595979) (lf 92368640737296) (lf 2080595979) (lf 2080595979)) (node (lf 1040447) (lf 1004407180038225934) (lf 1040447) (lf 1040447)) (node (lf 123709890896033) (lf 828753601907441700) (lf 123709890896033) (lf 123709890896033)) (lf 139104664527069)) (node (node (lf 128105521160359) (lf 138550008840236) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 1044936277747367944) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 101166478655530) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446953) (lf 1116987273641295902) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670224) (lf 7231889366900686536718) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946281) (lf 1099005864776204392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605750792) (lf 16644595832) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653869361651925142) (lf 1008905279020531764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 129752305074196) (lf 680011) (lf 680011)) (lf 17114800375)) (node (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 175926223028272) (lf 122608297689136) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 11006246948) (lf 1925351) (lf 1925351)) (lf 140204578824383)) (node (node (lf 1053936882281627786) (lf 113261912113206) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323589) (lf 8781289767206029213708) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 1044938479052324906) (lf 1925227) (lf 1925227)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 16107044936) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 828755799320117260) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016382146554406048989228) (lf 104465953177648) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447603) (lf 1144030862041055262) (lf 103916265447603) (lf 103916265447603)) (node (lf 9002984002601856041108) (lf 101165808386068) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 134153170223166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 4228276267) (lf 9298086860234290741312) (lf 4228276267) (lf 4228276267)) (node (lf 2056347) (lf 12349341744) (lf 2056347) (lf 2056347)) (lf 136904835801273)) (node (node (lf 8412526037914533249156) (lf 15033171998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 828743704423596040) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 129753378816036) (lf 15906709733) (lf 15906709733)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 7449485351) (lf 139651802185806) (lf 7449485351) (lf 7449485351)) (node (lf 44535523123217) (lf 1062952875548573708) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 13153894448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 1080971122617221136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460757) (lf 8265096200508301541416) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777815) (lf 91269397528596) (lf 1777815) (lf 1777815)) (lf 68727329169461)) (node (node (lf 12282159251) (lf 1117009268907638868) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 9371900865823608832078) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 12751994942) (lf 778319) (lf 778319)) (lf 1144052860663513322)) (node (node (lf 26940786663433) (lf 138549740404776) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 828753600028393480) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1044936279760633894) (lf 16577847527) (lf 16577847527)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 3288670225) (lf 810740295393411102) (lf 3288670225) (lf 3288670225)) (node (lf 132505178595533) (lf 747685508603494414) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 129754318340146) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113259362508934) (lf 1597512) (lf 113259362508934) (lf 113259362508934)) (node (lf 135802102669491) (lf 7822347323339725979692) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 1098979474081218580) (lf 8120901705) (lf 8120901705)) (lf 9298276040563618513108)) (node (node (lf 10551960982613777399830) (lf 105562780467216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216672799) (lf 116009483894820) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 765702099828031524) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054703836)) (node (node (lf 128104447385737) (lf 12080185396) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 12617580552) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1098971775351783466) (lf 132506789404841) (lf 132506789404841)) (lf 3408183))) (node (node (node (lf 92368171745412) (lf 3252619) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 927840484519739422) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 103363622862862) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 15973417070) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520417992841) (lf 17047249022) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115288719541) (lf 9371900851529957670964) (lf 106115288719541) (lf 106115288719541)) (node (lf 614427) (lf 101166076919844) (lf 614427) (lf 614427)) (lf 16577880247)) (node (node (lf 1466531) (lf 9298023783451228373008) (lf 1466531) (lf 1466531)) (node (lf 106115691389089) (lf 1728700) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990891) (lf 97867541135396) (lf 1990891) (lf 1990891)) (lf 1148555359906676926)) (node (node (lf 26941055131685) (lf 136351656640566) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 81373255860236) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 12617859114) (lf 16040960235) (lf 16040960235)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 113263388508236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125297862) (lf 9002776796880513089548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 134152767569968) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996995733) (lf 9150359772062875484200) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 1044923084413141012) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 127556503011396) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 112163272884296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414197357364723738) (lf 9371954901322555981888) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 6510321741) (lf 1310768) (lf 6510321741) (lf 6510321741)) (lf 9187586568371679461560)) (node (node (lf 100616656707719) (lf 17046683678) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 765699906710355976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 846770199574429734) (lf 16443613413) (lf 16443613413)) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 4228210727) (lf 138552693194836) (lf 4228210727) (lf 4228210727)) (node (lf 53331750395977) (lf 104463000387596) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 15972810800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891648401540) (lf 1597470) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759956) (lf 9371954888128416448552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023623) (lf 855765297221992468) (lf 2023623) (lf 2023623)) (lf 136905641320629)) (node (node (lf 153933104447496) (lf 1135030264486920288) (lf 153933104447496) (lf 153933104447496)) (node (lf 69823350956087) (lf 9298276022413756923988) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 1044949473497514064) (lf 1827023) (lf 1827023)) (lf 1711436586065756268)) (node (node (lf 57727649128485) (lf 105564659515436) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 103363220209672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 882808892198256678) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 7583703057) (lf 1116985074618007582) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 10738581518) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 134153036562548) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 13691805772) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 12617678868) (lf 16711885013) (lf 16711885013)) (lf 9298262528114529304756)) (node (node (lf 123708011454609) (lf 116557896908816) (lf 123708011454609) (lf 123708011454609)) (node (lf 139650863194294) (lf 122608298491966) (lf 139650863194294) (lf 139650863194294)) (node (lf 876645) (lf 8707628904894762926116) (lf 876645) (lf 876645)) (lf 1139544861982818492)) (node (node (lf 1044928033423917192) (lf 123157382692916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 114358336749576) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 7010564482205951082538) (lf 136904835899561) (lf 136904835899561)) (lf 3522871))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 819754100241744018) (lf 954863182198259742) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 51132995510293) (lf 9529851918) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992464) (lf 1062953978281427006) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697043081) (lf 878301994170105896) (lf 114908697043081) (lf 114908697043081)) (node (lf 136902151184567) (lf 7822347328837284118582) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 765703206855852070) (lf 1810643) (lf 1810643)) (lf 2039929)) (node (node (lf 88255274378863047984037892) (lf 1134986279256653840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304800) (lf 14161526846) (lf 106115624304800) (lf 106115624304800)) (node (lf 1597603) (lf 1098979475154960420) (lf 1597603) (lf 1597603)) (lf 3293443)) (node (node (lf 59926403964965) (lf 112163071557696) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 882793497290637324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 114360618450986) (lf 16846282987) (lf 16846282987)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 136352327729216) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 846766899294666764) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 101167015542832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 116553870278686) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 104463134605326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 15570796648) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936836693155233932) (lf 1080971124496269356) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136902151184553) (lf 9150539923744552026166) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056415) (lf 101166479573034) (lf 2056415) (lf 2056415)) (lf 13872496543863466164312)) (node (node (lf 125905692598437) (lf 12080021534) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7010393326728413020168) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1044938478649671716) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 138552156323916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 1062926485121531916) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 129754989428784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270329483268) (lf 107212047630352) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103916265447573) (lf 918826688061177896) (lf 103916265447573) (lf 103916265447573)) (node (lf 581655) (lf 846766899831537684) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 127557308317776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 138551552344136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565801316524) (lf 9372062987713613070400) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305045) (lf 114361558630480) (lf 15101305045) (lf 15101305045)) (lf 1024123)) (node (node (lf 1035920284480454790) (lf 11274879016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165191) (lf 6272631650169745866760) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 855775192826642470) (lf 15369543845) (lf 15369543845)) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 7449403407) (lf 139653010145376) (lf 7449403407) (lf 7449403407)) (node (lf 62127843418129) (lf 127552744914956) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007367613317292) (lf 1098979476094484530) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5301854223) (lf 12080930868) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680295) (lf 927836086473392172) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 828760197903564820) (lf 6510288981) (lf 6510288981)) (lf 139104933028021)) (node (node (lf 153937533632520) (lf 1144050657881211000) (lf 153937533632520) (lf 153937533632520)) (node (lf 4228309023) (lf 103363220496392) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 15973220462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139105067245805)) (node (node (lf 92919941079177) (lf 123156845821996) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 103366442156040) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 8781713119864653971494) (lf 62129453998121) (lf 62129453998121)) (lf 3326245))) (node (node (node (lf 4899282953) (lf 3342701) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446957) (lf 927836086473162782) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 91268994875406) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144046262788341966) (lf 1044949475108126800) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44533509398541) (lf 15033720928) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802505322663) (lf 7822284277342989189172) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 8781695095570539806740) (lf 761931) (lf 761931)) (lf 8523800679)) (node (node (lf 123158188531856) (lf 139647641436176) (lf 123158188531856) (lf 123158188531856)) (node (lf 175926223028272) (lf 1071979318270083114) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 855774093315014692) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550)) (node (node (lf 3020251147) (lf 105565330604086) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323595) (lf 6124958620587021942796) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020816129425576) (lf 12349423658) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 13825065032) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 8781397853597086302220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 1062947375842476080) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 1008922871206674462) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 765699907515662356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 127556100358206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422773267) (lf 1116999922052169780) (lf 3422773267) (lf 3422773267)) (node (lf 1116994424628740264) (lf 1135012667535720512) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1728667) (lf 1062942981286101034) (lf 1728667) (lf 1728667)) (lf 136905641238745)) (node (node (lf 6641602578041397330052) (lf 13690830878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 828740405888663560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 12617809956) (lf 7852564549) (lf 7852564549)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 7449485355) (lf 131955220676686) (lf 7449485355) (lf 7449485355)) (node (lf 44535523155985) (lf 1044936278015803404) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091597) (lf 12751192112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552868493) (lf 107212047974416) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 1144006672785145896) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827033) (lf 8560036929110215540756) (lf 1827033) (lf 1827033)) (node (lf 68727597867061) (lf 129757942218856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 253975) (lf 1008919579315667022) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 1144030862041055304) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1507488) (lf 16980353237) (lf 16980353237)) (lf 16980599019)) (node (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 8560027915313891016712) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 846774597621006374) (lf 16577798375) (lf 16577798375)) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 3288702993) (lf 138555109113976) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192721) (lf 720657313769357326) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 1098981675117740082) (lf 7584211023) (lf 7584211023))) (node (node (lf 927820697673220230) (lf 12886237248) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512784544503480342) (lf 1116987273641525292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 103366442254356) (lf 6510288969) (lf 6510288969)) (lf 139104664461525)) (node (node (lf 253979) (lf 94567664025616) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 1071979316391034894) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 846768000416923684) (lf 123709622460577) (lf 123709622460577)) (lf 139104664527037)) (node (node (lf 128104447402121) (lf 139649520484396) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 1098979473275912200) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 103365501911082) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309873))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 1144008871808172062) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898653840) (lf 93468018163726) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856946257) (lf 15570763880) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 16912769148) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 9371864822732938641460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 134150351650836) (lf 1007699) (lf 1007699)) (lf 16712130791)) (node (node (lf 1351843) (lf 7600833256674315042832) (lf 1351843) (lf 1351843)) (node (lf 21475369008) (lf 130856849883184) (lf 21475369008) (lf 21475369008)) (node (lf 1990887) (lf 828760198977306660) (lf 1990887) (lf 1990887)) (lf 140204310388927)) (node (node (lf 1053936882281627786) (lf 116560447045686) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724033677) (lf 720657313635139596) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1062952877561839658) (lf 7449976939) (lf 7449976939)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 16643981384) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 846770197829599244) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630434348) (lf 127555697705008) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1080987063388209182) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 103364831641620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990160) (lf 8560226106682844512324) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7748434236364146507923) (lf 954870336271843392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371210584090) (lf 9371873836529263165504) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 9224371956932425629850) (lf 114359947362352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1121531563521933528)) (node (node (lf 8412526040113556504708) (lf 16107044894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 8559955857719852957704) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443580645) (lf 134151425392676) (lf 16443580645) (lf 16443580645)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (node (lf 4228259855) (lf 123159530176596) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192783) (lf 12617613324) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 13959299120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046280383705464964) (lf 1135014318145765392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 9150539916047970631720) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023635) (lf 828755799856988180) (lf 2023635) (lf 2023635)) (lf 112434676543674628493180980)) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 9150593983432754987092) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 936856485370658884) (lf 1040479) (lf 1040479)) (lf 2072701)) (node (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8560036922513145774088) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1098979475289178150) (lf 16040911047) (lf 16040911047)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 92363808899102) (lf 7583703081) (lf 7583703081)) (node (lf 114912858316945) (lf 765699907113009166) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 134152364916786) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113259295359110) (lf 13690830883) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015777091751) (lf 8265069181109560524844) (lf 105015777091751) (lf 105015777091751)) (node (lf 729161) (lf 12349243412) (lf 729161) (lf 729161)) (lf 9298276040563618513076)) (node (node (lf 10551960982613777399822) (lf 9664266256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 122606553661476) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 6567806592340562624548) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548161054703804)) (node (node (lf 128105521160329) (lf 112162266251316) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162635) (lf 104462731952136) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835915945) (lf 11408900138) (lf 136904835915945) (lf 136904835915945)) (lf 3424567))) (node (node (node (lf 92368641532038) (lf 3375481) (lf 92368641532038) (lf 92368641532038)) (node (lf 3691421747) (lf 954862082686615582) (lf 3691421747) (lf 3691421747)) (node (lf 1990867) (lf 855761998687109134) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 16376070260) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059465) (lf 94568939094046) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107974313) (lf 9150593965840568942644) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007643) (lf 103365100175396) (lf 1007643) (lf 1007643)) (lf 17114783975)) (node (node (lf 1351717) (lf 9371810759746200797200) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 1540191) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925315) (lf 103366442385444) (lf 1925315) (lf 1925315)) (lf 1148553160883421374)) (node (node (lf 26941055131661) (lf 138550679928886) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 738678309214519308) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 8707718980185845383210) (lf 16846266603) (lf 16846266603)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674276) (lf 116561923440716) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8191291231262545068174) (lf 93467883945996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1507376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859460787) (lf 8264952085320225423400) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 1062937482922655764) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 129755526299716) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283269) (lf 116561319460936) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115557138605) (lf 9150666030031676768320) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389402717) (lf 101167016443954) (lf 8389402717) (lf 8389402717)) (lf 1121531562716496056)) (node (node (lf 127005875314855) (lf 94569274638376) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 87970057420808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 93469628776486) (lf 15906676933) (lf 15906676933)) (lf 3440913))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 2886000655) (lf 139652204838996) (lf 2886000655) (lf 2886000655)) (node (lf 62127843418185) (lf 7674728317161321299980) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 16375513136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 9372062974519473537064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1630359) (lf 882786895388868628) (lf 1630359) (lf 1630359)) (lf 139104664576213)) (node (node (lf 1261056275651919880) (lf 1117024662070427760) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592287) (lf 9372062998708729348180) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 13959954512) (lf 2089183) (lf 2089183)) (lf 1711436586065756252)) (node (node (lf 57727112224777) (lf 11543314476) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 855758700152225800) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 12617826342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 810742494416699422) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 6272631653468280750094) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 1540280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854089) (lf 13825761358) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841255) (lf 9150666019036560490540) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 7674728321559367811092) (lf 16711950553) (lf 16711950553)) (lf 9298276040562678857908)) (node (node (lf 12886220944) (lf 123154966773776) (lf 12886220944) (lf 12886220944)) (node (lf 17047224511) (lf 122608164306980) (lf 17047224511) (lf 17047224511)) (node (lf 876647) (lf 93469494558756) (lf 876647) (lf 876647)) (lf 2089087)) (node (node (lf 1044936279962468488) (lf 131953475846196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 127552476479496) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 8707664936990316838954) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))) (node (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177462849698) (lf 1008906378532012062) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327135043605) (lf 846774596010393614) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 1098982775300456510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 114909770817677) (lf 107213658587176) (lf 114909770817677) (lf 114909770817677)) (node (lf 136901614297257) (lf 8265069186607118663734) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810635) (lf 91270202916902) (lf 1810635) (lf 1810635)) (lf 66528440393833)) (node (node (lf 88255274414891845003001860) (lf 9298077826646756917264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624272032) (lf 14966833214) (lf 106115624272032) (lf 106115624272032)) (node (lf 8929278100447367282850) (lf 12349374500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 59926403964941) (lf 113262583201856) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 1062937482385784844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 127554758180906) (lf 16040943819) (lf 16040943819)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p34990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef280ac3530ec5404e43e87d6a02321243d5c87d0f55403e37786eb0afd3d7e7af8154a01b1ca47d54fb78fd61fcc44b884f0f6621340aa84eb0a8d3eae19e8fab1f6d3d6e7ad8894a017096468e5009846a0b3a803c131068e40127e3c533029e15144228897025e0d2c7e34fc99f921eca802c4d30a66053c7f58154a007105c33150018e661cc42bf4fff8082048400c80ba9ffb11dc39886a69ff711cc29684929ff311cc24945498a3e14cc3f5884511120dac2a486790e813fde3f987bb02ad3fd62ca863e9fe7096c1b74ff18c161d12247c473091d3fbe427884c9fdb045413e4feb9db605027f4c12f1f3101e65e1807780ee001c03c4fe78a561d627f2c25906d53dce2ec8f729fc71ecc44b8fe18fd60daa794c5ad0b2a3ca27efc539018205627eec49f0a8d3f6e13b8e509fb31af4365857e9f9b1bb429f86b90d861cac7e64fd7829e3f5629c834b02a93f3e16283471f9d3e3e28f8f8e9fa7211c446888b1fa31c9c39f4fcf850e09fc13b8e4a9f9b1dc47e5c6530cae15fa7bec5371ef93f2644b88449f8f1ecc0aa4fc58dc21c7a7bec547108a225c3d988951ef93e9629b8fa49f5f14ec7d74f81899a11c47c047dd8fee1f727e1cec51f830da47dfc84d109e1fca413c471099a04bc08d81410f4e1ea444b888d0f66209c0aa84eb09093e2628d8f889f7b21147ddc89711293ee6298862f0eb53ede29b86e9067a1d8a7c4c11b1f113ed64228ec49f6714dc37483550ec53ec626985469f5f137429385549f5b1d8c7d5c895112e3ea63f583689f4f19343b24fa58a3e3d5c7c3888b093a223442385469f47053c3938539026609dc1a3831b0fc222343da81549f430d147294f798a763de27cfc25b06d53e76771873e9f3722344454f998a720cd40a781549f2f20b442788910e7d3e561e18f93904e3e4644688049f1f1c9c7c6c73f1f173b8c762482990fa20a27c4c471098e12147728ec49f0f14dc3928f570ec63e164458f83911a22627c0c48502823dfe413888d0f513df60aa84a90ec53dee413888d0f693de626f8f669eef16b43b84f758e7e151c771cee311153dce376853f0ba615fc39986530ee13dc606180ec9edf11cc3648f6d9dce15fa7b5c6b90d8615fa3ddc84f0f753da6378871a9ecf14ac2aa4f6589821c6a7b1c7051ec3213442788809ebf0da47aec7b31eb7225c3f54f598a7e1bb43b94f578e4a1cfa323c53b0c8d3d563768f538d9a3cfe26e871a82fb00dc0be4f2789b20512390c0891df916f62de85bb09850c2e0b885bd1e4d0b760b8830b05ba130c2de8f3e861705c40d2830b0dde1c827a8c04101753d3e44087af909e1eba7a6c5a3091a1b7a107c5950bc507be0b98089041e07ba7a5c5fb0112084c0f74f498e9e167432240bd8126145a05cc0b9001202f27a3c5fb03d53d162d186d68f0b12c425987849e8716b43304f418a4e124a79fc05d034d3cf604781ec9e770e0c1ef83928fff210c3ff4f39822a3cde02081209e6b16bc2bf4f33870611fc1c84f3182ea15b42ba81ab00260a12797c335066229c2796c175002200640d5856f05093cae03e80dd01393ca634485e48c2717cc2c686129e4f01740d447218b7a130a38cc71909661c8242dc87510b51e4e44387929e4b225c43b477b8ef60012791c6030a2d21ce43a88628f6305bc02382b1032d1e1e0a2875d8f0e1ec235bc59b0d35100e28883fe823b1adc08e840310e51d5e3ab85010eb90e7e1c2839e9e4301742614f1f8b5a179278ec5ad0bc53c6e0b78043042a063a78cc059034d3bfe0d181a5002215b40f84efb82de3bfa433c16f1df51e063c088669e2f05bc02585a703293c562c4838300620f7c1c986b50c3117e62fb85f90a2d3c4e2fd81ec8f4b0e1402585a707351dfe1c2804b0b4e0e72201c77f0f490ff620184ff07f93c461e683fe9e1f18640528f0d90ca1e5e42187969e171e54784c8750ff93c1e0b7804b0b4e064a782c8630f8721d43e14f038c0a02540f74f018d420a0a77fc5a50d420a0c00581969dfb18040f64efb84fa09fc0058567032d191e29384db0aa5190e32185650c8d3be63ce8ef7912e1eca77ac5990bc13a8e2cf875481ab12ac3db887d1069034e069801101a92b3e35082a30db52a7621f85c31d452a2e54e85c7159d2a2635085970da9295e2bf86590c81023625784ad011a024428b4809811e17ec0f847858a76153c3b88511083917ae2f58a5715161714544478390fe22043c1878510121ebc1e08ef3894e050a778c87f153721bc4044a5b802e001c2d1839c8bd717ac52e85c314b517ae2e385c9153517a62f585630bd12ebe0db81af175d3bbe29d84df0aa93bb629d84530792107a775c6010cc53ba630181ec9dcf17fc2fe85169dcb211c2e8c88d104d173e2e8855b0b9d3b8e446884687c70f1c1f1481f8f0a207a251c4a909461d8a770c3c907f13b7e35282828ccf18040f846658cce15b43324edd828a3b6e3d988970f4d3b6637c835e9daf1d8c76ac7bb109e227a769c09303dd3b462cb85e09d9f189431b857e9d9b0cc4765c27705993b26098811b02853b1e13b829289c71364382449988e2126427184849d8b14cc263851b0a8d3b0e09981549d8314cc22784d30a953afe28e8533088a3af626985429d77021c04585169d7304541404eb782d605f275ac0410169) (ReplayFast.packedGroup 6 0x214c2b0484190ae158241fc8550ac113e641f84f8907b210427c483b907613e241bc83d09f112ae41b84aa906b20d42554839907212aa419c833095544de37191358e5241f60a7907c8a8714cc2a151338266055629c8154a263134c2a2c5330a8944be0f5857503d2006414147678a6e1d9a271c6e509c53dde29f8f76a25b05748174fed82ea3fb27b3c53f1ecd3cf60b98f3c9e3305c478c472182e61c82404c17310112b3e2d28ace9e0305d47804efb85463bea774c1731dd13b7e0ba8ede8ccf05cc333419782de065a0cac16f03290e5e1c28396873b0e141ce46a788ee1a9a769c1731da5045e23c8116832305bc0c8419382de064a0c7c16f031d06a60b881a8835705c40d541e982e607a22abc53b0aad155629d85548aa714ec2a945518a7615420d3c171034d06960b881a4834705c40d1449788e6125a248c47309211256239849487a70e241e94399870a0e621cdc3850735107e29e841e8ab314ec2ac43a9870e0ea20f8c17303e107ae0b981ea83db05cc0f644218a7a108220ec53d0839108e29e8422884b14f421247798a7e1de23b8c53f0ee11dd629f8774850705d4141428582ea0a12140c175050109f60ba827c84ff05d413f4eb982ea3ae23b9c53f0ee51dde29f87769eb31cac7ac512b86b241a27fec6f31ff93d2e0b98f4a9e0705cc78151298e361c6484886eb2039449e39987310cae3dcc7ec8718a24b09e42bf512382a613d420551218c160f1c1f0511f82623af62698533028a404475e511d89a63b1488dc78710a140160979004a23341343825117820201da88ac131059d3dde37b8f76a2271b3c35f8fcaa16f046c85b51118c3a4122887c5af0bcd44361a99030a2170a3c6bb5109a0a21ed2439c1311f011ff630a88730ff92056448884f1029441e4168890a03f14ec80f510587460f8c1de8f919f222042881c59b0bc9440638d871f0d7a3dca87fcf93077543f682c8706a1f7182c68c47b390ee225c3d99036a1f313e440188971075151e2998546a1ef1b9438250f58e4e3dd2843c12f210d43ce26c80670b9205147a78708a1e30d34818488b911a222c39f50ef90f21c02876c46102bd1a0638b87550b82182434050eb854e0c22874c539025e0552873c1631a39439621890aca02f05bc80b50e380ce3b72870c7ab0289437e08c8ff8a1bb1cbc396857ea1b7115c1fc480790fa201a852d0a50e31435e31490d6a1b312747d650d78c3a15fa569c42915a543561538326a1a71b043688fcaa1a31c2443b8895912e14dc44a8762a19f14ec7b350cd9ec21c22865c897112a3e0a864c845112e2254863c7291f4d43163178756a02b1bc436382f90e353e9e1a685371f4d3e0e39490148fc33e0c3f04f7d9efa127c24e8ed6a0f314dc39486e30e1241e443b50c38a7e196c3b887750df20d6a860c4d10e520d3c7be50bf8dca1c2285ec255033633fa85dc817100541d6394853720e9120e2388482a17342641b750b78d623e0285ac53b0aaa1544859c46502bd419629c90648faf1edc43e87d7211142c62fa9048959b17142e48acca15f0e3474e50ad87460f02249c4dd092542ae0b782baa1531bb438d509f871a0eea3bec2bb213e0af2002c00510861df27d8c5391f613bf60b98efca14f04bc0a050a58d121d5a851c06102893b0e29c83551d85427e0238192a06f14e481b47ad95361eb2416c84f1059205e44b8816a13b14dc371909e9e274274342414782e63c4a09ec147093e04f2850c3532111427e32686850ece42767dd8868a1371c5c7fe8f72a133050484bc7ab0fdd124e2398492a12b172426a8065074610d41e0433984a60ce41b2486d90de21b27b2c4b51ec9424e298862f0ea9424637785d30e2d423e2988754a11b171438444938d8a124a845c25306dd42260cd82cea10f1c9c371907c9ebf14e47af50858e0a0bae175888aa1070cd409783691eba3e62840c3351fef14e412c80c11fee0daa83fcf9b0fd941f61a78ed78a6e3b5a260c4d90981419e29b872920cd41ee82c87049f5b14dc7d65079912e225483a50778e4a1abc7ba5075869a1d8a839c5c3078141c61e48516909b0ccc426884f0fe63e7a7b1c4d11d8a1ac47b150318a66147c3929030898305047a7870485d7223443c42e985d21304175506f825e3e02836c72720d71abc39f4ed79dae0552834c6f9207b14fc81e50678dc60cdc7d650659fc60552831c41701a541867ad836aa0bf213442787f320bb0ccc1b4505b8d5a3f42817c53b205d41662e88878a0af1b8c7c34f758a66134428f8f74a0ab0b34829c31b0faa414644687e0a09f11c41c684808fa7225c3e94f259e4a1f4a826cfbb10ed412e1d18831912e20c425550498de61bdc2bf504784ea0b32822c4f71f65410e35487048feb1fdc3fa5041913a2076437881ca07f18bc23183fea07b1cac3b9503b80c6051281cc6d30a5e1d6281bc3511d8540d63728ecaa06714cc3728729069240c63b18fbd0a8d40be2328556a05b0cc41b4502b89aa40a62e18708a04f14dc1ab8fa68a87133c2248542a04b16cc2f2502388ba108a810c7251f65407e294845f0aa140762ec90190afd406e031813ea02b14dc3749014a03318743978754a02f166c0c844938a5e124a7eec7eb0fe6225c42787b3109a3f740aa4f4188e63d027d8cfb1025e21440aa87bd8fee)) (q (ReplayFast.packedGroup 6 0x17d42bf528180c2267a93fd03324fb3b54900527980c249e4440927b8f5e051293cc5c50e15483e061920f081946d68da8144a4ef0d1c0ac52758186054a939c84524e33bdc7eac14f1fa949be1ac90010ee548060a79200a4db182c4e0526b8376387a56dc4cd09a62b6a934c9c5139a271c4e58ec50606499e42389b90ba247aa932c061223d498e40087c6a4c338d423f8cc4a4bf26e435a89cca4bb197c32e857ea4b7167c1cd52598dca1c1a926c7710ee61924197924d081d495e3059255871a3a7a929c8890e7549460619198a30f14841f191870901493e393883aa49b20843de8156a49720e444052498dd220d444d524782a61ee4327881d081d49160608156a48715bc36b52418b460e5a91fc31b0fcf1f9c449523d8f7a220a91dc88124733fbc2a3469f8d3e1b5a91bc085016548d63918754a467196c3b851118c524442918c3c7107548be31784630d3548b62d1839ca4570e8c8a051838a36131c21e838d230548a61ce859f07fd489e02c81aaa44b172485f4baf87462eba911c0c508153b8622a8ee0a4431bb438f51018dda440290fc0f1083d4876395921b8dda1dc290cc6e922f9485e2ee857ea42b169c1cf5213868e053c89952118c96103c20684a7241f13d40a9520d8bea19027e3c4db1f8d482e02a81daa41314a477752078bbe1c62902c81d113a1d9a7cac38d0a423e542415203a0f61212900c34f21d147fe022839aa3fb14dc09886e91072227c3b051fb881241043b051f9825e030c09f91f78f5646b28fac849100e0f0a8f9c5df060a1c628f8c3a3018646b440383c0a3df046c8ae91ea9de70f0c1e0847f1de547b63548480a3d7148c08d86b5090947a61de88072359479e26b86a9092e0e2c8d3d1a70779410e8218ff8a3cb17741cd5173829e45ca8f1c05100e1473e37191ce975f030c5d751e180e2477e0098120a3bb1b34182871aa3b71dcc3b8832f0c92056420691d9903a1ee28ebc11b1f0147563928760a3a705048e8c4a90e09473e3258760a39b00fc01c83fca39714441ff83f9239301141ce51c7808202ca7bfcf7f027909e637a82790d4d47162798760a08b3bdc7dd8ec3a08a3b0a8e1c4ab15360f02260c6b1023613021e7c3cf0caa107234ac6e30e4a20d441c889b111e220434a51c18e4a46fe3718760a37b03041ab81591daa1d8a7d9cfb3209a138a8ddd19d1e9e42fa8dcc03b00e146de00c8120a36b1d7445051b38b2e3b442b786d4a3630f0c7c9cf93090146be0478efca35b1edc40d8baea35746748d4cf4f09c5464e1aa91931f65469e2538144a34b129c1de51a38e5246863718762a33f19443b350df8d52437a20ccee708320f4a848d09121ba1d628cec1310289466e3719030a3330e8c205483f8b9620fc42c5197807e0e628cac25d01d93dbe09b8f6e8d2b1d84380873b0c9217043048694a327227c3dd8158a323137c2a8518f9dee21142a34ee59dca12028c6c74b0a2d462e8208408a3130e3424183e1230f204c4155185881e41043b25183890617444238544a1ff14841c690ff09054606327867d881219f4438c81f10e13e461dd8f9107c141ce1d19072a2ff1b8c8bec7250ec545ee1c68c9aa2f3168c1cd5059a0b212028bbc3c908391b7e29585568db31b7c2b386d8a2eb137c2ac51738e520d1c76b517189ea102a8b7c5451dca12128b6cf93077945ae2dc81aaa2d3125c3d282c2a2cf1cac3ba4841800a21028b2d0e90f76227c3268766a2c71be43b951618b320e6a8afc66d081145767bf813ea2a7454c380515b8a4e136c2a8514b9086452c8a8838b0d52125a8acc6ad09c5453e8a78144a2af012c2d38196a29f1eac8a751559ec2152a8a9c4a5077545462e1870aa29f21242a5514d908a152a8a5c8071086170c1dd84a50e11452626c854aa28f196c8a2c72b0ee1450e8898770a2830f1c204513f891e3fe408f839aa27b0f842798740a27701241cd51398d8a1c62891c64d06a61d9a860cf7f09053f560978fd4a14314a42a850878c961022819c725204d408e2cc8396a03b1f143cb80a69fbb295c34c4fc78a4e15527dbc03b007e124202bc05709853e361ca848e9edf04d40114f47885a182c79dc3e10812205c4074eff8ba64072764c6bb1edd2ebe29a912294af17d452b48978a3e3e32446c5331f6d221e2998fdc8f07135c3c14885829e421a43ec14f218121ee37490a090eb134c7e348278a72209a437c4d1206521862668ec890bf14f4811417d8b2605f242bc1731dfd21560b98f46909f162c79d47f7836a2eba0abc53902ad152e299854a871f0e0c1c7439187060e421c9c3830725121e2388486830305ac0c0440b8a6a102a242c4710909120623884808ec714dc3b1415b8a72056a0a9c53902a5056629c81588ecb14dc3b247618a6e1d823b4c5370ed1104629a8410881f14d420744098a6a1022206c535081905fe0b5817e82f705ac0bd47e78fee1f9a41ec84f107920e642788388f47213c3d1480b909e202a3c5c8750f1520fe443883e8ff7221c3fd47c1910e1f02429c88710c1204e43788128f4321bc3d047c990de1f2241ac87d1069210e43e887a906f223441b4811911a20423e8c88d0fa120ee44b883a8fbf225c3ef47e98fd2217a400c7e91001208e42188228f1b210c3c64561910a15823bdc8850ef51e6e442879a8ac3) (q (ReplayFast.packedGroup 6 0x4be629f8360a5ef04c40a052f5828240442a352f38d62148490152f1871a120a977d1071ead3ece39286af1f654466357872522321d8a976c70525d73d842a252e98dc61b9458552e789b2210c3d5870909520502972c0c317194b8e00481eca57311740854a818a461ad495c8f81025e2a02970c5232571461e1c69186a5bf11642ab52dd89d613a476b47dd8fba228296dc45f0aad4b661a49034a5af1f6c3d78140a5ab138c842d04d1f0541b6842906c97cb1b9488c8f82971b2f945c680e318b14b4e2279130911b22341b452d18da21d5a967c42b10e9472e295845f0c5e472c7dc52cd8c5e3b82965c13325354b263248692a58f030464352c5912a2112961c5d30e314b067e4907ca57f018409e41298a6218bc1fc41258252002c09252bd9f76468a95dc6ad0e094ae609886b51f01449e3768773224e1dda95bc3030e314a1e2318104a2cb1b8c1ab9164a5033e6c3da527984ba0d2c7175267801201c292fc34b1d0147a626f8f6985fa3da28e4c4c923113f7e29584df24f13dd602180b295b71b1c38c45338b2a1d5a09fc9bd027e14cc0ae894f130a27244e2812f099a2b6c4df80631eea272c7ef89bb2256273c37184cd08e204bc29c87292402053c1a787b50f6e1eec41a889f07420e8c3b489c30c92116420e83c5079220dc29089c09fbf26fc031812f233a1e9c77b929a9eeb26fc29584df2322407c21384591382270c1c680c3074647a256dc985129e273456d89cb1eea26ec44289cf06b21be43bb86490cb6270c4df834b018210d41d18fdf236347642074f758d5a148c2668985025e253c7c0811b1eea26e2803c7251f653dd6372812f068e484c3db88430f56404c383919d2146499c16785c100be267c0cc81de95b7273429184cd09be407c4e08adb13760bf4378871b0e3e26fc35485c100c60e3422091b095b7273429184cd08e204bc56d925f23ae26e256dc4df025e231446183032202273c39283550dd214e494d87b70f7620d444f83a10ed2192432889c308b2107427f85508a6704fc4de8f75139227144e390072256273c29989cb0dc63b144228fbb225641d44e74533930a401c89589cf138a271c39489bf0a66146c2388adb029e48040b087b51dee20dc42283c520fa109c21e89c10a6218bc91783f907fe17648e45007930a26ec56d89c5138e231446192870e56484c8038ef7023621144dc907d0642109c7dc89c10856270c32d877122221a5a933c301250205128acc7d30f4d3f7e0978fdea21b0e2428b4f7595b604fc4de89c9138a271c8868f75139e271c76288451dee48044c24f75939a27141ac86f90ee61c8c8ac89cb0d5a3dd28acc9c906b21be43bb865b1386231446187730e623f2c4e689c505fa3dcc4df871908621b2c933907ca21b27344e389c515b626ec8ac89cb221a26ec4c287270a66146c23888c51186053c90987b51dee174441b884523d60f1483e89b9084e0c0c88089bf096210c47d389c2a56b1abc38252b385f60dea1d5c3ab0e0d4ac694a8546a2b345647b08ec4a55f09545e152ad89020e2c1fd52a186ae3f7a83ec51b0a893e9e32d841c95134a0c0a244c19f923b1209fc9bd1f4e05744a78985138a04bc2668a890a5604fc4e589bf00c6170c95089bb2256273c37184c113720c8483e86a925571c0443b92a99dee480283ec7590e4641f2950d19d25074a943d34baf9daa1d9a09fc52b099a261409788c5118605744a784df2322109c93c89cf22e626ec17e86f1202a1c7c4dc85c1023626fc0318f95027e27043d384531dee205c5d789c2a2e704bc3749172a4f31cac3768f590ee20dd41b990a90e3e1d6c36186b90b5a4a0a544c9bd1f4e27142668985025e05744a789cd0a464a844dd92ab13961ab493c899f05f646f44e786f906b226fc22685c3255212d42a782ed1d5a2a2475351bd825e1c9437191bca557273429184df05fa1bc438d871f0d5217044df92a9899a04bc226806323620e344e085290aa2114c8f889c2a5432734266894f137a4a844e591ab00c626fa950c9cd0a4613344c2812f129e26fc226806323de26e418192a1139e4a9e39286e923794a8626f86ed21521c7c35485c1242646c43db838d100e27041e085290746154422989c29f4f271c4de8fa725422b6c4e289bf0a3611242a288451f7644ac86389cea5434a844e2526980c646727d3cfa7138d46ae35691aaa2a3097406080ec9f4f454427086fd096a12cc56d89bd118627144e689bf118a49a428d8ec50892211442388491f7617447cd88070f5647ac4dc92a10e4e4a9c7d389cea54f0d643b9877705e21ccc2dc926f1fb21c642e085dd133e019c779873ea21b273c374910ca54b3bdc909515195b627144e689bf1d8a212442192a50d5a4542952c9cd138a2b6c76288470ba247ac4dc88451f76231446189bd24d2272c95092a5139e1c947d352a58de242a41ac871f0ee61ddc36592a38b5a4002950cec5108a26ec77b9213130946ee03185c323754a7e17e929d8ee61ddc854871f0e661cc42d685970afd4a6e1a88fdea53340043b852979d8a4a561a3814f108a3bdc8995293829e4a461a581569d871f6c80987bb11363b0a7bec14f069e1ca47be528f8086065a946c6e30e094a2e27189caa50f27149438fb4a513167436d52879f763bdc4c289bb1d86273a942c59d2507) (ReplayFast.packedGroup 6 0xbec4fa851b098e04c497a4c9387560c1c6498a42a353498c1c74ce5829e1c9c6724ca1868e04cc995814f0fb61eec0ad4c9387564cb4183830105f646a451b811b09b2324c65081410f4e1f4c4f892d9148d328609889f099271ac4650811b19260cbc53f813125ae40d2650c11b0db232841bb8cda9927046c81e89f10de604c413b827f1f02324c28c837710c146a61d582fb146e27c408d812f0d6213648d48140a51300640f652778a6218ec3ad4ccb868a332a8d5c5cd00d21e3442e446b882e11aa8c4c3c70819402610f8baf844e2a0604481f0907318c43ad43b186a23faa1d5cbaf05f60c04183932d07560ddc1ba8839150240244c98989133a136492586b102361b9429b83b11319402629c8ec313de27e426586b10236492c37183b113d13b0e995933124252a065d782fb06020c1c99683ab06ee0dd441c8a810db23b0c4cd8a3d13ee14e426c924b0d62046c37283b114313b0e35791891d8640244c9518993de4026925900782364c9a761c6af06a23a525d7c2fb06020c1c99683ab06ee0dd441c815d13a2261c925895113b613642388ec3175e277c80389e515021b644f186ad235638fc27180df10ee3bdc93b500786aa09747174baf8c921364372900713ca0d545d7929aa00f14e432d89d925361edc41a83a313a93b0e4ed84710a7246244ef8ec313ca1ddc3ba84b3097a1c8c395901f200e484c0a789e313ae27643da8523267d3b0e1aa86e51d8638bc8048e92a31313648dd89d4a2bf1ab474a500788b2196c20e85110ee92a06295886094e304c40978a70907327841e188390a5621844fa8a5113320d5466c4861a07a1cac379875925121d6a41cc3c314762a0452743c3823628ea1d5c2fb06020c1c99683ab147627844fa8471099a04c41e186a90d6a293c29590cf0aae12cc50b933d04ee294429b86e906920b343ed87af107221841d180631462116c4b143c39476278408d84cd2312258c8298a25142e14849838825105e205c3ae8861264a0f0c213846508b643fc524915f14610f0e2ab83c30a561b648035325942e0e8c1d79325146146260988a3b13c2046c2668a1700c6050c3d387a9102e174424293070a32139c5128557084e114c51883a30816030c4cc5007871a0ee48035087887e0f1c1d19086a2bf10fc1e3915f23114c9622d83c38786155a829c529267533861c68ce099cb09dc1a39053265521ce22d8556878714ac36c8ce487570f0c17d84d907564ce44f78a39026221cc35486af147a14ac86784b31422170c9928a3f267b1cac99e53258dca4b64792870890e70bec99c89ef02621b941d58a3906020c1c1e184d9268e15542598a110b861c1c43b87d3264a21cc81e832f20694d1e2959324a6734cb41e1811b1945492e098812f1311488e37286e313f145b69258708a00f33848118ce887570f0c183830105f60eac4f7933909fe14ac36c8a3d0d5e28448b683a1074628ac22c9006a2db284496d8a1f22da257423285590962401c51584291d59401e20e865b1326401c51f516d94224b6c50f844122da28ac22c8eaca2db28440318441078e45b440d9222a2db13648b6533994224b6c50f84d90aae44b496f842712ba28ac03183a3078e0314205881b22db1eac8ce4873a5b228fa1d5d2db07860bec358811b075627a44398a0c87570f0c08d86b125b61364996830706020bec99c852b0aae44b496f842722da4d1c03181430f52174498383ab0dca27aa9a3c4d912a6256c3728535076145b6253813113d6254c1c6930700c645b299cc6d919410f0e18082fb267211c426583c325b6275c4e889d50a420e343728131268e14ac4f186ad0902174443c84e2a68f27542ab912d25be109c4a889d900c614d41d1883110060ef2825c53520954d16356907aa5b714a496d43c3a6720c1c18083c30db2278c3568d4887874ce4265847106020bec2958557084e27444ef89d50dca04c42e1934512a2018c8e189d908a6275c1c683c3101a1d748ce51c38a6a0e8c8e15345884e11c4230845b13ae27641c6853507460eec9a1ca9b09554d0622d8662a67f0f1c41b50fd899643f4242533d8eb20dc481e533b88c2155a99cc30113b54cde30587270e8149a626c9268a66b0e343568ea0a0f741ec240532b82664caa970c11b25c14cce1e98516a6631eec3ed532f818e46c68d8815aa65b0c0409250f58d5e43d2995c34720694ca628f906c907b20f444853278a463e02992c6d91a913fae0998feb226547e61d191f89f2f3e5c24253238f861e52990c4cd0a461ad48f58829111e3f4298fc6110e814c7610e8809044d4c6e40b840ca0db1abc83653198c62089a989d31326364c646e7531b83ea080460b531983f6308a989cd652626356298bc1f5040637ba98ac1fd1c4d4c4e0fb8c06a62315bc36d530f808e4c362d28196a0df0d1c6914ebd8a3641ba437c51b10dd0ec623883ab104a20bc2e888310eba21e40a183b10e0d1266318821e890f04bc7f590e8875b018c75e43ab88e2126424383ad02861e9c3ae883111060eaa1d6c3ad076e20c443b8706a3f3018c8fc530ba026226c7c1530989d2151a983c52109094c162d885af09854c0e28d84849f2b10fc7ca5301899a13642698b36a5ff20441f245338b2e14ca97ece8d1ca20a2c6c752c5a58a151297dc5a10432065a439c52110e5)))) (q (q (ReplayFast.packedGroup 6 0xdec56683ab11f6083c37990490bea18043ab821f0db6336414c8d5691f71bdc3798d870eae17d476788fa9b0f169415686da95bf37b46c381f51c492b36634872b0a5e40e47514a8b933e2b345458adea5db00ec03a52c1a5824bb460b81fd180d4bb60ff9380a58330d46c481fb1bdd487e1be931301fe487a73fc0090032048a73ec0070026048a73cc4d108864bb2107c20f0e561dd49c48c691c1e4dfa6f9c01d001e02ea66cc363027e0df2480c93b0b86248247ec1510a2d23ee2d09373032521867108d81040639f218ac5a10325083e4308c69207a1bdc379872b1eb244ac480875b0eb218c466c8a81041e0c540b98ecf11f623341638e7b118206cc0db8d6691f71cac634890110c21d6c81e86f70de644ac5408df31b7d0c56895903d0de61bdc634872b12021d6c4308a811be63d64318820f0eb2336418a8d9d0eb64b046fc82c71ab206cc47d88fd1d9d0c5663483151d0137ce0b881a9002e3b3a540c30106f52406430827518d240f437b86f3271a2a044808ecf19b21d5a480c861150231a44808cd9855a0dea480c8611502060c895903d0dee005c0d4818d0a6214bc0c5839f18d23d643ab820d0c62083c1bd82ab258237cc48083151b9e367416381b711f924066dd8e2119b239e40db847f120137ce73f83151be52a06297886104ea31a43958775207a2a042fa874d0c6e4dcc9bb938a950331a43958775043e089c3008a80a71f24bc9c78923088624729c7c449087a24a2497c939124210cc497516f898e45ba9c6c52f02de05cc9c6874d043d4e360b7801f001a4e2e09182c0a71331a4740537f862a37d2960ce7b062a37b2430cc6910c214bc7ac912b26fd382e26392c090c331a481e872b0eea1d6c2fa8f5910c2382c463912b04ee232a9c3c4530aa14e162e18e86a70716940c845e38a66178a9c0c2071ab14dfe1bd90b187560c3a751cc69207a12cc39587751eb221843ad8e47216137de30081ee9bbf09dc7244d9b840a37da634d37f1d46377c1bb912b06421a94191872b0eea39841158e0f1bb20b1c6cd9227046e31a2705c4b30e5614bc7238e0aa6ff377c1bb912b06421a94191872b0eea383c70a4ea39bbe0ddc9bf8e1e9c8f14bc3678ea3091d38567038e15062a3732705ce0b003a391a9bfc323225626ec9c0937f1bbe0ddc1918321207a1bcc3958775225623344f988cb1f96383c9b5812503ca27bc08d8cb6a7030c8c895825113754dfe895832113a14df61458ceea6f735b460682051b294de618a8d129bbf377c191872b0eea383c0f28d12a6e33c0c3008ed39da6145a975d2eb0e11383e30081ea9c1714bc39590490d9e4dec3aa4d4b8372352a6efc32322563d641909379137609dc1bf8d7387620c3a6b0c9f504ee27826abcd571ac2383c0fa8d729ac307e40fe8d609aaf377c6e582031aad3686705822b047a3682705ce0b045236c2723c4b326e64ddc824801726e1331e7238cc7051e35ba9bdc4b32086123c2cf9376a6f344ac19086a51a494dde00f802120914dd62d08190a6e700340079048a44f16e49135323a6463ada9b8c12100460e14248536f89a2151a865d0cb0a8d4db60f28df4a6d714bc31486cf0ea94da620684e70a894d9e036810aa6cb14742a253638a3a110c2a25361810a02d29afc08901694046269844b00c6152c808919ca67f1a6c20b8692a563011c24b43b187620c044c350df808e012c2484c938ae215dc33147b38ad600342bd81210dae3fe21d8c3b1267e1ecc28f92b08bb711542ed47b38602278c86f830107624cfc3d98c9313ca4cf609986e509a20d5496ed0cb25ba151a865d0cb10894ac664987b309a24ac286fcc9302661ecc1d8933f09a20eac86f87b71092151c2759036a1bf14bc42190df09c612cc354933ca2871d6c8a187589faf211477b8fd6a2ab110c43a50df90861eac86f502989a211248aa9028a5ff4bfc423535d89da1022995c51f0a891ece180932a87630c1c18089e10602261c0a783ab0a4e136c1d881191ff20c0417d87b313a14a9695288768f671aa43d984e2a6b71ee440e87b70a724d6a1d8c30105f627444c3814f09b20ec29adc0c3074620d4276840aa37713648dd50df89b2437c271535989e610229a9c8432055437e86f81409d73136c29393510d423ae49a953578b3a1b5a821c48f20863fe29aac3770aa91a9613f86a50d461dca9a9c6d70b4612429a8cff9091e0454821c04902413fae37284d92426053c3db8feb10860464821534f8e0a41343b0469fa1ba1a7a9a6c0c518ed4d2e3958516a6930f44011534786ea347299fc30113b934061198d00a67701040228490a31719441d183c723161da299cd0dd0eb5450e395911122854cc611f8c74a65b41243bb406b80da01ac01152fb80864bea995c30713c1176e32d83c90d3210742ea85db097a4a621d6c44b07594c9e28f8d2189a6151a1e1c7e90f8d0eae1e183ab060234844ee5325811e199a260c4c1226534861808d210786276a690c3c306020bec4e883c306023482437c86f13c9348694b898699270c0417d89d087870f0c64984d91a421ac428d811b090a174443c882f0eba474a983c5750db534861e182fb13de3b0c4c94c979a42325c1448cf6a5eb0ddc72852d99f062a521e1c307078628ea96bc6e920614a6e884831a8787324c18383c3060e) (ReplayFast.packedGroup 6 0x41aaa15d2f3095242da7adc25b0dc619341a08f5aa313193c8c45429a0fe0daaa13c00700120332a12c3c70186054ca11d1d908153b6e1a18fa91dee3eec76d542186863d7c27b8faca83f053c19a9064a16f148485b48958dc60d0c1b690650fd613dc44a4f278c161cf276dc3431637468427b90e895d70cd409793bf1db63c9a573caeb0d5e1ab45734aeb95d61ac458d541d83da15940cb541b870e11d42614ba5a83610ac5074acd974a1724566541b885210f45165059899641629e0cd7f1c3e39bc9e08c32a83315942b685e6a82f0e342e48e9ca82b2f5c74781bf1b21504e0ba817105dd504625b847705060bba6cdc1f71b352a0e19a8a829f2711c429088368047238c47280228e172334465802287773e4c1dd47038e0612743855059a0b21c2a927c14f249d41ee26a8521071a1ac483d4f878dc60d0c7c3540f84ce0d9a33ec60b0b8610fc1e383a30cf95036292838d26894bce26c811b25e543fe08d90fea5e314849784a8386620cdc5414b6382e22d8a9d8c17127613c161038f04a00f1ad480353378a4a4cda8f7c4cd23dd502e26c90a29f2b13247ca409189fe02428c9c133232543fe26490fea813136492c529d86024a72a03c31f1501448e3749122a2df146c8b7531583ea4c52a02c4d9217d500e26c919ca3bb13748ee4911864224429c3c529270d352e0448d4aa803023c0f453ff89be42a28f5c4cd23d505f60b5817c909f00c442753fd8236134c28d8485104a3bdc874431989b60c62987c2b7261d4fee2959190a7e71ca419b91a09fbf3f7c7bc534986361f9482887bb11324fca1d3c42308420e9c9a451958dee1bcc8008fcb0ee9106628b80918122106279dc3c71e753d1e1e385251e8d3e5e0319194925b396c61683df1cb1244636387569217035c0834905920a242c496860f128124367cb890d0d5a24427cbc6b10d5e24da483c6b51f2d2416482860b0c22241a482c9290c1a24129fcc4db0a4e123a6a8c3890aee0e1c2b8845b1aa14fde1c283890a5211841fc53f58d5a3ac273cc31f07011cd639a85169aa3198420e4bc18cc210925dbc5150eb5240628e8e7891f7240449c47f791f62f043fb8d5103762eda9f9c14f069e1d8c9f8c4a902a94fbe1918380a7db003c00e80b301764fae2318128a7d307d40fe8e18a7cf1154094c385071204a297fc51d08560f1c97f907ca7cb11749f053e3870a0e24298862f080130566108c3103f230529f0c389070e3e9a6b5c631064a1d5a5e0c8fb178235ac0d88da8a7bf137424853dd82362392705ce0b02a94a760c181e09ba709446e94f6383060aea1e8c6e31ec5032e06583d1083d17de9c5863d0bee1dc218cc52709210c5e18c84f7062d485e2eb92168bfb16b42fe857e8e8b137c376929c8e7b1cf427487449fd70d1c7f553db8266054a9ecc4e909ee3ec29ebc7bd11421d92842c4d9210a42fa5afcb6b16be2d929eac43113f54f4e29e93d1800e002406b53cf86960d3453753c983d207ac00493c89eb70db47ad8766a75b0d8c29f835f27594f360b981ed0aee008a5afc1f516bd4f2e00680ba862b010c18a53c98aca064a9e3c08903d14f162cd804303254f0e2d981a4a78306f4100899ea77f053c87453bd8b36075401e8192a773073c9dc53bb8f1a1f129dcc5b300aa06a29dbc345069a0ccc57d4b5d96ba14fc9d453b58b7206925b3c059034508e611c8b66a76717bc30a53b18b662d8a5bdc055034d2dbe02a81a296db01542d981a6969f141c27d88388597040434c4245969e0b2c11c824485970b2c5b64b4f969e2dec11b8b6ea75f147c7be53ad86662dfa5b1c1a7002e15fa5a6c0c702ad0b2e11d8235169a0b2c5b153ab8cd21a4a9d4c333150b0d2c1a68a84a74f01549d2c5b9034d2d8602880d6969719cc124c5a90b9909161228b61059609245a546278c4e15fa9cec53d0a7e18049ce53a38b5a19a29d0c51d1ef94e7e38f871b0ba63f6283ec4c720f940c637484c720614e762dc8668a73716e478c5399805e05ea165c53d05952d9e29e822b046e2d9c5a782cb811e016406b42c9859612a4164539780620e3c785809ea72b00a475b4f058b1a157c7828614a00717d42dc868b2005157e0178eb6873f16e41c281731dfa43740048093012a0e7c28b455b8ab6157c30a53938ca21d929c8c6a105014d8601c80ef26c14e366bd82891c854e2e2fa863ca71303dc237538180a64bb29bfc4dd0a5e1b1424753778cb20e9420e53738b3200fc1ce534f8b2a167438b532b899e4caa90fc4cf0a95481624d84a70a8a3f240aa4ea38c96421c37492049c4b3f042a34ded899e11249624ddd984635941038e26975f2ebc0f54dcb807e45826d0c5fb0b4208343204d99883a035c0824d4b8416010c05d4c6991d6170c46a42998dc64d3a107d03d0de631a46a582990042083c89582851ca1355e2298662873f14bc298839e9a97083c0b9817102ea36846ee8d990462372a66cc59f0b461d5a5d2ca150b8a269a566c9b10b86269a47dc8fb037a06dc0e08ba491f7352c0df81b317650a663958c69053215947ac8775207a1bcc37b837b159a0eac47d837d097a355c3ac875709fe14ac76791110cc633640b0921f0e42361e6c38e289a97352c5d44d879b1e080461b4d5798d20dec1d58f5922561b4418742999eb240f4395877518d2)) (q (ReplayFast.packedGroup 6 0x3e7aab5c72b212555a654d884aaacf3bc481555658a021dca445c7270a46222aab1c633044d55861ab8156aabf0e8c21483bca9db0f1ca76508982660d44844555d8b3e167424750378d5e43da3ebc13306a21f5c81b414382861eb485655578696121aa84c0410245054e41087bd02a546068c0940da1062822923c4330746031c9235181aaae414c84189fd2106460450086ad281a2814a84843f13f546068419557281a2814323842708b646044fe5509aa1227ea8c0c60b13f646044ff5557aaae55628b6c4d90dca45b2aadc7b51fa95036aab955925b6555caac84652106503450585571a7e27f428089fb0852430c4ff540daaae556423290832aae5564371864713fa1364500940d13f555668418a02a6f34de46925557a106282426c92732a3555561a38fb0aaa7182460a81ff040a3732aa8c12f1dba054a483c523120d3ec628f8fb0aa9f0bd41c0554da49e0f141ff554b8a3e55269398d20a577132c95d55478d5a5432aa2c4d52819489626a92249303118c085497f947a28641c68a2692fb26044be838d12fd4c2698491a0a45348a41fd5543845e0c72a0fc12f283d5506681823318b954fe77c80ecaa7b0964076553b872a125aa9cc3c908ae0ffaa9bc11925cd416e291905aaa6b034c62e51d18c9e4742a99d09706dd54c675d83d2aa5f28442148a2aa97f0e34a5f922aaa5b4cec05a473b87c2535c39d47858f0a196c22c84ff0a02107425e8770a45710a4915552b908a547476b552989a2546aa93c5c90e054ab641683c52559549626a85c3074611c48b655238a463f42a14c72728521cfa2a9c4530aa5548611d836caa3f074478d551d89d6151aa8dc51f0a8d54664218702a3a31a14438840ea0d70cfc35783690fde210c8e8906b09d63d7a8e8c49f23a1105620a84c29e8b12447a28ff8a3030f1c1d185c32301545e19f8156a27b149489e55159a3a2e8c0dd8cfa903f207c3f9551386c654461948d32aa1f11942ac550d887e5422a83c60b148152162e19484a97f52fca83550b871a541aa84c521071a170c8a955078996148424055059d2e540e2cf8396a2a713548a955018e5653fe1ad8772a9fb0d7469a54fb9eee15faa7cc65f0cba53de36886c10afd53d622c915aa9e7031c92654f18fee267a84fc43f213d454e240882b0ba22a6c43c9152a9df09c41b74d3d871a34f2a76c3a31f2153ae9409212a4a311041e39250a9d3170ca0254e78ac6198a7a0c4db1e815396126836c9cc71abc73154e38f3a03b2a70c4db267652423c4c7930f11537e3f7836c9a7b34dc8118d3c8f0b196c22c92df0f0a1542250c539094153767e58770a84b1be43b844a1878e030c217942502a61284a6dc8370f6953661e3946ca9af0e2c35493f8920f046c48354d5833e0bbaa69c5950bc153461e38f92a63f149498f54cf84be0dbaa66c6ad0e7d532e37b8778a9930d5c8bf47e78e4e14943f34b1b9dee3eec58d54c7902e1042a62c6e509b21fac3f787d310861eac16684e3051a0502a61c5c3087e1a128c4c42d018e4622a60c42d018e056c8ec9188a97f207441544f9903a13e258ec335069e2c72a5ec5650c5a07c411054bb80865172921c563248548fe91f8fd0a97315a42bc86d6a96f16e40ef547d8ac651f239ac5790aee0e2439a54b58ad215c42f04e6ba60a1782731c6ad15e92f062b883870aee0e245e04c2f9cd630bc1ef8e6295db172457654b381823282901c4cb240552c604294af80a20332a56c3ab070148560259214a9571b8c97954a98d161dc2a53c0631745529603b8ba2a9471724a4f54a199b20e5aa4fc6e30e520d3c86845e39eee178aa4ec2ab2937011c0ca5499808e51926e9c1e50c1e374aa4bc1830585525608a8282a13b170c84e54938346069402d85bca923136c7a091790631523e3078c2784d2026c613548d812a07c2a45c16f02e60872952d2a509c545a63699168a91312cc25a82eea90f07840ec85b31da1427612e909ca90b1714555504da09a40aaa41c183044d0a5e08a8297050152062d08194a8ff16542f0947d8ada18f2a3dc5fb03e151a625984b505d94d5ea349356a8f30144037547786b2458aa3ac5650aea1b52a39c2e905e204d4141543b83b650ec0f05471825e49d2171c2e305c2130aa37c6f90eed51b6393924f24a512be2578516a8d716742cf8496a8d3159c2ba863ca49f14e49274b2989961354594531b878e031498d546788564d92a32c5a1032d518e04480b6a8c3095463e47638dc60d5c3b1545f86ae4462a2ec5a5032944663719118a8b71b94421901309c60b343548275057951663db87ab28154a0e941940aa8af0dd469954558e561d6aa29c21f0e5e2ebaa28c6e32269513e22083a32849513673b83771a9141662e48521071a4162905d20b03c1512e36c8cd4a89307d467d544786b20dea3f3d31f03ca1f9a962c34d25894c7e393931ea88b062c11354438c4215fa905d20b00e11f9e3f3831ca8830d3c8d1543f8c22026c1f251d389a2151c42488430f56474a772c43d071a3b942a2543d8b4a1b5aa1dc05503554c1e2b29306a06b05bc15c4f259e4a40d2a1cc3b103bd50de0f2831c8ec74f643b154358a3a3482a19c4f702ad50c61758702a85f096c199864f285b0d9c342886d0fe144d60979134a103053c840506b86d23d7c3f684f71f36) (q (ReplayFast.packedGroup 6 0x3cc2902c0c7067e055c9029422a0cb053c8325379a6f234d2b18ccd7051239220d8c1b1037636aab17cca305123492b16cd8f19ba0a24728562b97aa0edc741562989be11ba4bdc67b077225eab10c0092c41589e3e991808227044c0a856258a36147450f5623a7b60f1ca6d5621811e5202b0fc3230ead58763338696ac371b6c3ab56198dca1f5a6d7c3711b5d4eee9dd817ca5d71344975561799422772694cd2919e93d8626885c30a863d843804d919c5e37040db81b5035e3a3c5eb8d912c2b00f4b09c59b032946360cd83451b811d4e3a9918cac231a8413f53db829e4f6ab07d2c1044a267aa4dc2b729355836026802501b601a2b05c08f03e13776028807100120342555cddd1555127e24f84a7078143163698321218936b60cd82771b5958261a187250eca3b548745575823255d294fc3590df2137494f56078cb64872b02c011034d580e36e93df0dad507614d82092be20a0c00c941cac030ab4a2e55ff837a157a6bccd631af206dc6a64ca5994a0a346be4dddabfe37741008c34abff081c1018c22955736245558ddc9a5334540de8d289fcf1cac7f355fd8dd20b3a301c60303d557ee297872b0ea957e60898120abef11cc23b86dc9f2f11347cb55f586c60c426b9cd7306191de637c8778a38b103c20684a5238957ce27b84ef01aa056a208c15902ae129c25484f509ee10448208768abdb0b5caf655f18016002410481ed0aea0a0aaf7c3b7071d57b60e281a2abd709f413f80130ade06aaaf4c3070701579e32494beabbf11948ba55bb86860da2a62c5fb1e794ca609894c506d14536268932895d70cd40a784d115d643a4a0f8ef701d24532adbc13705d9545e0a79516a91b0d0ca4655ab9f9a55aaa46cfbb1dee577a9cec8171dee56da24dc7b92b56207424d840ea41f147c898517181863bdc40b9171065e1ddc324920ea163147cadc4f8d8d9213747c64513a1620c32048c51301214c0e2639302a5e3131cadd4b2989a22ca2798c4c925e11816302948c9e5b0b7c7968f3103e11a5629b86949de7135c77947b3803e1eca1cfd39d073d4d6e21a935aa31710a48c5526f8df249ba882c4292209579625287689fa7147c7e9951aa8671374a1955e385461a8436e55e1908a301e1ab8c06a8671b147b44c079dee301c060943282a7030c0a9840cabbf055c0ac84f70945487e225921ea2df046c8b755dd8bbe1c7a9f8cef71f761d943b384f727e1520611194810439301e7dd8ef706ae128c9504aab840a301a4b5c96b00c62aaaa9dd30d2a76065aaedc389070a1002aecc7250e81575e3548f56ab9f1e9c3d58ef71092573aaeac3570c9a4f643b295d3913e57467f787bb2b9f348427590e8a5bb134c09783550dd24b727fdc4dd1ff5447e033911eab9b168c1fc55cb802e00741c380cd083d45c640b8ef7018605640ab84a722e157260978158ab8f0c0c1bd4fbf9f7e152aa95cef725212c6e9ec812f09a21b8c58d952aab8b39941db8e6ea31f14748c79290a21b11d488655c3889e152aae0c5690af21b6a81ac175206956fe1e48420ab7b3b8c3a055bb8a361202adcc7270c1a1d02838c53d20e1453e2258063229d48460619210aa6f01dc2f487f6a29713442e1958908922124a9b914a87d70fc41f5841c8ff71fec42c55b78186483aadac19f28e5483e90784a7081d56ce0608f968d0f18341348686ab630d2c7d85291829e4a42ad7c51d10e956b637c83590eed56ae3dc8ef7103a21149b44fa7879211547d3529181824a42ad4c45d1f4d569e07f869aab4b0e9442f4ebd82363af2ad1c12f216d40fe298903eab43566c44c559f864e430aacaced502b555f6395936b2226525e7fe8fcaa7ab171485f51818dca4222869c64b13fd430e3958fb89faf1cacab590d30ee13e4604c957c9a7b18ec057832529051d8e006801f0241191e19294968bb71cac86143118c8e414c8418a030622420c50284d9025e27ec7eb9588862346043239083025e0c442ed91371415176e8178a0308c6234446785db1a7e4f544ff4647a1061364097853913fa3e4450586e32b2a1d8c4fd85c3087e56744ff845b0c8e34f4500559d887e421c32583c70746206c8fd84ef106956568418f91141627f4aca8762a4e71e9424b4f91a10627f426c91810e5649cc295959513f63f1c2ab85c3087e280422d8521071a54344ff86a9078e0e8c3aa86091f2149ce84189fd140649cca1a5195a32a1dca8e9c51b02361ac48e9559ba0a20c72accc51d22a92bee1a7834715f50c4618890832b2f51445054763940650d44228fbb0ec5564e0fe8d088623564c37e83111a5d564eac986fd062634baacad083230240bc5025593a302420c37c872b1a6634bc3b98d1d054a0b5c4d2959199f606bc6814ed19eee534c7688754ab1f081c68c558d8d62209aac5c7f31fde487aac4c4490a95561e2d3839cab0b09344e75179892245e47fc5583a4721fca91dc6e321a21c24274923aa1a31b8c86855398a6202bc31d9538ab0308fc6894b638b722d8a19dc33b068627e2984c4d1261155fe7df8ec4a6131fac3f98fbb1fde4c22abec103021602fc213840a910f221c1b4557ba0ce286a817c52b205d55e63698f40aaef3d9c259903caaeb1aa47a055738232121aab8c2331a0555be4f2811b147d55b616b8772a2d314bc8b44f9f867e) (ReplayFast.packedGroup 6 0x508a565cacb13715b0609890a2a1234dfc362852f19b24242b5fc2ad061d5af60a787d6ac3306949da85bb0eed561e0a79618a9c706949da86f722894da613b8db1868a36c272ec01d0042054488642c18da614bc24b927324b63974160524586ea083a8a1d37527061d5a888d459254121ce0ae8872a167030c9ce94e29f3f0184425c14f2aa110e6269806104aa10e406280ed0f3a1e8440b884b26d13d4626692449e67018c7bf4d118eaa18a48884d0d9f8e42cc8ad4d0b865e56344c24cfd8a5e1cac8a14ad38a02486a565c11b13892b1608d96a8885710ac2188ad288572b2c2158ac48bf317e43aa4bf987560dd47e34b9d8b2a1a2431f43f3852a09fa152c59923fd049e0f296bd19e218240f98f9f17f2010c68496bf03e65af467886091f3e2fe40218d051a12043468885892d822e7415287b10562166c2d38d0d1a1633f401583b7072257bc23d83d5024e00647a842a583e65af467886091f3e2fe40218d092d822e746478f331a161e94ac383f3054a54ea799c1f32d7a33c43048f9f17f2010c6828d09021a34442c48f3319fb1ffc42e8d07035a07140e98cfd1a1a16ac1db86770b993cce01381f32d7a33c43048f9f17f2010c684810d1a22162479983b71a1a074c68356c1ad7a33c430481f3007a3e7c6828bf91a125b040e38cfd0466315c0779236ad8307cc01e96bf831e0a961528d06ad7b07f468956bb9f3e2fe2b5cc47f1a75564e23f8d389a63564c698403f807e496ab5bc96301362892b5ac9510d5e2592b59c11d180234740fb8d128b9f1fec2e7411d83e602e2086c2b3261900d623f8035021a1a74146811c9f3f3e7c10281ff1a093e7e68781f71a312fe65fd8bff03f22fe27aec33f1eba3e7a9f8c063089a170c1b687ef100e1eac24fc49f2c69207e44987f520b90d9e40f8366a48b0cd40a79698a38b0d0c9f850278f7a22843dc881d0186192c8e24f99a48a3b5481344a391321ed439484a31f31498e931817c80b3016406856a9ad523cc2958c04b25615ac619188389fc30d0c9548fe0a2a3301c3ce91509fc70cd47f192129f230e8c1e38f9107c548fe09986e906aa48fab57c3a3086a103a8c2c651230950fe1e3943ea1371bb484d558b84b2562c1b656ad8e5a09e2b55c16306215aa6412881724555a9e0ae8eeead4b05747e356a3902a1d02b50c4dd0d9a5a7e18190a8ad3b425c09e4ffb8d9a3feab4dc03900e2004405a56598a52114c1fd51e7a3ce046409e55618a5e145a8c3c4d50d5a461a922c0c12ac10cfe19f9244aaff55fcb2c56998236121a44ac12f1129207e40f840c8bff17fc1e954df8f56537a955c12f25555a5e0a783351f615a5636c8e768f471e8c3f95693a2125982b48c14f1f615a3e2cc8716ad1b158c2d686dd0e2d5a2e42385d123d55a261a69118a33f0d348cf549b8b4a526aab2c6ed2aca3bbab43c17502e20ba2b42c9b5069a083c4db55ef8b0a57bab41c6e30ecd532e0d293b529955a062ca863cacff3a2c6fa82411b7d415e29186ad20ad59f621e907ca9cb0ccca7252038d62480a769cf030bf63b4ab3dc3210da655e48ad93f90eae047cb3cc59f07da0e6aa98c6c723e54f6e23b8282a12b0d1c9ed814f25353bc67789094a3a303148e8523fa6b6056a487c14f247d22d613288b4921b2434487531797f6036c5cf4b19aa62145a574c1ff1aa92b9e5738b2516321ad4574490f926a243c35a8944a62b3b9c20983d295b319343288ad89b13180c70787709acb4c141ce84dd0bd135666ac9317262a373a6accd651b1207e46ac52ab80c2133476e93bea2171b8c9554e5d80160a122f1c72b0bc5333e667910b1cb959de6bb828b1c814b4631492d0aceb0e8c21a80c323610b7616e9492ace71634103855eac9714acb255111a2225372b38c8171f7645042528760acdf0bf437882ec8aa714a42a9566d86ae2c6ab35c12519b9575eaeb91e8acd31364868532f87464cbab33c8150e8551ae26f83030a560c8448886c728d616bab32c4cf087a4c7c771cee326c943c626886e321e14d26394814f069e4d22b31c32306f559863939436acbf38bc1b88e1ea33713448cd565dab060daa91cc49d2471596e1a0851f1c4b134c7125659866e0da2b2bcff30fe63fbc993565582be3de2af9c5390746031caf9918aac97592c9fd5653a18e5946450964f8fea3fcab26c05d034d592e39586ed29523f343aa56499ee61cc490d502d8a3e134cac1902ca29b1b948a6523f8e4e09dc91f45af8eb21c6438d85af21b9591e3718fac9f7f134c7df8368ab9b41248a251cb88be18bc295875b0eae472c28895ccac8b0d0c9f88fe0ac8718ac2bf56419f6e45e2b1fc5271f6e52427bfc11b1efd51ae36585950e31393e37687769b1b51ac24b83f523fd25e62d98f1892d725ac033806112f135c62cc839c8cdf0f641da838e88a319bc20384509a3707cc0f442dd85b60b72680c63307f9316e6b88d1b1a02316a6b8cd710476091c67f4d7198b208d462a4cc9841a4ef2653ccc9194e36341468d709993393c664828b19b5393e14782891c9d58f6008800900dd58ee33893b28e2b19bc9d9417f8e2a17a2019c591051e00cc0bf53bb80564eec03456398cb6412494c56378b32179ab1ac4d72075529606c8063294958ce11a82c8a8471ba4099814f0e5209dc82a4f7f9efe))))) (q (q (q (ReplayFast.packedGroup 6 0x23745c8807112252e46b0a852909be14ec23a8021003a054439a86ed2da6324cad6491591ba137c29489152de622b248ac5291dde05744524129a9f23de49fd8129122a11844524915922a0574458412991c2237409488eb27f6109c295853b2bc9244e4898063172157960a7812f24ea030c72e87230e5623d4207c7bd11421ee440e864b069e579420756f388c215424a4c7290e4e2522b78c3372bc55ba628d94a4acf301845ea561589be407a924c13124923e0aaf1c7290c961d92a7cd083117952961c2800f0042007400b802326fe23c2a41c14f0981510e426951aa71b0e14007802106324fe49b7c6cd024143ce37890f2a687133448352d78d9a4fe2934c6712bb147c626e86f1283504a622f8128a3434aec356888b10f1466e295872b1cb945f618f9482a2bb331c66a82891af943ce29d84df283543b60ea96149a6334c467b50e580ce2e52283c50d0a0e130a855c4cf21c9309668e81b71a05306660c820103f6374260ccc2503ea30625dbc503176d424e297848ea12304bc8f8504d81fe02e2805c62d28853ef602382b1031d3e4639b832a9ecf137c38b4f4787460e347a34ed18b4a578a765c1d12c0136a6264915d1e612e1606e8b849a23580438b440b87460e341e3955f2176102a685c3a32686557a5c0c72923423ef49b74ae3865e466a570cae1070a4dfa41bd51b093a45f2255c535095520ce5c08836895710a41d184710a420e34419883109562044401881d1f212b8626e909095b30cbc96b4acb89a64b5a3bed0ab0ef92b0e9c68cd09517095c6d44a6f8a6241c2536c25b2df129ae849872d1dfe48ba532c34914c9299e2ef869a94cb1ba47658f8294c3227440e922a92e30c841c0467f8b864342129c253139a19fc4c2896d12e226ea52fc9bf23ee270a4b8c15d209a25c44dc8ec3139525c60ae904d0a562b641b1813f2de64dfc36284bb00920ddcb3c875692db342c4c248f78fea53ba33fc253139a14ac4df8f790cfe40bc47b8a6d14c229acb7484d50dca414c532896d14de14dc4df855708b604c4ace8a6692db3de42958a631a8123de80589bf06223f1c4dd81330dca43cc69783ab133d19fe4e682530cfe14ac7e389bf1ef223dc52f8971130a2a2c4b68acb294a0c841808380951727347bc89bf208a1e9c4e59269129d297e5318d4115160eac69748f7a19e12cc29592df137623dc4e7914501a6383cb8248f7a2e6261233fc9bd0cfe23da4b8cae3158625c48dd8ae091ef0d745418d348cff3d9c259950084a72734295825321da273c39586f91b12509433f88f70aae40bc831970491ef273412989cf2256057c4e68253139e1caca1290ed0cfe195c329852b0a7639742328ed111ee297c4b494f71a213b464e68253139e44ac685467fa2561caca12867f1a17420c4de4a638e563b4233fc52b0a761cac72e89bd14d6096c7f987f110da298c47b86490e56170c33f86850c1210cc3ad875514ce53e41934a5f939a094c4e7915b20d243b45348d0b14bd43b64e789cb0e56509437c912b0a563de49fd84df202a0c9c7f3875b0d8652a4876920cad5b137c80a5359824a335a8dfc3a30866192c9ac91beacf7018c2e1844d205621fc4408a9b0f5e127a826c15f2cf65bc256cc55722b65bc24b4c6c12d59094eb7b9067139a5bdc3af896904a6272c9fd845b08ca2b643328e3c84a7094c12d899f13965c244e44969adfe25a4805cf79139525a64df834106c625a4188902f14d619348264969a0163b6c4b456f7939a26f4b7b967b027e3de4b85d70b13095bde4e689bd2dee04fc4c2970da8665c2e097913713955bde7e38acb95965bdab84c4df2e0f1bc42ef82ff0e3d5c16689968398ba08b468e504d8dc64134b41570386663a02b80c009032d3b2e3ee81311d95530ea9588449f6b47147da5151889a4542438c3a30852096c32794c310e24502aeec4df2bb95bf621d96fcadff0d8c0af56fd8686409a41ec83d266d409e325902701861042b7dc52908a6155ab7cd0610ec95bde0928ca2abe711642ac535b825e57ca7c8d55f00be3e425c4cb89232e30fa91fc0c3247d3f169ad85c11f8913c69ad883509e249d2b71c719240e5b8ab7ac11b214d5bce7bc84932de3057c1b1813ea037135c80d56ef90622094a8551f7818610d41d1812f23ee58d2b6bc12f01825b5c0ad5623829e588ab76c6ad297d539e2fa94e724195bae86f930ca3e3135c03191f0add329ac53685c314c55b9e0b8816f03b50eee264838d08520e8c1dd5491801a1d8ca4856e58042003c0909490adc7456c7a093f90b3201248b0845f0bc95b860e78b6ca59b14c496656df8dde174c38f56dd8dde1bac942c69b250a1a62766c13110f52eae5dd8bb5035e2eaa2fcc7d31d9912ee297847326fe1b1424987191e7e0e142cc80490ec612ec37786eb2bf215fc86e85f8adb70a0c17651e180764782b6cc067178d5b5e77c8f96a25314bc26e86c52251545e41087bd2a2d57be01595ee8c0f194c303546f86b251bc32b926eadab04fc08556d3802e008409c941aada30d6417856cf89ba1c7ab66cdb5037a368a6d9c4311b654a8e3768e4f25461dcab65cda518ea08fc6e756c98e2e4e0c3fb56c7871a4412b62c53f276a524c286921a9b63066c6d8536983364da2b61c2d727691e8e3d183649dbb3b74900542386aa) (ReplayFast.packedGroup 6 0x8d41198bec9267303c11d8be692630a2468f492f9342066c4e8492b834a36c20a9c5770ad2054a494c4cb08e214d41d196ee924f10d48fc49258a56248e0af8556924312cc8a2491f80c24aba40dc0c519090abe18c82af27f1124640d889b237d0ade24782b709212476555899e91f30e140078021024252e424a47678ca20d043b34153a7ee23e40a9491582ba577a47fc8ff00ce22ba454c8ff1151126e267922b102e2452208c0c70ca20d5c24d841091c33f24907470b8b8e42b221bc385001e008426e852d091e4dbc29693de82a70e141c484610a520fea094c3531595033e09480cf11d904ee0ae9052819f04ec47080cf02a623ac21b870b11e2147c652470b886e1c2c42291488e17003c010801d002e3bdc7dd88fb11ea44ac45e92130e1524262e28e8691f71ca48e7415391d2033c47580cf027604a4470800f0042007400b8909004646e447887271f8e054c45e88fb02ba2374452890b8a4a1282484c0cf0252238447d88dd070a52d446a8c69215d23ee0078017296a235463484331d4e11848cd88a491f302bc31f40cf819e23a409d800f002e23ec28e851f11f2237447888a527c64fb446a807106465bca47dc8e111aa10c465248f98a3a147c46e93eb11e1033e45e813b11c2033c0ae947111ba04bc0a788d5289e2292067c8f9001e238400e801711f6033c03892e5114923ee47c801d002e119448548f9801e008409d8fc702464b6c0948579003a15c42b48df3016a119481786d511f2086c10a831f0d360a0c2f383ab1236232247cc13b001e007400b94ad00ea035c084483185ea511a37fc385001e00842978491128e123a09dc12911da238409488d11d42250c484813b11d61bfc47d892f285d1bfe475852f2296235209dc9431d4224949c7846711a2249c5948129296a238429a838511f2248c49c893312520e8c238907d0a36460c1c68ee5108a212474b86ff100e20c409d83bc91f3250c750892511a2249c470864f02524e3c23394b511f2170c6498ea491f34e3c490891f123a41f4422881711c2462447c4925998e2344750894311c224ac4908925124524ae495851b11a23a844a18909124e23844958431165215144228fbb27e614c41c484750042007447a8151275a4d2a495c94311d1249e09488e1127624fc49a8925886e213483e4909825223b42bc8569128604a44688ea112121b54a5a892511f624f49fa8930924b15e42b4894311c204a44688ea11212249436a94b5070a10dc4958927126e170c83e8e9d1d62212423f890d100e33ac8558e87070a0a9cae2492b91c204a44688ea11286242449284371652147c4268544924b248c49f8939128224cc218907d0d5a222e445884692132384484892312722504218905f2655242609488e1070a0e24902893b124a251421b932b0e4e147c4238f9b266e1d04adc892b0c12242429695db07f202bc2365205825252d447088e911aa31a42188ea7229614b4233494382523a841c2800f0042250c902831927f2048415782b51cbd4816b7b88ed18d223c447286ad2862548a8b6c13122d946e61c2800f00420c649fc89478da6048241ec7270a6a0f1c41e494382523a8446889471286419c49f494791a204a447091b9128e5944b7851b9ab1623428cdc07100c62f7a8c5cd95189207ec7014ea191a204a4470920511aa3a84476947111ba466c8c588f4a33751c429d919b11ba22941c28017266a0c649fc96e523720ad4b79c06317a94cd647888ed070a15e42b488e50daa4cd2756c38522b63a6c1c688e49d430e142bc856908ca5bcc8ad88ed11ca5bdc47886d50d5a3ab47509523076650c2b7bc53b23355bce476958b91ea4fcc44f87bb240222f28c5c729066e462a902d20511a92d3619a8b4ca40b23a4ac588e111a214741e3843102a6481445e55e58186322aac5c8e111a223a4af28431114a0cccac556e99bea38a40fc8e88abcb10c4b7488dd0aee00740f8838527d6118c680832b2bca2732b74c577003a07c41c2873711ba118c68088c5065657960f28deaa86f0ccca1b4d0188c602bc6804f9f89b23e7a962c6e30e521344962518b8dc6462aaadc319261e4fe2923c14f248d53e62a08162a1df1cfc7cd90eea8e30e140078389003a14a480f845f09b648a41fc8633016523fe031806111fd4576395853f0a623972843c63b1221359e2698ee49ab7030c394843b081d331e0078021003a005c0114c09829e51c2094c12911c223a460488b9194b21d445e4917801e008448b96a1024130662b880170355245e376853f070a13742488501122d302621888d4929309dc721491ba2ba331c1458ca4922b2114a3349139832359c6ad81f7181122e6474851f2dd11cd60d88d7e82a7053c45e4129917a53e4470812902a623447bc852b0e6e14ec0ae8e5d0e461caca5283c7029e14d42908f9309421ed490088b882a7244c48a83c70a761cd4097814f09be14ec376891b2da61404ad685510c92109c0a988a48e6b00740108151029e11d44a487350a3212844524915a71a0574b5395df0a02246c4a489149723192c7a34915922a23d248dc4df0a761bb448bd4772da524561e3814f0a6a48043da87b91f2620744999087123d244e48d8535029e0f1caad87271f264e3448b44a1825e1282094d4f911c2003c00e80170252245406c80c3019e)) (q (ReplayFast.packedGroup 6 0x3b7c0058019144e10f42008e67185e02d407f837e880319242e18a4b0cb6126c51942ed949e0bb425a81351e8a048499d8fb70802289c50c8c2f0b9207844da45a78e5617745278ca70df2382433985010b4e0bb425a81352086049466a8a3c8b4f1cac4778ca711e2045c50486f91c121cc4a3995ad0b7249bc33985dd149e1404a4a8cd5147a125c2d390e59afe39dc1478cd699ab046c3588cd48bbb329c37c8e090e5623bc4788117141219cc3988e4f05fa4a7c3a29473024a28f450c8a450b72046c9378ccb2cde3b7c009800b25ea1aa438c85dd136a01d487252f58e563af44cd529385fa50bc7b44ccb896a50bc7b24ca79c121cac08b8a090ce61cc413f89f704ee4a4c6538125147a046c6654ca79c9e1bb439589f711de23c429f8dbb194e266a94dcfcb0d92426a653c277194d4a4e395867313ee393452750f3aaba41bc3494e4d9d86266a704c72b0e4619cc197811714120d644fb899b029e09dc94d90e898ff3934704822f047631fa837c5990b2e123a797cef72525376e97a8e48994f0d1c653906e9b77145428084dd1e7e1c7c2d68ec89b030bf43a24ca786ee392a3b5c5010e561ecc47c876b0e621b5c80090430b6e04442834c75a4ba114ca484ae7818a097463a491d8db20ca45738cda8ce71cac4f142f386965b5a08bc72b022e278c08b82f30ce640b44ee4673822e36ec4e842f39b761cac1b1832905e61bf49f142f3822e278428081170ce60bcc4ef467389be0d8c85a42f38a02137c2a88eef1b76045c395836306521ccc0af84611c520bcc7458f2f1cf50bce33586710ce63a24b408e8685bb420c4c342d982c634ca08bc363022e0d6c9f04117a89e4f6c395836306520ccc6ed8d81022e0b64740411785fe1bb439583290e621ccc28a850d0a0214fc16e82d702c6057c26f90f30aa2141c85a810101fe116c230811705e624740908ca70e2e4d2c3fb491d800e00241d481f1260a51f411196c885e70bcc0038009075207c4982947d04461c5c9c1960e85e704848bc8ca723f21c5c9a59603269e247208bc0130032002c08b83a903e20494827930528fa520496094f085bb143429f82dd05e5513e9ed872b06c60ca4199873104fe0b44740543f8dda137c9ff942f8b2e1c7a6c0c3330e560d8c1948e5f1b020c32a08c4db1e894fde2db83a8a7eb0cd44c953f38d923d0248ed00912394fae3b1962ca7cf3fe42478f67070a16643b192a2a7cb4f9400981aaa7cb048400381aaa44f489c6df53e3861a397a9a5cf170b4a580a653c711260a329c0b7934aa7c30d8c39583292e054f6e39583630652397a73dc76d1d013886097924685bb058c16e84df0625376e395951298ff31fcb058dda9b771cac1998363065236063998e811cbe0b5c3b68dbf1d1659fc12381f1011e32125e9cdbb1c4206bc0db81b51b0239ec5e9803d25bd11e623c93da9c8309dc72052398e520cdc1b48fad24721fca7c8cf9104a54f7e07180a6a75b162c9c7c6710bde0f7c30a537d801207c29b7c1c52d854d2e2cd857ea68b0824707533583b624fc4cf532b8b0618525bdc1c716f517361b9835a8ab71ffc432885d0ab61732972c0f528f14b7e0e99612a56b161c0d985ab0b99389e07e82209b9f165434785e49abb013406f8068895f12b42574c238a5a0ffa60dce27184607fc6e74c15aaa630540fb8de29817554c70c4c039806080410281f71ab9300e6018c0b03ea306a601c1f90406300a827c7a52936123a066c017003a033274dc4c9209d3116a46884490975784762476f80c6212a25ec4bd0ede107261fc441187d0f661ec8c431d360f7474f43d987b23aa41ed8c4887b30f641ef8c448f471e8ca9e52af924a0592930c0130032033291dd0630aa13b6676c835a81cb009407280689e6b1bd479a5211822a048a902c3b3176947e61cb92412d1d473e356950a87230edc1c84059810a03cc20b805892f703a44bd51c9810a58828dfc4d12475453e26b914e9faf3a847eb4db18a4636c25dac037176946a626c92f691ff06b447f49378a4a24da2c7c08f295d00d62c78034877714841dd492789ae249a303c7330c0d466e26d963e9b131be46c451899d4256aa337c58b0cdd417e10095fe9acf14746b34d4d88f235321c9c59307253d9e3768f66973b17d45ce43f385a20fca820c0ef29613e3614d95f09e4314ac96f4c938712324a5e0cbc1019d35466a880ce8123142c0484ecb807a3b2a18ac21906293b962968f8c9d6f4f840674ea5a7ca033a750d3e7019d3a5e098945a9c2f14dcace414389ae050a6e3c43b242136d6895959e9b63132c9a24d978a5a54ea6bcc4d925692e962a08ba49a9b12e4a084cc78a424722652c0af2ac5324eae580ce991b133cac448398a5620e2632c52729c10e4e01b83928ec31d84607d0412d5d016e97c81ab00b63c825fbc5630ade1bbc2eb96cf0db92fb60a7929117cf0d2cb494bcd849634125ddc1d32c012ed62c991a902f92eae02382ab031d2ca62c68eb69597080c1028bf6928f06d45d5494585120a346cb4943a4c238fa4a0c941176a368c0e08db4928325040da81b7179925065dd81b91c2d24fe4a0893f1af12506b668d4c927f06bc0d98e16927b4df4654493b8322063c2b292e2927316349ca4937885e50fa49ac9351b8e08ec6324935846a08cc64649339266) (q (ReplayFast.packedGroup 6 0x16e40d38013026e5b6a5a3c07712d62f52573c7310e663f2c996492b990a24761198dbe922f2ebc10f8d59027d241e00391de8fc703047cf47d5ab361f523b6c4431dc64cda3b5cd1d0e3b08bc6a346d784fe394232fc009236d165e26e85968bbb0e1c0678ea5019a196c2124597a0de1b2438b4401847a340a1e0d4c32a510bb64fa90f513e1045e2ee81170e560ca42cb873105da09fc7ed89e685db1b5c32f82ed022e1774395832908021c8c28082ff134a058c26f8551084e262c0af90b50a72053c22d8461020228144fd89ff13fa135c2e38067074614941e383c1168e43e236bc5dd0e56544232fc1170bba10042cb872b06520bb432f8a0309a6234446786ed0e621ccc39185011fa6241c3548a0109ba1c742479351242e3c5cb3b465f91a2233c37687310e66140477784df0aa21c7c4fd9217134a445cb6c45dd8b2e100437687310e46140429f876b122e09fc2ee832f0eda197c36b8eef09be5a9c1b996d30e3e3904465898912a627a47b9814f2dae27ca36bc32f13e2265413b814f1c8a0c6c3f18e07202658ca32fc76d0e6614041ba83711dde27c413b8c7e8bbb10047278731122e09fc2cb876b0dda0bb4280853f0bba15c42b986570cbe16e436b874512391b5e18386d713e24da44d746d7860e3bbcb53837701a61b5c5e9834513e6254c57389ec8daf260c7d189a28bbb100472789170b2e1dac37682ed0e621ccc29f892b060e177426f8b9924965b4c0038013002a401c090857f27e61b5a5ccc91703561004727892b060e165c37682ed0e62140429f8eef09be5a9c92583772da6401c5cc88e313de3f3c4c94b998802137c28a85010a7e4f9c7648711001a05bc45f806f0fed24ae48b84010b2e1dac37682ed0e621ccc39585010a7e247426f93ff287e1544b69871f0dba31d43468662923b23a447389f11b764b8451b491786b2100437682fd2b5a1cc4a3985b90ed624742cb82ed122e265248ec35905fa5a1c398872b23d21d14a1f938d0db924261ac8d808ed710042cb86ed05da1cc4484876b06b256b417e94730b72245c1ac82fd2d0e56b437687310a7e265c45e8f730cb636ec38c898d1322264c354843122dd245e0a7835905fa5a1c376872306963f543da90510ba20c6c8f58275122e59bc66590008ed7165c48482ed08021cc413f876a922f245c472476b8ed647ac4128ef725c23f544c4476b8ed61bb4398850d0a7e1b5c48b84dd123a265c4c48f73213609dc38f86c9060e3f2ca4989831c9e066c6d7491d8a3e3e8c4f9891d1ee621d42138698923b27bc4f988cd09ba4a6a485c2771f41242639182ed0b2e134c483866b0802546c7e988450d523bdc4848fd513252426376850d0a0214fc26e8f3f1ff2123c38b9043060e012483781111aca17923b5c8bb1f46232a36bc9931f4627ba2cbc9870b2e2774aa582ec8c57019c88e45978802045c4e985011dde5a9c4c389510b2e0ec417e83750dae26844e889df00c209bc1a38077177d165e08b89d3130e053c28084012d4e254426f88c9118e1bb439887450e3e0cbc4ea8f732dae277a200c2ed022e1cac200859713a627844ee89870c560d64ad6834b0ed6261cb52915b12a2418c963476b8db2457c4ed462b8b2e10044ee8987029e278426c82ed0e5635cc4e883470c56276c35696948daf261c3c2912d13aa27648fb89508c571cc439585012ae650422eec9af04fe27c413b892a8b2f177420082ed0e621cac3158a43132a04bc67289f10ed6490c36b85970b3a2424520834b06b256b473d8e8f1d2219dcb2f4909829e23a447387312b5a192432d834b145a4a14213932f14251dae2ee862b080226541768a4319ca27c41ac86af06963a52315c72b0c561b642ee82ed0ed61abca268e8c8ed70bb43158723268628ea315c5dd05da1c8cb52915b0c5626644b1814f0ed629241798a168ed7117c3c28a25121628c2315c5dd22b6109c280872b0e62504408c96a505da1abc315894b0ed6265c22f8785131e26344c88063074604f43d387a9102e1f448a08ec70c9256b44c4476b8e6214043959411292a3f1c26d8ddb04ee2624ad6876b20de55744848e6f1ce619dc70f490985f60ddc48489828ce739841bb8e808c57140439587312822046426c862a8bbb100408b87310e5614045018a0709b21774a088119131618ae0a795568bbb049448e85a782362802200c2ed0802552c4c34439829e5552200c2ed21ea0bb4aa58998875b27d47d18998872b0eb450b42ed822e1cac3398a09194e177452782ed05f626d450c85a7148a0e5409286d9147a046c3588400872b1cac47788f10a2214048a58a4b28de56b4324865b1466126c21c8a2712ca18ac1ca846307f1169e3958ca7022e282417682fb136a17745278a1900ce19cc26c85011336053c2d396a512ca0304aa845a7936a293c50c85c900ce049436c8a3d02361ac45cc8ce900ee44b42f444018e560bec4da93030a363e0441784a90eba43f466181c102790bb665386f91c121cc4a39872b0bba293c47788f1022e282428885012b5a16e493785a70db250f42d185970b3a0bb476f94950026002ca088a45143210041fc914b1496118c90581a688031cac2ee85a70db214043988511022e28247048ca70df2293ca1e88ef11e251ccad685b924de168c2cb859d05da525450c9411148a) (ReplayFast.packedGroup 6 0xf4c0ef82e705be067c86b90dd08ee1a9c3a686bf0a2e04fc3b5cb6b16ca07dc5a4474ba28605bc3ab8949261a3bec2d2800f0c2604fc2978dd90eb612cc25a94d521b9184e60d86130e9607dc61a474b9bde184e10281f9182d0426895876b0e9625c4191861322be2af4084806d277a065c34d86930ac6159422e866882132af4084810308ba4a3c2b185650b364eaa55ed2fb21265192309c97106461dac3a5924301b22af43098d1d18ba383c11d8d46957b2fec4b84aa380322a8600580ba92e31dac3a5924312e20e0417d92870c621d5c7659601015a040a4b8c97107020bec921928524dd25c61c082fb05fa490c16b82d10ed61d2c197912b03e641d49438d3103e641d4989902f0c5e25c47ff8c9694b329640f296cb046636724b8c1f320ea2a8412596ca8ed70bd44b8474b9826490c3a581f30ed65004197912b06e20b4417e82fb15792a865518a9f14aa2c6c5504abda05e2f346984a59957a29640a78729025e079418e910902b52f36317931303e63ffc64b8d9503ca2f3454f4d95930e279458d89e098271d2c5fd83808ed744ac943838106421dac0ce845d18264a3c9b381969827166c2d0933e833b4f440cb94650b361dac349869b01ee077c0ce819f01ae304c334476ba6ea405c0c88693267e158c2b286688e971d2c3b5863127de0c8c3ab82f505f647247659601000e02b495c80d68ed71d2c9219401250e0e0419091571a2634743b58d3b0452340c6538d951a822e8c1db89bea50f0dc417a82fb22851d2e92180d9250a5004309c3630cd61cdc9378cfb1a2634740d682fb04e60e043e687cb0f86214c0be82290ed634ec68185b9070a05c417382df0e96184c6a252858c624fbc1918b4f176e1d5c10f82f505fa402498386050e5e11ccab0526f933e46dc16b8d2ea4a754544cf524386fa0c8c8958bfb279e34d2908c99f1a3a340c8db81b7202e35028dbd5911a39462e9e78d90a2bf3c6c0c79093807a040a7a1cdd70406380a6afcd5f180a35b23a5c74f0e963d0a83ad3c703d250040818011001201d27b2c45d083d3d0e35390d68fcb053c39481e50fca0c72700cbff01122b2a687c1271a552ffe0938c0317fe346267cd4190d25300e0938d0e97ff07d467c4bfb848a0c8c1908c0310aa30549e38acb97f62b2c67c820117fd2fee679958f17f5300e0f282451a2507f660181fc9bcb1ca40f2834d2b4241d26ecc52f22ae5bac8494dd58a5e125a6cac03d038e063a65bccb71bca0a346ec4c1d9baa30741028e00982b07ac0f48c138aca5c02605cc1518150bc63788f6505e130160fa81f91b292ba60fa8201183d07ee0fd8d6c840f17d43448f4283fb462c0fe820715d107f660281fd182544be0fe8e3a9dd358c46bf491b9236049432f852f028e3ba43aa4e958d523da2729c0ff0d2d385600c800b016507ee6eb81fb185135be6068d6d03ee357a6b1c74b1da532e601d81208fcb1f943dd920097e3269c4d689af1352046c8c1467384ee394a122c3730ce609124a4c5a5251d19ce1a686728f63072480b46c3807a063a122c323048a3a544e7837703ca379a122c321064644bc12244b984fe09f42ba9288848b09141908e9506ee0c8c0f480090972065c2b281ea8973279432f891a848b0c8474a8323139e0ddc1b987510e921d3c25c86c30f62080c0fa82451bc51ec64e7837706e61ec470a82459e0607a4a0081eb1c1e024c983824508e6145a3d8c3771e0200640f493e91b991b0e19083231d2a1d3c1bb89cf0d8635fc9868009008607a460a46c39ac6273c9868009008607a460544b98e9e0c8474a89e50646273c1bb86c50d8628fc25c89f92c2209dc4a48d6f040a080c65c87b1251e046c5f84d6f84ee381a65cc2771add12e674a86c5147e1d243a886a90642279419189cf06ee0dcc8af84b9136e4e0c0bc8d6304c2259c0ae8a471d7a267225cc6c5147e23d44f289cf11e646dc0f284b9133a046c1a58cb889733c0ca00860103d2091400c80931e02145c25c966ea36f1b0c35c8f6b201e56d28d3ccbb19a207e465b5163869626726b8c0451ae1457e23d8321024945061a78672a23b4dec1018201189143f632f95f92665055e227834b02ad248649090ce91c34a4422788e09dab3b549504c0785d216e487e48699d2e226a341cc070c9a21a434150fd834a069c37c95b695632af43288ab082af03040a781571f92452209bc13722c543e67d089b4a1b7045ca3b50718dda045c3b95043850e0ec403b5031818a46127fcc34920613e867d08982909b21347624fdb9dee4efa7d0cfa113453f3eb30860d0fbe494a7d0c439135d3e7e26c906c984718cc68080af08c63294111877f0c0a308a7c0c41d083e192405f95950ed13b8e1e490da9dbf13a414c4ec989be4e1a41bc36b0fd61fcc7dd8fef106d3a5e3d58e97023246a2763c12524220aea74ac373041d29e61998345069629e2443c14f066a221a747d2072dba1c7a73dd3f922763d02733c45922e939161bb8d1c9c83135c40387ab234d0346028841701ee0342704c66d2765034604780d09bb7035c9434dbb8d721a9a6d7c53107fd36062969070999713742614cc38eb614c405a4ca783924e6a27ac4f509ee5a8c1f24c7fa6c22f5263ac95d23762a1a617cd1d06e638a25dfc6731a692e660b0837e826f1cc437c94732b5a)))) (q (q (ReplayFast.packedGroup 6 0x42412281f3026a2aac9e38d58826b042410382a3024a091417e86f103e604d4016912b0c1218bc42a9313013203c407f82e10e5a1ae43538759214a333c13a84ff08420b8c173934915e90b9e9a48aef25fe2bc2171ca7714e64bfc53a42e18c5e07cc42a931305ca4fb45af80870c3a18a427e90d70ba65b7c38c84ad0e8e1d3458c42a38212091417e896912220b9c2fe82e3019e435a103c13502120914895820705ea4b444b4837b0bfa0cbc17180cf05c205667dc8463245e18bc0ac4207821204d401682452256049410383a708220a8c284898685471aa4667837505f60a8c27d86b11366092c1ab811b197910464f28a510d6228fa1d3d12b08220e9c27d8ebd0a130d5c6ca44fbacda28ea208c99d13ca294451495a3147d0e9e4c382a3933226741e88992840f3ee4917862f0e5a14ccb0d408783e6140c28785090a2a2edc7699313010e2a840a84135840e0bf4084837505460b8c27d845d005a0574122912b06c604d41d3813f0c624c6410f80a92c390e9e430862f0821081e08482a308ba00b41228363040e1a5c32a8916840f0424122837b065e0a8c171812509f61174016815d22560d8c318862f0c52215409f931309fa03ec078856f08ee1cb41038007074e1a2421084ff0eb21ae420843a783c2069c3fb8a58840f18c4317931305ca4fb422e853d0176006475d83a70e9a081c66790a515be078454f8aed15ed0b8e0168109048a0d8c17a92d112d217f4171863109fa04fa2fec00d003e048c81a44fd8c5e187442a931301e24fb41728a572b4a15fa27dc10902ba2652208ca4313ba2884ad18a36854704240ae912b054618bc16f42e580364f2a151c10902ba44ac12282df1f72118c917872f27461a5a09ac34b069a2a62016c10902ba0914895836302de00b496889690f2604d417182a305ca48bc16f42e586c60424122816f005a4b444b48793026a0b8c151815d22560b9434b846305bd0b961b18109048a05bc01692d112d21e4c09a82e30546033c0ae912b0bfa3ee416f42e388ba1a6c34b85ad0caa15fc00e8387071207c47b280f10446184c09f42a382121e4c01681351222091417a837b065e25a4968816f2256033c1708fb908c648bc0acc5fd0d2d04d63c98109048a00b417a837b065e25a4968816f02ba44ac318862f0c3a0b942bf82e7026a1aa4151815908360b7c170c2e12c4a28c451292cf13310b86b128b81146a28a4967899c85bf28dc5168995148e053c90087290f6a28840c4c53529a1056637d85c1277a1a3c2ea85b3278a0bbc082812b017e4c040c48a432c4a151c4228ef702b226620c4c189148e58942a39519109106263718701257a21da09ac02d05ea05bc4b48109048a4b4430e815d06f61e4c172857f05ce1bec318813505be16c417041358df61df415e8189033e048c09a82ee85bf05bc0848245005a4b444b486310c5e057417a837b0f260b9420d861d0afe0b9c37d832f22560b7c17186990b6e0b8627082e085c703fc08081df08210b8617085070eb213ec27e82e288234c040c9803d12824f4408284270d16104473a8ab12c4a15144228fbb234626da208cab3157629742088abe883711747ee42e78d8e4b0a172c63112d20e1c0108389001e033c9f68123032614f47b2841b01ea077c17382e505be506c15e86c709c11e4e0848245005a0bd41bd832f12d24b440b7815d225614bca1986d30eae35ac95881930f26067c86b88e911da22f458d88f48f27431429786d324e60a8412292d105ea522489f441b82de4ef434786890baa435c00b801d070e36620cec5d521b900b60b78109048a44ac0ce8631169e2edc3ab85a5005a569c07880ff015202b434b819525be16b40e485df1a9a106c29796b11dce144486e8669070e3d9220dc5a5032a072496f816f2b824c1c5678f6f1e6a0bba016c109033a18c43a582450eae057406c822308363c5ca4d945d1a02001c004841901f200b43338692805b09143188427044607cc1b1866b0e6e1a343c9837503e215b42f6872f2832069cb5894330a3200b442987cb18e601f461047cb8f962e3c0da8c6290a72fc44b847cb80fa24ca016c02d126a32ec13987cb10a62d94499493599762e540da8caa805b24d470c802d184124d649a8933005b00b43cc8781125a185a4b8ca9f10ea29523c9c37b05fa50640f8474b820243b434d441b821209140ce863104460bec302903f035a1d5c2d28bb7169e07cc0b7912b06c619ac06c841901f211743d280cf08361a4c0e485d50bbe353486e85170a5e049498381f100f61d2c13987cb0f2625c25b2cb65046a08cc6294b65996232b49d68cb292e325c4016893292e33144655824719a500b6016892d01411d2e6398da3048e386a20dc6010d1a52dc3344419820a4c9434b419d82de04240ae824522560d8c8ab914305f630543a5862f0c524beca3294990012002c007803d02a225c4082819d27a62da420d813f08e614bc6ec8dd5083212cc25a8efb0d321ec4177441b82de0d8c122914305f630543a5862928ca003c5b493d325f618bc9598b6509fa13fc297874d26ee481c86b84e10dea1a9c17182df083630bc5a4cb4916d707dc61b4b698a224ddc86e4b65982a384c5b281f718592d965b484190d321ec45a4cdf1046a36724b8c61d0c5218bc084824525660bec1b1845d0d1e) (q (ReplayFast.packedGroup 6 0x23c1518e2921ba17542d9830f133e251c6dc408f82de06740c840878206021c208808709360d8c28a813f02060914103808f248a12e2103c1030936021c103904d0e421a5a047c49b048a021c1b18515027e040c0ae808f040e2aac9de841908ba0b7a25cce13185a081472d449b8972021c28a849a897340bc043808f005a0e0419084b9064217f228ac52f010e145412046558d3204040ef45fd97f62b0225cc4b913e215b613b8d1e8a2b0c840438f030a5e081c28a87490ce5145629780870a29126e1d59074840f118c3178f030d2e1c8481f4201860e1c62047c08f0207021c30e81ea812b0c0c56d408f812a023c269808702e600b43ab86a90206109c231845d01fe08040678aab1c1e1a4c2e0820709361cbc3ad85190a5e151442388490ba2210c28494090bfa45bc9788655071a15b4507465593ae244451245fd942228ec88f85df135915b68b783bb142e24444ea450993d627a44f683bb13dd126e3ab85a502e615fc2ea92e30325081e2ba86c125c64c32081c08702e60d8c34b869b085618048d785330e4204149de8aab027e2314173857e812b023c043802d012a040c34b91af0e42041a081c7570702040c04481ed0aca15b439786010eb61a4c29782e28207118c21387570d520e040b9820115560ab48a181d31d961a4c8d781028403134c4dd89bf13824d946b38849138a210c570928a812b0df41c080870c5e18740f680950a120eac180852f040e1d1c24d408f810e091432a82011e96051c347808f020d08060438245040217f2353cacb2421080632a8087048a13f423182011e0600b419087490ea21c442898673893607a232ac0870caa1d3c2084655810e09142fed0750402021c1d5852f0a2b40640f54201848a0c84043940104024d1455e86970d26118c9de8d4b0205080604382450642143c01684b912361d3c27e84630a2a34542fe8d7b158608047ff8c308bfb021c12283210a1e00b425c8515040633d228acddf1375143e1908bfb137114260f68f4b06ea0044004808f00ea040a27ec697235e37dc083449b8012024c32f84af22f11046707869285c70eac38885e68153148474d4087810e05cc08480a9005a091e1a6834513f1042619186310eae00b47528fcd19fa144c1d592d10d820ab47e58cf9201102a604383230c621d5c354802d01520eac123830f02120ab465293190112199c34b8693084e119422e85c126020b7cb1285451092210c4228ef705c5091e31887570e221a4c300866720120024b004109810e02a41d583230c621d5c354802d061e0ab465293190112199c34b869308ba170423282468153021c19186310eae1aa4016852f2d4a1b1417386d31ae609fc05485c1245e1a6c349845d0c92199c1b080090cbe45e4262867313d627a44fa84110a3a126c084441194fe2c2c57f92e926b502a620884fd09a604c405483a689fb290c09884d9015110464f889f9237e27d2043c02d010d0e9e528942313310b8e90994091331091e4f489eb048e2c145838b092c4a2e02123c5210776042653d8aff160621f458040a99e4a4962043c32307020dec318875702e60d847528fcd19fa021c10585a5015207c48248011001245148b5865729ee1d2c0ca84190d1a077a054c3230c621d5c2d28653260e1a4c8a28183221d021e191863126322ebc07f86530d2d00b60848245005a02a42978087048218c4a2996b084832154301875a810f00b4084824509321044317808705ca4c4c4614087882218743148109048a00b424c8087074e02a4173857f04824db427d424188221874314862f02120914016849905c6057404383a701520b9c120869901fe04040f093c0848315fc34785b305b64c4c07882411be236741238c6a848313f46c582411a9d13f60fa96ca88230424122802d09320b8c04383a701520b9c297912b0eae1d6c36986cf0e5e10442bf8421262610ac08084fb0d2617542d9899f0e6a2f4227dc5ad0b724cd2215c6970b5a1a6a210c0ff2b4e16b434b44118ae60a8c3348e5315550b8e22e8109048a02a4297802d05c61d5c3ad86d30d9e0e9c5b48d5905450e9e9f6931311890b8e084824501520b9c043802d0c5e18a427e82e3266a23140b8841a85cf14bc39686bf0eb10b8e3148109048a021c01684fd118a230c30e86290afe16cc70f82e19b7208a46f342db85b637f475582411b850b6e2158ad715a210f456342399b3a07d46d24135870e3d940674087826a18c442a8086840f197c004925b1ba9021e09a862f0c620bd4054852f005a042412280870eb21cb4103931313724bf4a4a82831baa002c92d42079ffe3632043c1350c3a18a4317863105f60bd40848375015214bc239802d048a44ac3a386bf040e08e4043931316be3aec28b84fd07a508e635f8473054626e417082d305b658b424486ff0afe16f45bf823916e10b868c5899e840f02a435f81350e8e1874314863105f60bd408483750a5e11cc016824522561a24103861d0c5218bc318808726262d7c886851705ca3aec20d83d2826b0bec17a810906ea02a4a19852f005a091489587570eb61b3c35f872f175e04d498980ff2b4e1a5c2d685e6826b087c1038134854705d49f58902840f267c9e78b631b2104d64cf86932762462a054c02d021209141b18135027e18c498c821f015203fcb0e4135805a) (ReplayFast.packedGroup 6 0x4ed411c41358352001c00880ba82230ee41db91ff1c61040e02785ab2355025e04380fb01fa03bc1c0837d0d325b0c11c93311a0902460d981bf04722dbc5de408f933e024404b8e39036606fc6d5808f1785025e0de81bb035e2f7c0478dc48123364c6b681c1036e2ec46a9808f81fa01548b5869880d700b4045806b07560b9c18083b100b648bc7ff962d15460a02035c1a30701016e0458087005a016c989808f01220b9c04b8135052e040c18083b10546197c97e86cf09121bfc0d087470d3e056434981110b7201ac0ee41a180b6021c989808f005a022c04882e7026a0a5c08183b116f24bf424486ff0d9e0c04151852f08e648bc3ad861d0836435c87e8007001601b40ee81390b7905663a3869f0d2616dc2da8506820700b4045805b010e4c4c09a8091012e0c3c4cf90390e5605648db8375020505664cf8b6f2a2a0dd49e79414826b0e0499a81a3276a267c34c91170936364c5d881c11ad9025e39a9138811f025c047808700b64c4c045922f005a02441738135034205649e081a383b6078402a916b0595068602d8087262600b4045922f011e024409a82e7012e0e040accd7304fe58b209ac2e7058102461b1813f07020eac0484097810e016c989808b06c6124c09f95e90123267c67d8d41037a3472047c08700b64c4c045802d06c61d5c349869b08ba033c04786c5122204fc1c0837d2bd25b0c353408f8eae023c1b1813f07020eac103408f8eae14bc17386cf0da61d6c151827f0d3e58b46b984fa80b7022c043802d06c605bc02d85a5012e065c00780910c261a4c047813f0a5e2b84889875b0d3e0d842dc8103a79e1afc717408f8122021c309809722ae023c0d683630cd603641c083ab08f63a0c68e82730f9a3c2461b884f1d11024602d85a5012e065c01e800f011e05bc045861d01220e0408583ab038a1a2c1738dd90afe12c425985be8123022c917805b0b4a025c0cb8009007a1874048874d0e8e023c005808702a2040a048c50507a6117434c80910209040e2d28197001e05bc1b184af2dd60eac09f810308ee1dac28b41038db65b7c2bf409780b61694016808f02de022c043836306022a0436986c1070204fc309861d0e8e1d3404b865525f20d8472e8fca812f30642bf85bb0b721c0202dc08b245e1d5c02d804b24b5016e3ab808f02de022c016805b29320a84155804715020e0404b8655020640e4395836082071d5c31481230042525c1b040978eae016ca4c808f150205bc0168c190206068473e82e721ad016e047875702de022c0168dd507560e041bd871902ba138404b8c190206001c0d0946521ae0af423b86a300b5040e016916b035616ec380409787021d5c047816f0116077c32a80f500da519415e809701af0e2409a4097870203d41bd87570c52021c01680d700d6025c3ac872d0509025e27f8503012d035e13d8fcb06c1023e045922f06c6450c78392d10326001c01e8047011e1bec4cf80d712820ab43ab8dd50d165b52047d14325a2064c003802d0346023a06bc36301ae0e048b4813e81af0d8c1568dd5027e57b41be408f8116450c9688193008e00f47838363011e267c4a082ad1baa04fc6128d40811f021c0ac408b8a66040c16d816f277a022c0ce81d3020a450c0c98303055a001c004800f01ae2da43ac84ff26ee179a045c10305b605bc299802d06f60b8c045930f05421d5c3be86890baa104486b8ffd06c1022e171837b05b605bc2998087005a023c9e2804327da175486e8fb90176022c3038757057a1a2486b86a30e0345141b0460782de53dc30e860706c1023e04786fb810e0b9608f8e2885c70b6c0478533010e1ec494786130d1205665a48e28823f2dac6fa408f82060b6c171816f0a660d8c09f852f05ce23140ac811f0322023c2ea90d70eb5047e172816f0a6640e48b4811f21ba17540c942e58a5e074c8a18bab1e0e0ab424b42e3a77a0e040ce810a85b7021c01682db26261c044cf82e50e020b8c043802d06ea1bea39ac30305462b8237dd3c30df51c06171808705b6040c0e681d702160dd437dc6bf1bae36ac11e8e2e8d7f1afc6e0822b1b3d1afe11482311bf10b8e04382db262600b41b18381027e231429782e70b62267c17180f527721afc6eb8c7d047e36aa35fcc850ce708b46fa45fd9bce320c11f8db88b6335fc24d93b91c3e06bc6dc42db810e0d8c16d838127da03ec9b6813f0a5e0b9c171899f0a2b35fc24dd26b17a10b8e29985d503b205c486b933885b7021c9b6810305c61a2430e862f005a0d8c24d899f05b60b9c09f82e5a36e4ee4a8a42db85c618bc39b825302061874344849b05ca267c2088533010e15fc2d885b3236e03c442f82da8937104429983ab0baa0b9c172857e88230e1c1c4841d019d0b8e0818087005a1d5c6ac86970e22081c1d58301076214bc173875b04fe1444b16848d07f23ffa103c363061e267c369813f276a46da081c0870d1e040c07f80fd070206741038d5924a5081e08180ff07021a3c22e80cf08c614cc1d585d50a5e1d6c17290dc833b074c9e241038d1e1d5c22e80cf010e00b4309810307021c440ce81d32d7d06763ab83810a6606741d582e3133e16cc8db419d8eae1c44299852f0da61d6c18782a30339040e34780870c261d5c22e80cf0a6600b41b18101027e14bc36286d30eb6))) (q (ReplayFast.packedGroup 6 0x3a5c3db436d89da18bc30f866b07aa05341b68629075619ac2f485a5160e2cb455b81311f06135c03391b48c530f540a6861f0c5e13b43358e7906db1a9c1b683ab06ea410c4b585e917be2f5c1a785ea86db0db48b9812f226e2c1a1b6ca7d06da2a4c1a4886889db0f540a684ed241228da276c3d5029a13b4314895c89db187c181862f07aa05342768b09167204c429484df1d9246445978b35084e2a5426b8c091f8a4242276c61f210e13b431783d5029a28dc2948ec92322109c360834f22e6409c57e46c194fa2a1c54684d70c960e8c5b991fc8d4f057435346b3889a4272355c99328a228ea353cb3716721b8c89a8a8e8d47171483c467d8b8219a64c98a11212228aa32ac3d5029a28da30fc3d5029a18bc32a86690276187a334cb3914ca2c1232acae515ea3e0c1a4889f0f764efc53b462f87aa053430f862f0c5252b48298ab5166e2ce498085c5293e2a3a317c2fd070218a60ae8a368c3f397c1d58b468bfb053c7cc45bb85fa397a2dbcf011d190db696c8a7c829b287c1b689ef0262264c1a3814f02aa3bdc422814d0b6e28e21e6d08313250db61e68a01029a28e4199825b06da1fcc7f785b7991a28421e6c993029e0f3489595b1147913861ac82fd09c10f3651f8993029a575451c42418df255ac8a383cd0b7505362fe8a010482238c4c993f5029e05347d88628848317f45008a3f066e1ca41209647147509062fe8a01147e596c51e861f066e09044ae8fbf08962842120c531058216dc4e283270481187e30f89ee8c5328ec8c48a3c8c3f17f4500833111c640b451e900d147e462451d84892652276a2fec5fd147a1876aa58992848309049b64607ac6a28422fec02d0c5e25744c9854102c2134c09785fd13de44ac51f92010f6e1eac81d8a108bfb484c1a387b50f6e41443d596c1135a0eac1c083210646276c4e282771a2a34ac0fc83168b771be4ab590c31b6a12241549412879b18cc23180af1a0236bc28183cd14b6376a2dbc0af08c618cca9c903f0d2e10ac2dac3cb0cd11696a428d408a67093c68e4507960e2cf47d18af28a07118c3198d0126e61a6a27dc1e5180513b63948727168113861f2907085830be437885311d4240544b486c7096a504c160449b8a620c8c31d9454891355ac368872b1d423f5c76c919488ef106411044218d8e55aa20dd2cb1f92570a1f2c31f06f50f4e08b921a867b187cb2140b181625112185cd8705c73d2c9b642db884a033a160ceff0e310a8e19e84d306d20a8c7d542b7a1923b02151c4e92b050a861a28bbe852f177c747428580c64542140d353092109ee326825b2c8905361b194f915d60c444ae4027825e0d0c39295bb0d561acc3f587ed0fde3eb47af8ef7238a3e6c3d5849d0dce052c0a695c92bb2051485385ef009a009c4204239a4e22222103cea728fe3aa20e9c4332ace06820acc1d302b1077e26a8e1683a71e9415b41b387461c940d941bf874606ce1ab80c7230906ae8fd84ed23f906a632587250a4a182c1e39671101e222439d41a3869e578a0d0c4d700ce1c2a0acd0df209e5174939413589b64d5caae8e7a8223193c33e4109a4c60e4a05dc0432c25025eb128546811f16c449f408ba76a0c2c42f4087997638741468e0680d7525cae6405b811e3922016c05b0646021c24c816f0c62088c0568757005a01ac07f95a7084203c434b8bbb01ae598c045945d29ee194c1b0408b80b60c8c04384990c62088c035875701e202b4ad38bbb039217f2035c05b0646021c24c816f005a4fbc1be810906c1016e043802d00b60c84122806b0a1e022c67d8d252c223fb4048cd49051e328a045c2451a5e09d4122808a811f35fc1458e7680d7016c190802d10ce0914043806b01170dc49bc406b80b60914697405b805a022c917805b00d6010c04892d103260c041c080ff01f6023a048d465261a1d5a047c0430d361a6497d83010176077c008916a80d7024404b802d0116016c035922f011e056434c81110fee16e409a415981fe33ca047c0870122025c6aa802d0116016c035808f1ab218a43048adf013248bc0888ba90342109c232845d0d1603fc07991ff06fa31846b4832f076e08fc0ac41a1812e0244045805b00d600b40438d550d3233cc0788c61047e4ed46a7411181f633ca04bc0910116021c016805b00d6068404b80fd01de1a6462f93b50466353a04bc1a1010e016c04880970466317c0788cf0812f022c043802d00b601ac0478adf034202445d381c1245e356431480971a9e04443048099005a109c232845d0d1603fc1be832f02b10686045805b005a01ac04882291a9e044407f8cf682234ed434c4097a3fe360c1d983b71b0a03f45d64091810e00b4045805b00d6023c6ac862915be48bc04881f5012e47fc6f483b3076e37ac07e8bb8812f022c043802d00b601ac0478adf012206f40fa85871ab218a4917866b01b247fc6f48037012e1a649da823902062ee4077823318d5025e07f8d088123022c043802d00b601ac0478adf0b0e35643148609013248bc33580d90122025c5de80290222109c232845d0d1603fc8ff837d065e388c1db810302b32ab45548aa7154a0f1c28e813107ca203c3e982cf2bfa1b848a28aae8223021c016808b00b601ac0478097177a00a456f80910b0e3564314922f0cd6036434c81110206) (q (ReplayFast.packedGroup 6 0x2a3626c88430f564a34aba92be950f20745304a83a0de39aa381d2e72aea1c0a540c227043a18840f8491b853a0a7c7a044a5818a12923b3c2a705523d02252c6510682096448d87672df21fac25284f3298d29fe2318f1094c30f1c53042db870e0e2416d4a7b8dda176436686bb14f529f6a6b8f2694f71bb408b94dc94ef3d049fc804909be3f1c8ad871702be11848b04a75a3b248aa539d37f070a124c362852f09ba1bb490e872b2bf6165c38b85f51eee3fb46dd87630afd1b26067845d0821176626e86c90bb21c5a536c0cf0a7a47c2534c12f1ebd2986214919894bb0d745418e80906f0d0441b48c384b2230a52dcfad06d212a424e909894b31944530939294af10f488f4a55847e36fa51bc41f019d26e60b9936c92e31bc417c8f5288171324214840a928f1c949a14935871a3a0a499c5352461246e1a08fe48ecf41843b3483784b220da177c5bd05dd245e1928f6287430e841df490388a645da2dec4c30b7a5932472c7ed29dd2316b4e94ee91870ccca14487d8b823e52242d2ef09091b4632683410e4a29b231cc64d068229b2313c6390c4d18d63688635211d08f611e8c1090d3031c1d184332499219e031843517b9218623d87370d6a512a42fc21f0176088a429c21f2976088a2eec68f0d122b4c8c8427985f20afc13c45d38712177213cc2f90e32174c2ec8f73200209e2420cf9d2a350afe0ba800d003e05bc09182be8673425c19c45f9893a17e23a6c74d25ed20ce2ba8662906318ec84747cd88c24282253c3c7018e493425391da8f970be47ec93fe8f6306243da47938a56487439586c727fe3d9c3aa83051e511df6288921a8ed7018c21a80ec8ec304bca10474d8662537a3a5c7ef095243823a3c64912411d1629a86e50b8610cc81583a310ee45b440b935c8e772224aec47358e4a0d04b234491889a1244403870a8e5b4cdcb2788928e17136403190728e030cd437fc12f04b641920d0c1a100ce1e1c40646e7813630ea35bc1c1217d181e2ef8183287513b60c1917d26be087a103cf852881053612b8e38812f264c10384ed005a25740a68a1f012e2844220806311c6239494880c10f7220743d0925101d628ac04c809b1e4211644e28245107218c498c86b716d113b651c86e712ba081c3038a3f225613b2303c9930dce257409792010f6e1eac30346e7812e081c2958993025e21cc341ca11248e28aa179c25d0d05081e4c9814f147a1c9c0a68a1f0a4a04bc04b820712ba128451582f314721e1451f92010f6e1eac303895c85e725745088993029e0bca103c993029e28f40978097029a287c0ae8207225a119448a855909fe140451d8a11096212cc3738a3f0f0a1dcc3b88a2b2a5e0cbc324932e8dcf053c39385250a720d3c371917f1f022264515952f078e20ca103c993147a053450f8a390c16025c0ae812f142210fc9238a2b08b645d451d85c3040d17de86d831f106113863768445a69e17da04bc445147a28dc269814d143e14744c980971efa211451f8ef70dcd111651b84d3029a287c28e84451326025c7be8439108e28fc4f78f9b09c24c7c4e2461dad8245647664445829a287c51b851d0c3a1bfc51e8a3b005a25742228ebf108a3bdc37392c5147d1bfe51b861d2602053450f8a3d14724d8c4228ef71f761b9c8638a3e8dcf44ac4c9921313dd187630e8a368d5708e499b46a7a6163b32334c7271f9d195606183a3086a4932317d19f0ca2031460745b588561a5c1ff83c90b69053632a862f25b6053451c462f8caa05340ae895d0c5e19a4b0a86aa8cd314a4548812f226a45cc89b86e113e62cec17e84df1d92464438f8b2b1666109c2e090908c5f28fc0a686550c5e05744ae8a11132628e422f87851456034c21a95e48c5f14a42ab905325b6114c4ae8a91165647dc59943ff8d360fe46b883fe8a0f2b9c8ca414d829a1954283862f24120dcc51f9141132518be2838a3f1476284426c85c320f1141e32a8529029a19ac28384df1d924824b539355019e0dcc2b945078caa14a4317814d0a0e155c829842708a62574334831f022e51dc276466995922b745348ad50b864242283c6550c5e05341b1824506e604fc0ae831f12ba045ca3b87730d4e12cc28390a1270e109c50885c30cd118be32a85290dce5a9c4ae82690c5e264a2b9c4df0e8a1bb4a1f80150ae605c4006816f0e3e179403881d88df7170c3258f1311f51b9e32a8529147628442e186e70aae414c21384530cd22572373ca1102ba2574134844d1c6e114c33446c1863e436a353ca7d18ea2a4a0a6c14d1a6519f63258760829b05344e2865502ba264c4ae82690c5e28ec50885c3089a19a42298e848c5f14a47649191142228ac21380631812030ca9f46299c1e187e301921a8bd70c0c83845a58b860e8c12e91d083a70d6492f414d83a6053432a85a50756144c2f59053208625ac5d145eb8cd60eac2f4851302ba0dd4821896b17ae2f7c2f59485068e2c1a2d2c3810caa074c0ae895d09db264c4f78a11029e0d1cb6b414d829a19542948ec923224824b53842709da0c0c1ba907089db257426f86ed0cfa1c7a0e9c14d03a60db617a90da83a7511c0a6c3d5029a187c31784ed06da2c2459c8b3f0dca13642d283ab15724f5444087af0c525bec59781d3166918a635396c112b9169654a83472426) (ReplayFast.packedGroup 6 0x12aa013c0271eae41fcadd4ad386d247143f54a978ba202a252ec4171dd5296605a80890ce5127611a8dbe83571ca40d54445a1a6282a173c25d04b6255216cc447087e255a0e9c2e703a6127416c844515f928b6acb8a06888b1e1422284651d0a420c4fe89ff085227ea222c78508890b660e982d88d6708bc6fa449d85ce074c4c58995093a2a5a2ddc889263d0f5e0f289bc83a70b9c0e98a5d07ae28b42dd86b2945b245457843d785ce074c6998b7316ee291c5108995029e0d3c95487291112284c52c8a2d02c200b422e8a451d0a1494aec920107ae536a52ec1d305ce34cc52e815d15ea38a4569896328a2259a57ac15d15e3252c7148ad381c23a1422c844481c3039c07080e915e929760e989359486206e523945113291d6e4d990571369074e17381d310361e1448a84458eb6111240dc2e703a6174c4ca8a2111ce0d2c740835910360c1c9038a1314f6025c9208934903727c44d7819b1b7e4ed45b388571d1632143eac2431be9074e17381d3093a1e14578875b81a63214276c0c1018e256a24ec7851322263c22284651d0a10a44c644459322252c069881a83a70b9c0e9802d22562654521895f15a627c40608631190a585c714942704aa13b44d741d3948a265452181d3029e1c9c4f8834719ca277472f8301135e38a48c089170fa90b9e22282e705b212743ad8a5d10f629dca508e8315fa2afe4c7898d071a264a43dd083133a266432683370e5259a23adc49d0a562dd45bc872b0eb621ec7bc93fb02be03e47148c85017a19ca43dc52b14c63a1c841864d932e26642e1898c893b262c3268a0b093a514450396ad14ee21ea326c52b1fce19343c986c510f7274c09285a719b919364fd8a05157e281a24ec35d15f63a02173c44505ce2c1c326887b0b762264097852b2d4e45cc954913512a627a43d3849d2075226658189f890f722ec45e899d28d6261c532898928660bf404b811b10f519362228b0705ce14ac326812f16222c5c43986651d16226458cca490c9628c244cc729069e053ca208899113e41443dd831d0486056a58bc12f226e38a4524825d12c52c460978a29149a286c0a7834b29825b5c51a887312cd193e526864f14692c2e514838d14352c268b989f48d670d84740834d068e27e2326c999133a265c1a6864d1d161994439894b0d662632583c2e7160b26545208a4724fa431a173c44516ea2de439582e70a56515405e8df5225638a448bc229045a08bc48b40bd8bf6181405e81f085cf11145208e5f225627c49228e2904ae26bca5683b106020b9a57ec35f1d022a1619a8a8495db255406189fe95a7271c510895f0172026c61b4a97933a0cdc54b483d9462053c41e4ad1940e1ab4500473ba9d64cda355c9fd21022562222cd330d562bf439d899502ba265c45d898f133622f44a5860b088e3a24742947d088a153c2a6899915a24e2c8008ad30ee92b462ce955d1d1a1ab44c946ab95fa1cec6998ad1148a28843558a4095a30574576896515a2292a576caed03a627cc581c34715b92bb63558a2302ba2bb2580c6ad28612bf65808afd132e263c396899a9603420c57e4affa66e4a047f44afd931627f450486ab14092bde8b887ea888b1bb426f84448e771cec57b8a97066a0cdc4ce4af7931627f45048a0515ae282a54bc35f1d011cee54b873b15e30574699473b952e2bc47148af71446265c525873b14992bde57b8ad112c92bde12e894b24fe259a57acc8518fe30da578ce2915e2288c4cb8a4b149a14948b992a9110a27cc44495d714912bc6578825d12c92bce57989c9144618445254af395e6094c3078a2695e718349364af18c162bb65688958952f2bb43048a97148a28844ca8ad7148d2a5e5a28b31152e2d0c39dc52525521cea576caed1d112bbe3028f2295db2914a838a20856308bc74541ef85660ac493941a3856651d45ff81ef1595062639481891132068a56bcad7266d2bae0f98bfb06592b9e79f809695cb441c8e74ae18c22312256fc2451ef12b7672f8adba8ae3a0256bd2a911110b3614682cc95ab05749f74ad386ea397a560c6431d3d22765608b16903b356c32592751b8e12a440e889d23a92b4612e8e28959f08b46424ac98cca334a53bc6f10d8a29da563c6c5024921ee25d966a8daf226c809887a886736fc1198229046a32146fa93251d1506ae21984d70dd206aa216c34d14b106a621681a88357192c1d181aa85cf09dc17386d695873bc4a934ac18b4a2c4248bce8b244e3212045cb6701150b2648b81db04ea06641644981815e260255fca632709140ea7b90d70ea9121626586ad090911de3198503015e11da2d2c43b0b49230e35688c2950f2d340638a870f712af676189f295774e1c0674aa584b638e2247c4db0a4e123c73d87a50b32077253fd1e12335142e2858aa4815702ac53f4ab98b06382255bc0f1246d2ad63789292872316141c84ab38df25b422edc02d0bb5143e191850e8b1f03d42c7466f805619ba558c58720bd280604b8a00955f195c329865b019e15fa556d21d0ca6195cb0380cf1ed52aae19796849553158c6b2440f8e52103a553c4cd2d312a9627f9314954706b46c84aa1889a56ca54fc27127e1128e1a784a2953310a48c34a958236480a549c43521212a465c6931701be2e12547c52709b6089c10f80892a59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a0c61b80851d0a179c5a44085810a00fe7148003008a00fc7428069186e361c5998d8f005e0384001804507b6029c3ca87c3030101a6714800326c232140228f4b0ce500fe6c781d3000601145bf8c37005e361c714803f1d0606045a287c50d161e5c7458f2b190a08bc019cdf50b1e34ca001cbd5000600cc61b80691d0a1e9474183db076a2832034cbd51c5200cc61b80e3004a011400185a10f4a3a0c0428e872c561614034879501e62dc459f8e8a81e707cc106809d00fe37d2042ce29008a074c2a0868f1b42119c6fa822f1d163ca420b81c914a900ce71480850007043c06c8bd51c52363c0dd80f31d0a05f461b8d8700663a1c1dc8ab100061f12019cd87186e03647148d8f037600a40e98033141a269c00189bf08861f143e78a1502f609cc98c85df131a28648358a16806701142ca80d9037600a40e9843d086211241da88d911ba26a405389c1143a288c74187950f2e188431885d50bbe44ec3e187cf2c72289c4c78a2519ba00cc1398a290a3e3e1a0bec0f31d0a2f547148d8f0376011459c89a702fa07740f08f4b122d05f60798e8517aa2ce40e98a0d0886285471480450d123a2c171804510b226fa079c10f17aa38a46c78029008a03cc61b8d8702fa3a1c32c8ab082fb011408780f31b0e30dc5ea8e291b1e06ec01485950cb205f4741925b2276002c2db40f381b22f547148d8f03762cec0798e83190a01340c28e872c562d2c0f993ba830b38a43ea82130ce5043e5ea8e29021e30dc6c380e3129e074c4ac851d008a18242a08957087a133c742854508de211c347863110223e6c7438965076e44f2087ce2917aa01140e9810f1d0a038459c8956821f15045b287c11d0d01160228c371d1238a4102810f1d0a0f7459689c10d2e10ac1118227030a2dec337d325125511a61198c84830b011461b8e891c5208140878e8507ba27041138b2d0d36166c34b846901b22f540828025194e029c6df8795036a3c244d4866f030a0e6c741410f88d2043c5a18bd48f1b1a343c8410f884e11a40228e290f1a011461b8e89021e2bc23c6cc37004a3a2471482051b1e06ecb3986598f8a1e5c57a8c8501f234ca234ce29008a30dc74484691d0a03841ee895888d31e345ea8045186e074c2a08469044e1e94741865908dd11a63c68bd5008a30dc7448e29040a074c2a0894f138203741ef8c851d0611bc2348dcb267d1e360228c371d1238a410280e312b22c1c4a74045808a2cc40229361190a00e452c8e28808b38a402280859a96010c6fa8b3701090a966538b84810b021405a404597aa38a47448d8f005206ec10189390f8a1ffc3c6804516560a92022cbd51d1238a46c78203037624e43e387e90f8a1e343ff802903a6150405c821f011202d40228e830cde3a144bc8e8b171a3a1c33b962b256a35746df805919092e36346846e92f32f5410181bb12721f1c3f4858d046a08ec6df8c85039a3a1cb158248839b25e40e68e5e970b08a46df4b7f9c5200e407e8b7f28c602dc6fa8085810a2b3a5bfc54101fa084c6fa822f1d161a2c2358ace96e31a2c9064b4b9b1e161c5ea804d1c5206ec0148e832c5635749dd878f26da1fa45a58b6b8e423a2a3eac5950d1e190490685fb0faa3a2a48bcdf5122e08ac16b8e8090b3084c35947c19b1e161c5ea8e29037600a4237868b1d162cec741962b1696216442e87c10f1a05f46ae81f326da2da6a628c8496cb1504347846e92f700e407e80728cdb158c0d342a59c523a247428b390cde35747418c85054a34cc743869b01e225ea124c66d04912d8e1168229190a36fc0e3939a800700943cb878d0006027242dc02515ea1e246ae42b19bea2d8c64280f710b60ac25b1c233045e36fc5a08e8a96bf33245a7cb4d1be9216e345846a80d3070442d878b169601a46ae8e8b009e32148018dbe969b08a46df822d0b6607245a3cf1919092c5e07b80728bcf00c459a8b470f2a3c242f38e870b0a0ecc1c745e78d12332458b41819b1e164c018817d156206040d681af1d0e397c6df8595277216cc2f382d30e224bf25a4c07f01ce2cf4743879105612d1661b80311c52074c2a08d8f1b0e2d143e287971e5632145a393891d092d1e0738b35014d2d160be8ab1035a06bc7438dbf0b2a409232cce890b1638a4102803103a615042348b45190a3cac3cc8781271e3a2c32c8b7b12392d1601e8051267e07540394b43820234ca5a0c1c7274d1e462d681d522051dee61b80251c52038c6c78d870376164c99180a6821f0e0c742802501c6074c2a082050b160f7c05387950f221e64784879b0f0257bc427938f1d0e41f474588450d1a3bdc2338405082e3214026807d045a03246fa8233046e36fc7408f2d1ca205b43bd810f21d1000e00180e48b6f33742db8d8e967f07041178df50bf60edc2c28b4b10b221743e0878d156258346c78c85041a3cf22dbd39900660a1c2db962c967b0ecc59e4715814e3c3438a4b3d87b616149cb4b3b8b3e47fa59cc3b9076a3a1c1528e82966f08b464280f11a652cd61ee83db1d122cce01f8e82966303ec6994b2f880e28ba596c3dd0cf2288a595c0ff1a652c5e1588df4962309745204b0781323a2411383df15e12c0e4a68063134d2bf674580d119092bee4b0806314292bd603e80db01392bc63d28e8294ab295464244ab8992) (ReplayFast.packedGroup 6 0x3f4026c03d00aa071c037404b805205bc00280030b364ef40ea90ed0096088c02685ad0f1a18041fe838526e658dc2bf86bb1ff61374807949d0e3501360258029000a43b40ea859b007a000c5ba8b79009a1a5c1fe93730bca17a455493811ff501367148005005207542cd803d000601346df8469009f014458b404d80aa16cc03984630bc9012e7148029000a4ef41058df503aa2db45c240299d1238a400183d51b1e080c0148e85008a3a1c0258c37005f039c017901d1561012e6c78e29008a3a1c0de80290d363a247428679000a012c6df8233190a03bc4b089b104b208c40ed8adb1409012e6c78e29008a00a434d8e891d0a19e40028003239a080c025804d043e2722026c60120121c82025c00500aa38a47428679006e03bc03981cb1cbd01167148039086500de7458e8500063214adf8b2e80533a247148d8f0406000c1ea8029186e089c01780371b7e00e47438677037a2ac478287c50bde17cc3cb8e8b1bea029403d8efc806f00bc71482030b1a001400183d5035e2ca43e287c70f2e1e04114803680735b8400240379e5658ec57e8df480533a247148d8f04061634002800307aa00e41f780fd1d0600dc0148e870cee06f459487c70f022ae430a8e8b0be637d40688c85046636fc02a80708053363c01b8e891c52080c2c680291b7e06bc59487c70f0258ec745803f808a0344234402980aa073c4bd40059c52000c1ea8bd5000a00a401f81f3009a3a14074804f186e047c2fd804b1d0e07041dc80591e7a321202cc02500fa58343c4809e80972f540018e29000a00a401f81f3009a3a14027811f009636fc11a8e8b235e11a2027c0e907ea0c5474181ad00560ed40278e870cf616140818dbf038a397a027c19d1cbd01360f9800307aa0fb41f88e83186e047c01580e3009a3a2c8d78c8500fa027c3ca8f092bde3a1c034891c809b000c1f88c3707da3a0c59f8e87093a012e2d981c92c0a051a01fc029000a2f54714800307aa00fc74280e9009a30dc01280a70f2a1e2c02c804b1d0e07041dc80e510b6013c6428e5f1b7e07149cd404b800a38a40258b4e80d30724794404b8052000c0028e2917aa00fc02680590d1208348d7804a80b338a474586b31d1638a45ea8e8501d20834a628c85020a56fc203896e809b2f5401f8e8500060fd410c8e83076a26fa01fc00307aa0fb41f88e83186e00ac07180a70f2a3c24af78e87007e36fc11a8e8b009a2d3a01fc5b30392373a014c00517aa38a47448029186e0814012800307aa038c05387990f02016401f8df480b308142f98b4d1d0e19dc995403f87aa081401f8e8b0cde4c9464282371d024dbc72f404d8d1a16b452e804b990a24742d6859b0392179201fd63b046a2ae42c585891b7e3a1c7418e8d0b660724025963728ba1b3491640299d120014714802903e65ba43908bd500b23a14074800307aa3a2c0268f07035a00fc74385830772092442e882308a25004642405980060fbc5b5804d9d06162c5ea800307aa013474381c12c5657bc3fd8248809b4f1401fc1c9093900a67448e2900523a1433c803f13921a5c34d8005009a38a201fce2917aa00a474280e91d1219e40028003015e082c4b08df50d2e1a6c5678005054a38a2014ce89000a2f54714800307aa0fbc741858b007e00a47438677038258ac2ad95ee805338a474480291d1601369e281c91b7e1c84022c2291be900fe00183ef1d06162c0028bd51c520f541058df50be600fc74386770ffa57ba01fc005041637d400180af1c522f540148e8b0b361a3401f8961008a06b413680bb1e3a397c1818954808b0014714894d03922e1201fce29000a2f5406f82a5190900a61f78e830b160f54b1d88631e1208d4af78dbf1d0e16cc0e493c5041637d41168b46800b2f54714800307aa363c01481bb000a00fc61b8d870ef6038c74180a7070a167c3ca87c315624e549cc8e870b223a3402680451d1617d45ce86890b5a01646fa82291b7e05c47b594d280b32dd48d7839f1255011611780451be9013614383851c5200fca45821d0c76011474585ad0c4e1a84b168f4d0e22397a022c23b1012321201fce291b1e06ec01483d507e20fd47428e830b260ed45da838f03e64db4400878f1aba2da2002cbd51c52363c0dd802900060f54744820316521f143cb800527be30da002c00307aa38a47448d8f0b1a080c5ea802903762ca43e38781000a3a1433c86150bda17cc5d78df4800b000c1ea8e291d12363c2c6820317aa00a40dd8b290f8e1e04b1d8e8b000a00fc642822d0e4237d201fce29235e01645c28df4800b000c1ea8e291d12363c2c68203005206ec59487c70f0258ec74587c50ffe0fbc74195ef1d0e16b401f8393070605ac10f80af02e6180452e8c8501be01340028d5712bd0016452800307aa1f1c3c0963b1d1616b401f847b084e2dcc5bb85410a3641f42368845108e101477b85d1000a020c040883b0e4617c493b861923d61ce44a88e8d1fb246ca002c7bf0f361f1400280c9025a08dc0a58154807f19ac34686150bde3a2a001c069186e011474280851d0e00fc00187a5166a3a0c1d98a0c808b000c01f803d008a1684714810f16e2064c0708e8a821f000c01f80451c52074c2a0820d056103ce0c980e1838e1272042c03f1c52000c0228cc9277a372c6fa81f30432)) (q (ReplayFast.packedGroup 6 0x5bf4859874714a108de86784b3046e55dc19783f9153e013e0278a2e87f328544c68a0f15ee53ba11bc1bb04e2128c44a83f8839b07344b3421b8dc618ba0e9c19325b6117c95741938a52064c0e982370f0a114c1e4915b14020cac10d838b13f628244aa8a07140a2b442918432846f08dc0e9823b93f6255450389ff0b4a281211bc1d308be27ec4aa89ff00c610d40628bdd1bba322a0e9c52908de08dc0e990830476265a0e9c45f203e456c262832b0c66074c50b89631462018c21a80c52a7a1e743cf8817100e5abc85686490b821a420e9c44d03a6257440f905a83a7129450881d31455129629188c2889b28644b28a3303a7018c21a833304b203143d141938a5211bc0e984a503262c8c4bb889d164d064e25281d3099e1c9c2738973163e2c34589844d0325139e4fd895513fe12445024445888a2812267c975164a2c8458a8491161d12960e9845f1412456c233c467140d074e29481d308df114c49141d3894a12dc0e9842709461c9423784bd9eb606ea237ca4912c62c6419b846e8947286c5288967146a293438588f71019074e25284b722b6128c02f81d314a211a451f41d38e4a1cd40e944b79496293c5298a1912ca124451944a582be4b6a251c4a30e6a258c2528a308947286c4b38867146905660ac8a4e893f1714a4f416b8a4605aa21dcc091df210ea216c60b023610b224ec729063911be13896f888db13643718a950d623b7a234c4d920b6468444884a924f5114686c845088cf282c3928a01029622247dd93a922fd092637e866b049111461b4874b1f5910ee21d8f708867170c226915287f326744c886fb1319086e1fc821b07f5014e7db847300ee01c4905805315050b9e4b18a1713320e9458c8a31029e0b9cb3a4189829e0622216c5251e62331c41484f3111e1d0220ec72708e2148c0a5841d0c125534444441d8e4e11c429186ad029651b49568890882f053c250440f89ce3d5a203c537249110162b5857b0daa0afa201d3a920610fc676a903287df09a471d43ed949a0f6ea288996878725444b383b99296508c4a943b594a60ecea28899a874b29441a78998873f302494095b887272c040a543918e5210b21c7c0671b510c560a7923e86171ca4ad042e7818612a433e415b829e103c0ad42e395ae27f2158c9e1149e046c43042a594a2289450b8a3116325aa2140c783205509ce91e93d484db14d4a9241d9a7f207840ec85b31de909267f987ed0fde3e6c421905b13261934381423ba106252c138908306de1fbc4c688070f56067211bc9632102266210cc6e52229084e99b8a24841b1cb44c7420b8c9627b20bec17d0da22674101caff145105f6526899706861c940be41db8c163e6c53e81da804f28a446d88d7131e009c4eb41db90223e6c89e41d5826254ccb1a40278686009c2758a6883a718e452441cd8dc60a020e0d067145106f68339083133906ee8338a4c833f419c4b3419d8b86018c226849e83270e8c1a69030830b4c7c40a893683031484b63417d829e3f84251960920a2550a0bdc343023629a427b8a5a82e32b9498f416b8a4a287a0acca531db6266a0aacf850297148ca66414794a21944518412d80ce285a08fc6f92ad9043e0158390820b00f40ca40f7870e0e2451b40118022499a079c03b23be4bb2074c41d097a0e9494c40e78c2e157430d40e5808638540908d968127145c049866681c3018c5d040df876e173caf7405780a6015a068c03d28b9032695b9070817713743bf40a78a02100a003c399072e001c33640a580c225f2051c5ab0b0e172c1e1855e813f180c3ba408588e6332a041c4db02b102064da819b13ed01f6a2e937d10a501ee0318a1a80e727ec50389fd140252fc4ff402985ce00a2037c6bb1e7d01a62b7968c80b3344438f405597ee1c62028c1db0b7250ea027d1f7132d012e48184b1270d00060518001014d011625b850d0ee100fe3999001265a067c1ad4039916a246201bc4b1096616fc94c40338186102a017c25512c100a64b082591409001630a8f0d00fe07fc05240039c52000c01b8029000a00bc2d0803d041a46bc01f402f96c637d2001c0290616363c71480451d0e06f40198e850052000c1ea802e806f00a40028e291d1600dc0f9830b007a168407940379c523a2c35980331d1600dc01c869900523a147148675041a272201cc029000a2d7c714403780663a140148e2900060f546c780371d0e06f4017c02f186e0fd49028e82806f38a401b8c850072247201bce291d16073424e40338066001401e8e29006e3a2c5a08dbf0466321407b91e2807f064c64281c7123900de01480330b42001401e8e29045e37d410680f2806700a400183f11b0e30dc1f68e830062001471483d503021f143cb8f2b014a321403f803280530014714800307aa3a24014804b1d0e19dc01f8e850d3600dc61b820501ce013c7458b411b7e08cc642896101ea34ca027c58315721c5443280010f2e028a01bce290052001402c8e891d1600fc025869b1c523a1c33b8005005200dc077849d007a071ca3c403f9c5200a4002804f1d162d0401f8dbe809f3a2400180050052012c0288c371c52081474383d5157221943cb849d007a000c1ea8055038e013c0398c8501b201f4051405180a238a402ccb411b7e08a46fa820b0e4101467148e8b093a) (q (ReplayFast.packedGroup 6 0x27ec0318a050a4a13642e1933721de22443d7880b23cd0566213845913f6064c4ff413d802200fc4fe401180222944394833701d6285a01ad3f91e820e2c08c813d2abd004601f8011006a03640e0815902be3f1a0acc1592af63ccc8338a3e82b3419c4f24035807e070439b832504a6026c13280d901720dbc61987ef05520a9c14a8c4d17ea30ac01a957b00c611047204011807e070406c8329065605640d9915b09b6149c0f78767084e07340dd873500f62f4400896412d360ad4a5e8e7a839b076c47241b382b21cd451f807b08d103567238e7a814f1bb4434404f8a7204cc37280d52425012e1d184d50a7204cc37284f1235900fe02787cd09be11848ad803f009628ec05387cd09be414c0ae89e1140e3d444cc40a7a0a605741928f910f9a137c25a84b320a60574230915b140e26647f483350f6a3bdc82887eb014e29440e6940f1491029e82987cd09be26640a7815d140e1ca4a1b404b836600fc02787cd09be12d4259905302ba11848ad83270c7602bc1fe80a71b5e20c41e585a30db615bc12081cf140211c402541cfa0ce073a120d539228a073433141cf947e26747a889e48367013c01f905302ba0c947c887cd096a12cc230915b0366280446888cf131627ec238814f00961cac8a2903d039a18d450281cf13fe49744b485cc839f1cac434404ba0a605744c5812f0a7227ec3e684c5150a282c9df86e30e521edc3de883511420e8c3b4804b13fd06ce84181b2839b0904a8041b38f9a137c25985291176419c4ce8fd70357265c3268a6304ce38e201fc04f0f9a137c829815d08c2456c0d5803f1492281c38089988097192402541ab809e11848ad81ab079a28020d5c04f20a6057419580af08c206ac3e684c50a5206cc20e898a836706ac027905302ba0cac057846122b600fc3e684c50a52107412489968357013c829815d281a266a01fc32b1a021dfc23b4037807e00da0adc6ed09be3d9c154871e81d7018c228404f8a5203ac26f8555039a0dcc9aa9615270e033c2b9804f0a52137c2aa8245270e1544213894b12ce255c4ad81b312c9013e29480eb09be15540e6837326aa58549c380cf0ae609142a884270502073c173804f02b628d44f6899106aa2efa0add24b02b606ac4ce8a531f4627920adc9f91312030c1a7815a85cf0a047b486f10d521c7c2e082e705d249e44c842e980c6135c1d18a93215a26744cd8803100a192c40b8f9b081e10220e7c4df2c2a4e1c2948551084e1554122828126aa0c7c0e782e9146a27b48b9899085d3585426f93870a52155426b82e92496018c1d183151ff61b349fc81190e320e2c80d85c10f5a0efa18ac363012e04fc238826908762674203898885d328bc5268997062a27ca0e7c31f00c60dcc1b18f690de22ad44b8829f0e3e04fc17485c10b6617940e782e704d22f0a173ca2f1526265a140ca19141e286c4c68a150e4a192c061939d103a464c44484eb13d23a547ab426d8ece3d520e6c52901d6137c0af8554827b1eb409e41938746282c394840282ab018c19b81438e521142075c529032603ac22993870aae456c25884b3048a3bb40a181cd02aa025c4cc8a4f13c2285c4b181d3825e018c8f7414386e60f243b99427022e0c7c0a1415581d6064c29484530aae456c0258649039a091436c8125012e0ddc66a89e313ca1c940aa91c0839b4e1c2588eed0a52114c2ab915b07920c7ca138143956e48a2075c1930286285c4b18a3109ae018c29a8435074607344cc812f0186249c8d68119100e0ef41c58319012e11c408d847d08fe20d44f0850f0dc20c7c527917113961e7444487270ed603ac1028742839b050c4b18a171462018c0c98a51039a2c640e983210a1e09147e38097024a046c1368a49142e01dc2f489b30b8e2e5a136c3ab1591074e5248a51149e1c9417341cd942e0e8c21a845f133204bc0618a930b821a6432483a5029e46c20a1c1930a52074c0e6873706420c8c287824504a6155c8678fc7084e12cc04b8125023609b40a1903d228a383c1b891a70e9e33520a1c11b0286256c5178a3500c6170c37182808287050c4b0823712cd050e08d86b109b2018c19e85c302861e0c2548706867b086c526426d8a1e09147e380970236433c25987370646094c50a8957141e09a411b8a1b207a0dc465d42378c9611b20e6c1d3032608dc0e6826d12c2256c4a5812f248e252a136c26d146628bc4c891bb13da51dc08b831f17da270a136c43523ee266c4cb864d0e16201c54d886b10fe1a1ca7489850d8226220e6c19303a608dc25b826d12c207344ad426d84da0fb42e184911526267211bca151432255c507898d046e025c7e3837324f2263211bc12f0a461ab48eb89d5063e0e7c4df41d3819e064c29492db203e117c1bb824506e612cc26d81d3046e1dcc3bb85110e62045c32b83ff080a0cf211bc09708e2091426c8237129625944ad8967025e148c35683a30d2908de1228237146609b64c88885146908de1bb8236847727e49119135131108de21a8e6883a7025c1b9824506ee0d8c50c898d12ae148c356812f23ae27541f28bed027d064e294819303a6114c957855683a7074c11d815f1f8e074c0c98529046e25844a5896312ae256c4ae812f0b8609b46a086e314c6259a11bc925084e057c11b8a17149228c44cc806304e2) (ReplayFast.packedGroup 6 0x1e1c4174027944e263c3928343004e3eac4f586f112e20be40b5871b0d523d5c44488931dee47143fa95212b91028e5198a19149625fc325821a806b13240c040338146282c0088033006a29340ea89f90262259c138815506de279407587eb0bf242e20eac96709be4054075807b118903ae08c84932add028e01a80eb140a255400880330146137c0ea89d314ca279c378824913f6018c13282ff134a09bc03c426589761c7c43e8a008493046424985a683ab028c019803501d625545028737007e0c9405c8253013609a461440eb806a03acb298960826b4aa441280a881d7004401980350a561cdc26f803f02aa0c9c09a80eb294a4dfc3628493009204643b191610e2e1bbc37886eb276e3b3c91a8a5a81d70cdc39480eb142104d609a965313bd0556019873702aa028a09ac11b066e04d20aac03f064a02e4129809b04ca30a201ac01100664fec22c8155146a286c5058967014600fc01a89e50492075201ac06309ae3ccc51f86c500690556008803327f61164051815513f60e444ff4155802205544ab83370e523eac4a99709129a019c2284155802200cc05182e902aa275419b872914ca11444f49709046d0ba639b803f064a54c405c825300ee08dc04d8b8a839f14940e742e7888210bc50742b58a4a599c1f0421389ae084a140cfe904d7053c3d841d5947e286c03d828113f204c40ea963504d61ea44db85d123e61aa40544281947e2c2c26f86f105f25c248fc80771795092626f87670d9a5b7cb71420383024414500838b25ad050e04d8ae08067050c505896714a6028c008803f02be26740198203149900ce7e38a3f1cce01ec50d80331469050e194814301460044504824913ce04c44aa89fb1f06226c3d596348493149426f86f112e20be4500871b0d523d5c448882d015227ea052c6f11f8e137cb84807723f209245d18d3b014a25ac030894712a109264d089b5128e26b20a1c143065108de0308b02828700440af814305f234ba0a1c34129f904d63948a5a814704d4295801109be1bf401f89fd12b22834031814313ae028c9bf86c514fe4d443d28be3178a0a2c5d840a3943e049408d8b9b19ae01dcb4d81cb03a2075c0d68bf5198a32d46548ceb04e209940514143945227f4b5693b70285077e514894713ad04d609a803f13fa25645148a0d0e4a0cdc07541d990421ef49004171885224cc40783e2827b521c0ec4011807e00440b8813d03bd086e1d18f3a83bf258c0ef8a508427148408d838d21825bd20efc1df22b6119422d8b191332081cb528a06840f0d0c56941df942e27845128a3b024a046c1c68ce3248248541cb839919de32a42b3800b05160a0c66641cf871a132435a92ef090104f609e8011007e073c122850f1f8e025c358852b03be40bc43982071452286ca868a4c840f1b8c9798a23046e28720efc9592956259a0e7c13d02e2004401f81cf2d4a25644b389512d6a259429286e31eae0bac6bc41cf827a05c401f86d9039e081c52941cf812e1b8c10981cf144d04f60b88011007e04f410d915b1a1a116c0ef887b1415077e686803f0dc612f44fe898b13f628144ff812f03bd09064fe89d31402568c4c5421b843628a44f2942b147d086e371821b13fa274c9798a0084371b8c10d8761130e263483d899284373b6c4c742079cc6086a0b8c03f02e2081c18f81bb144a26641d2814f0fce272a103c171037b26648418a0682e3004401f81bd06420c7c1da82072d4a0d8c50082131452273c0b88a1a84270d8c50086ad099605ac7ab888911223eec416848129922afa103c9591296259c4a78207263d06f60de8a2d13150706841898e833f252c8418954827b067c4aa4135807e289a008c011027a3f1c122915b007e04d45278a51144a266439285250482053c3da84a11f3628c422c8213149104d6008813d1f8e09141bb803f04920a040e085250a4e456c15a82e708b204d41f6860b1ce50b9e29288850e4e053c2508a34856b261c4ce84d90dc641b2153ca5f13090706008813d1f8e091401f81c085033f1c12283b48493004409e8fc7048a0ddc06c803f063e02e40e083b51866026c4e78885130907065148a27110a263a0c9cca32d72352209ec1c1027a004404b8a51032627848f588251dee090690089988327004401f813d063e03644e596b70172289404b8193142d0706008813d007e28940dd80d9149e0c8c28780b91396025c09296b70236285c031838d1706465c5f941bb8642293a09ec011027a1cdc1918bfb04a504f60088097038206ec09e86d914a61ab410dc1252ade33ba09ec01101b200fc18f8a530172273c356813c83b728644bf8063088206045c4845914650706008809728a206ec29086e3002207040e784850236261a0e7d2f313c5070629080d9007e0c7c05c81c10e4a1ab439f8891105a473c4df813d807e026c09e41c181b202e4129809b038107363218af3189107060c98a18837700fc5149451036700fc4c7413d8c22313462494751e910046008813d140d056654d91a4827b0564008803f027a0c944e98a0b13fa1b8c9798a0113f659ec50294f5043627fa09ec03f01b202e400889bd064e04f404d81b30ece30ca0d9c03f01b202e44de809b140227ec0c9c063071a2e2c8cb8c4282b3004450586e3027a0044504872708ce456c293842702b2)))) (q (q (ReplayFast.packedGroup 6 0x3de401f8303063e05ec3218af31a71028e0c4803f0022009c0528143030206fc77785191f8e025c8ba84271ef22594525845b1466028c3258af32d520c7c08d89e2831300fc0088027014a050c0c081bf1f8e025c8ba898d12ae285422d8189141d06fe8ba84271ef228344c78a2712b21c9422d81bf143906060a180a5004e00fc122815d12ca25644a58ad712c1050e0088027014a24544a5803f12b204bc0a18fc71dde3de473380970a3225944ad8181200e25420c0c3c708e20c7c4a7924f0b75050e0088027014a24544a5812f12ae135c26f814312a2508c90089530f6e5c1c3d5894d00ce05120a1c02706e60ddc00880a5129600fc4ac8957063e00cc05c894f012e05ec1a7814f24020e343da8e2b187241440fb849c814b009c00881811f8e025c8ba8427014a07640ed814303be04bc101806323de2b5c4ef4203928e27520efc997131a10b44c3414383b20294013801103023f1c04b8f7901b200fc181831f02f602e40a141db83b20294008802703023f1c04b8f79007e2864031817d063e3dfc4f141d9814a009c00881811f8e025c7bc803f144e05f418f81de814b009c00881811f8e025c06c803f1cce080c103812f014a0bac5078063071a47bc4ec8303063e05ec05c89c301362ff2052c03f0022009c0c08fc7012e399c1018f7901b2076c05281d8840f00fc008802703023f1c04b8e67040626344c88063040d080e50682e3131d060614280d90406082c16c860b05e60604101820b050a182c109802701b200fc4c68063130e251c04b8a7f04ba2f0a109c027048a03640088363007e0c7c01980b90c86309c09f420b850a0604013837301b200fc506898f00c6082c0ef809714fe0d3c5eb420b804e00fc4c78373048a0c7c3218af30425080e0c08285004e0dcc1bb80d9007e265c57d812f0406277c8f7809714fe08da101c011004e00fc51180d9063e00cc05c820a83030a14013837306ee0364008803f059e060409782e905d6080c8ad8a7f08b2283c0318237869e2f22101c0d909be025c0bd823700c611041c691ef13b2231c4648459052e080a11bc0d909be23544698a0f13aa11648f78297046d0bae2928725082d0ba60c082cf050a009c1b9837701b200441b184df007e0c7c01980b9027e025c0bd809b05d20bac22c831500c611041c68b88862b036446a88d3052e0d3c03b8237170d0bae507838d069e30e2174c09b0c221494392842f09ea12820c0c2cf004e0ddc06c801109be00fc45e88bb131a018c2208181132211648ad8141052e2afc101c07717b106060088027059e0a14292898d00c6135c101837701b200fc0c08a7f17a106064c3898d09ae018c04b8abf02f6049408d840b0302037465f42038022009c4c6844101b20d8c01f831f006602e409f8abf0136080c5c4845913210b3e1428027007e28344c78063025e0b3c4eb91ef012e456c22c82e3a3ee2872167c03f0022009c50684d7131e0dcc06c84df063e02e44e0834f029e4efc3da87b720a21eac24e81e312260acc7b491f313d65b044d44285804e091450c899b059e0a1452542cf804e091401f8a27143211044cd81db13c647dc519845922b6050404b897f024a046c66f41db8022009c50c84d7007e289c06c831f006602e412980970136076a132c0b90c86523c1294213869e3a42105c027132e0dcc1228363007e0c7c3218af3027e0d3c3734207818a102a0ecc53708e225fc50c89f71466133409880630dd2342a0d0d34313bd050e3218af324aa28644ab8143137d05ee92090230e31055650c8957137e06145074141a046540c34d40338d9a137c01f85270ece44fc8378718804f004426f803f0066009c2958f7927f642d4213845b020205545058a29133a286c5268a35025e135c13289e501d6084c0d08141147e26dc3d386c514ee39ec24787d313f20cec2cb81990dc20b3a0aac0330022009c9fd845b09be14ac85a803f02aa27f44c589fb088a27fc0ec922a82ab0044013803327f6116c26f852b216a00fc132817b06823ea41a0820702aa41148e2820b13e5081e4c7904513d505ee26f852b216a00fc3788a7723f200fc1718125007e0ba4103817b13be06244ec4207947228ac325820685d3261c4c98abf0236338a171c98f13ae05ec50f42658022009c7bc803327f603fcb56832506ba4edc7c881d58a5614ec5be8c3d1c5e08140fb8e911ac637e20aac997131a26447518988804f009c5298155149a00fc5148a0b15fe26720aac01109be00cc01f80271452294c29288f311ea282c686899d147e04bc266900713ca0ba44db815513f2286c03383390289055626686f105f21c6c50d8b0b0d52019c0aa8480804f009c008803314120754502898b007e0b8a0eac8cf11a200fc4fe84651a1a262c500812f099a07544f392e113a627ec174826513490ba623285df23e60c14b6e95dc84cb019c76691590289075626f9709134a075480389d283ab1bc426688cf11a20be49cf871b0e3e27ec35485c1071a02a403383bb105627fc54d83a1079d05f63218af31a89009e013803f02fa0992013c01109be00fc013832903aa1ca47d590831311075626f90b50a32343437882f92e121c6c35481d51eae2224448882d255209ee4c680a9132507560ea8a3c84cb292c13d899a83ab133450c899b136a02a4097806702ab) (ReplayFast.packedGroup 6 0x3a45038eef02b655942808f77243619240c2865d0f960d6a0c2c53915da27fc1e384f9081903a67e381851401029e0088eef02b645d4280868d24350196008878500a6026c276953480a7009c008803f00a61cdc295872b06420c9412980650f26029c0528a6301d228145038a0113f6183c26c8521087e170c1c6814308b653b44ff41438b8610fca828a9c822328c450b8a751fd103a602983250e6e094c04d80d5849a507a052c53b0a561cac72e8785216a035425684b30036007c8a285ff11f9019602983250e6e094c190803f01720194052835b14f20752052c01106420c9439b82530e5614ac6c480290286004439594251b121cdc129803f241a16840fd406580a60c9401f80b901360c84492873704a600443c2806506b629e406984ed22ce2fa4707868b1b3631da032c32500221be46c4818880a70044032805302ba044426f86ed02b602941ad87730eee140439985ad2682154206dca3901b628ba052c01104da056c04d802705f250fc9ff86a90d7a068c0d988d1119e0294951845b24ba1df407441b3a7fe1aa457f8a39142a3fa47bd80a88347282451e8fe90f6a17440548a188223014c0ae80650136009ca0681a322b6116c09e8a05140e27fc08889fa8347026ca068027027a14945028ad10c161c9c11c8742827b420c04d409f95fe2922029c065002200fc0af8363063e0dcc05c864300a6137c136969f1c9e04fc15981cc80a7019401f815f063e190c05c837306ee004429d81a308e6136c29381ef1236014c09e85e90356524c99a809f03f906ae60395ac8347057c01f802700ca0c7c0d1864301720dcc1b1809b0022025c09f81ab0d5a06cc04fce0f013d06ce0fe82b303ca30720d1c96504ca292a032c06502ba055604d8d0d00221e1401381a32106029206dc727050102964ff8a011faa1c9c135406580221e14067809b004e13b406d84df02b609b405285df1146234c47188df117e019420540db813600443c284ed01a6009c01f815f063e0ddc1b980b901b605540d9854d0a9e06fc0f781c1039e1dd404f90f30e6619140fe41cf8d16073670781fc83830a9c4a741bf86c6025c09f81ab239e3cbc41241b386c61e14067915b0282025c09f84050a0e15940f5838d18f22fac0fb8c6c83572fb44b141a394662864504814f150d036e519896523ee2862025caed140e25544f389fb13fe0b9c025409b8022026c06d852b0aae068c232845b219e12b439583250a7624849b8873704a600fca7384fa8347026c06d90cf095a004439583250a7614ac4909371007e1cdcb59825283131cdc192825300221cac29594a90287050c3aa40db807e036c26f8011013645d40ad86ed1dde14043b8868d09c23f1c81180271336265c3058abf1d3d036e06d809b1f8e009c4c9899b1332265caa3898c830b551c4fd41819a760f7c6a240db81363f1c0138011007e1e144c9899b133226444c68abf0a42132c35683c70852473c54c83bb297e209441585c10c92205c54d881314c2557c1f080db0c12252c232869082f7340c1148d1c814725fc5198a19085234da04dc011013605744c588bd1176028c29583251f221e4c0d580d58e5614ac85a84b3228a540432b865312d2140a051c09b117622f40ae898b002200fc4cd80d509be056c05280a281ab026c4cd815d131600fc4cc80a3013605744cd80271a1a264c356905b112220b413d409b81360c840af40a789b61b4c06a409b804e004401f899b2dfe262c4a5831f0172261404d81cd0f0a06144c840a3841a265a019c7ab2c6a2862013c027002200fc46c88dd0066137c777815b22ea559428085c1014a109c197921b144619244c7817b0146116c5068a1d029e029a0bdc03f0022009c019815b11b2237426f80a51446263cab2832f1ef2289c7778519063e5a7c4e086a9029e19a2051c95913fa09c4a164033807e028c1908032814700fc0138a25144e263c84189fd063e27047e38a1f0d5a0c7c7e3803f1a9251d47a481a2804f00fc013815d006707044fe4027802200fc0138033063e0c844ac898f138247dc50e8785014500ce01981b282870acc0fe40a5a2023dcc15482951ff9028e511864315e60fba019c03f0d55009e01f8a0c8023028c0528011004e00fc5148a530a4a00cc8ba8fc7084e025c0a189e50d6a286c58580a91056204c0bd89672bbe116c5269121146905ee013801100663f1c04b80a3014a294c0a189e50d6a00fc5148a1b015220a44478825102e14944ce84df24a228d4af98ff1149905c630587428287009c00880331f8e025c23880a3133a0294529803f1452137c181831f139e1c9c0a78611143605ec58581432bbe2b020a1ca531452273c308852512ce02e404d8171188228d4af986428067028c0088027007e28a40528a530a4a267426f815d12ce04bc01989e500f6025c8ad8a1b23ee28d422c8a4d0c161c9c7d189f91ed21aa43a1952b111101ee03d91ee8067028c008802702ba259c1bb803f145202945298525133a0c7c01989cf0172025c393814f0136128451a814308b2286c0bd8b0b187d050e0518027014a294c01f8a29063e273c308815d12ce084c52640a5804e2b7c00840a3807e004401380a5028606040df8fc7012e45d40c480a303b2076c22d81cf03bf277c5c889d883b7073c4a841d9804e00447e38097071a)) (q (ReplayFast.packedGroup 6 0x494289805319aa0ac2029c9e113ae27444f189d514e21ab437295471252277c3c289d8809700a40138011022e00fc025806524364fec324845b00a627f44e9824913f627fcb548a0114ee29ca029c03f0052012c2958065004e004408b921b0c924fec22d805300e629cc213809f014641c419780a51ea228ac5088a75277d02967a88a1e8147263c4c68991158a264a04fc9d713aa27644ed852109ae0e3491580a7103218242e891ed0ea901ce37684df14ee04948fc8073013e028c0978f510d05028e55f899304b6046c65f409f930e275471089d880e7277c4cb8f51147101960298029004e00fc0328a07140a27ec4c5812f248e27fc22d915b0481019600880530052012c2958a63004e00fc039830d21060192039c52b14c641a419782dd013e1bfc5118a15029e04bc0398a8722b6116c517409f931e26644cb898d0c9a10fc4388ea708b62642039ca49216e28e2032c64d1cdd014e014804b0a56009c0088117007e1e1423290b51a1a4fec2599145207a192419783270c621d54354807300ca027c02981112b1a28aca9780a4813f27844eb89d513b252fc4ed4065931e26644c68991297e264a029c827143d00a60138011022e00fc04f802900a651dc062806512b225944b189511296254c29284df0dda41c490d814f068e09dc393837306e20c6c8ba93ff0e3e1f7c354868d111205c44b040658022027c0148053018a009c08b9477007e019405184df0dda41c490d84e106e60dc47e3917527fe1c7c04b90632c22408c06580db0186050c0a480e90c16030412e8c7a81d325fc0744149942a09dc1c680c11901050e4cb8abf01d309dc12e8e0c8187277c4c389e30186275206dc9d71446263c13b80c104ba31c2065c9f713d626244f989e90187182c060838d1911028e4f0809b875a293a032c011013e00a402980c5004e045ca3b806509be1bb4838921b06e60dc48ba868d0e3d0196527899913ea358439380c12129014e014804b00a659544b140538052012c0299655140d014e01f8011004e00a4025809f022e1cdc12980532caa26640518a4880a7019404d80530196036c50b80c3140e545c92840db8a5618c43aa8aad003600340b78173016a0882065c785019e2364b258a248097009c1944029813e009c0088117005251dc062804b12ca25444a58ce512a5031639b832304a5012e0138011022e00a4a3b803f0096031406586e501b652cc4cd85251f3d036e01f8011004e045ca3b80cb0096277c4c3873b13c5032e02586fd13ee27444f986af0c16097471d93571c7d031601f8027002200a408b947700960cb43c280db019603142768ca0818b09dc3c2899b132214943578727078e10bc1a280c5131a466440c87d120a217447cd829305220c5c0548743023205dc0f180970c12319411040cb930e278c06589d881b7045c3c2947713ee26244f680cb8a4a053c39384a08097275c513898f19ca27aa014c19f004e0ca4008803f009600a4502898b25221ee43d08aa113f500a601f8011004e0ca402580cb0052036c074827106de1fac3f78ef7100e1eac0ce813d931a484c4f440e9957a265a06dc9df130e27441388fe280532494213852b022e41a4a128029065e19241b287eb0fe23bdc436931b01b6104c074815f0aaa0cfc0a484ae81d31bf44cb864d0d09036e94889908197288c4c780a3829e3d72025c6fd022e1e1405180cb131627fc4fd814f00961be432a40cb81461e1406580db14f2034c1ad82592699036e4c889d91d8627b2065c2e7022e41a4a12832f0c92032c4c8814f1fed032e1e38259018a0d9a052c14f094d028e3c2811713ae2874506898f029e3b0c32a86f913d5027e0138aeb03e6009c193409b8f0a033c451964b12c501963c280cf1462237cb2540538f0a033c45d964b1331009e0138011007e14ec04d80531f8e019439b852b1ef21cac19090cf064a24842ab84ad04a602943249371084e5acc22d809f0c1e028c06580a7147657d450040cb93fe57d451840a7871a148410d40a393f657d450b409f86222922032c053002200fc051809f09be1384032831f06062bcc6954065804e014c7e380650146004404f815b0b8245d422d8eef0a02486c32480a70dda137c01f91f909c2026c06580db24ae2bfc50040db95fe27ea065c0db1409029e51e8a4b143228cc26483a3245642ec84f409f8146014c0328fc70136009c008803f013e0c7c04b864315e6029c074887308b614042ac84b10966032c3b981e906e204f45248dd3139504f6356813d2a8e3acc7018e3b137e0acc602413d939207946f140e98a4211c4074883d149103a629084710d5a03a4aa394d9141d03a650a8a2f071a0f1c21487270569029e01380531f8e027c04b8521007e028c18f8af30c86019400881bb149628644bf84cb087e170c05394ed1465029e21f887308b614040a18e991eee3bd204fc09b00a6019405180a70622281c04f8026814f2824afa8a4e8147014c0328fc7004e004401f878508ca029ca878557096614043b987710c92194c32b8155063e025ca3b83710282028c074813d139626fcb7689c2827b184469540e98c922e7432285a12876069449f89b3134e5bb44d54065807e0194074831f00a605f2074c06500a63f1c04d8027002204f44688a0514022824467895508e21484223814f0e4e) (q (ReplayFast.packedGroup 6 0x134c4cd8343025e2232029c03f141200fc18f89cd069a1f944cd403f80a600fc062c0112ab22652029c03f00222654008831f00a6271a01fc51f006e00fc06288871339031601b80c5007f147c91c851f007e3df44c540c5941600fe01f831f006e273c28f8f7d130901ce0fd8ae91add019621890ab2ad244c201fc03f006e014c4ce403f83e60cac027851f007e3df41b9872709a60d34074815b1c5e2664354824b23e6260a01fc51f1efa2634b3281e5131e00fc299894a807f07cc231803f1a25013e008804f148a01940088037009e291a032c04f00ca00dc0398011163a0d7c0614065809e01940088a4080cb0c7c0278011132a271c81987e100c9013e01b804f14a6013c525804f018a1ca431c8a08818b013c0628a4a81d31b8c1a68de509d62e02062c04f006e294c027831f139a09441a6965e809f0314027851f0221031602784d32192546a027c037149a013c01b80c501d225c44268a3e81d32944268876d14523f4c3568a3f0a5a452cabd40c5806e282c18f84d32a36211c7cd90b1139d013e02780c5009e00dc0748727066e147c269951b2cba15244238fbb1f3649a43b240e9a05a27e2064c1691a39013e064804f01d104467be8996809f013c09489f2809f0c7c28f8129137642c44488fef009d03a601b8a4d063e147c01b89cf216222447f785431435032601b8a0514161c9c28f93b713ce1ba46f689fa8187058c69a40ab8b8a4212025c4eb09d250da01bc0370186012a053c5c700ce070a051d08b133d00de02583630656028c064804b06c600440b180ab11de23c405382f9006e055488089b505661c3c69440a78096028c06480ab1336053c097833511e223bc1b186ed014e53fc51e87311c163dcc50c8427087a1a6c3198a26815702ac2e981550d52036e2698fd2806f177c01b40aba05a02aa065d6911311032602580c913361c0452540c9acae5a5c4cb40c5a05a27ca055d6971311029e37691dd01d1028e02580a3149e134ca8d88451dee3fa44cc404b8156029c0258303018a174c064815506b20a7c0d540c9814e031418f80ab0192012c18f86290606032c4da81e504963732065c5d306060c7c31480cb224e0dcc0f28d068197014c45d40c9939a032c0a140c5814e012c1818f55012e0c7c05580c506b20324ad69477173a16b428887331b1206ac331829d053e0a6c85482f1096240949cd8599083e05dc27d801102c203fc0fe40c581b6029c0558011148a0044520872700960c0c7aa80970a4600447d0831f0286183413180c50d521d0c4f881491111031618f804b0606050c38c80c5173a3862062c04b06060c7c727921b0c3e03143998ff481b7029c02583031eaa025c18f80ab01b60d6406495ad28ee16b428887330356198c14e829f21520bc425890252736166420f842702ee146c2638545108a3bdc088817110ea265a0bbc13f0325036e053804b06063d5404b831f01b505c67c590b082b7147c420415592e209e2074c6ed0d9a13742ec8f5521d60a547fd8495070a0e6c006909a8157004405586f905ee029c02583592d0e1dcc39887330192485c07488e881930d6437c80c90e3e0a7ca3440e981561be4053835900961dcc399873105ee5a1c4b88e4f063e175c2ef8b9d242e198c28080970022055435480e911e10556010800f02460e1404b82f103920dfc4a18161027e44747718df2814f05540534065829e019201bc2f723e65b9c91086bd0d96174c557803682ab134c504951b0297211477b8fd5131500de01b921a818b0dcc68740ab802202ac062804b148a052c35483011eaa025c291831f00223f4444489f10292271a0a5c3011eaa025c18f91f3002227c429180110286052444495b9148105263ef899506a2053cb3041438022271a062c011140602ae062830100963d5404b80ab0d52050c4cd929713ed050e1808f551f1e025a074c723112d02ae062804b06023d5404b80ab23e6036e06d851b1a42211477b80e902233f544cd40e98a3634844238f9b2162265c21c89f281b72734065c9bb08722612062c32b01570c7c50489e70872262a051c0ab0146030e0089083132902ae37e804b0146029e0088a028147029c05190831335029e05186fd00962822051d52910a21fd482e80a2814b29e41b440a38dfa012caa5898a813f341442a93c727922b2a027c54313d1012e18f804b139a0c7c4c2831f0022552c4e3404b809e266c02789990146013c052809f2a52211c7cd851f0e4e4c7c025814b0c12025c18f898f131a118c29680ab03ca1a5c0f4865b1bfa10c44c8409faa5221243d58807108e3e6c28f8727263e3f440a5894b012e263c4c6852d00c6027a052c011009e2652051c0110146292452190b10a3e22447f78543142d028e393804f00e6147c025860d132d027e22591e680e700444ca406586965982027c01100a629140dd84d3029e07947ea834b0f6a1edc77b90510f56211418e84e909de1c8c898947713ee500c02783af1431014e0a78be71fa9012eade9528807f215427e4029a0b2267a013c1f3065500460138011007e045c014804b02ba5a94029852b064600b44908f7910e6539c3aa93070cc6158c98840538052012cb52815d004e004408b803f00a6137c376891520e2486c8ba837108b650fc9ff871f0dba3ddc4194053ad4a1b6404b811728ee) (ReplayFast.packedGroup 6 0x259421c894a854725944a5896319ca254214fc2a3053e095413642b184aa254a153c96512ce258c1098950853f0a7c0d682ab03660a9cb0c918c855706b418742a385460aac4fb89f921e227d2155c3451c5d0a8e14f81ad1c5e0a8c0d996191b56066c153c8cd1196141a14fc2a7053d0aa61a289f0854f00bc72242a3822e1a94a6587731c2236ac3708d6101020b1c268851f20da274214fc02f1c510a760b08d1c8537291c522824113e10a5e42b93b516ce375c71e824318f90a564ca8a4513e227746728a4285273474017c257005d0a460ae837c84f73d3ca054275930626cc4db9165136109863ab9601044d08e6030826081175a9404b815d249608dc4cd89f70102294c52783550dd20864809889b2246292c13d8465144e25fc50c8141095628cc0458dbc846f5a9404b82750472262411b899884735a9404b8291047227d213aca51133a27e48c087d310ee09d2148c35720ad0a164db894d130626d48de89b281db04bc0768a532222293a076c285012e456c213812f00c2095406080ed0f3a1e7c77b87ab2542502c528426184aa03045cf826118b10a16097900704d60d5c4f2428192a2258c4b3894b041625920d2c1a52786524c2b186ef2bee1c5a0d8cbc3036235b213dc45f0c6614a42da427985560ab490a894284eb488c95d4271934226d497089a284db25944a98963046e259a135c9e313c2415c4f242658eb626da130d63d295d097e529899b25ba27da042c20d010a267412f899a810b02144fb92dd14a5021644c851f0472021403389e884bf2624120cecd06a61f7490c423982661b5c81042379d9a0d4c809889b22fd086e5278a532cda266a109c4d1223108364db898325ba268a105c4d928bd081e12a8e28840729242218a2483f727c48c0899483df0974060844f18b2418c68b41eb83d629444cc89f525ba290a0f5c1eb03b626520f5c1eb03de27dc83b89f883df4b748a68a5283d7291c4f88fb31489076e4c4899713361b94357851f1ec226320a5c0cd17810216269812f2236348200fc2f5029500561e986570dda3b9429f852d03b6005400f8139075202120edc3d309ba29ec9a8949683b3095c662414d8b8a0532058c037016105d60ba816f028507567228e28839f12cc3798f44839b066410c41c988e636020e1c4490b864baa0dfc037184506ee1828183029100fe057803e83731cac0aa41b3806e15940c6862d201106ae9da93c30d25068e12a8e1e833f500ca02819f037236aa0cfc6b7280506760cd82571b4901562eb80548327004474440838a4e020a0c4c5050a15061601b95c680df1bac0374177806e4b420b8c0112395056e008883882ab00dc81c414b806e0af20a4c0370585050e01b82ba826f00dc15c4129806e0cb2081c037064d035601b8328814b00447f340a3806e3c6a04fc0371d2d013e027954e80d706e4081405386b204da025c0111c51010601b818b0586010410e403f8c4e089a01bc011007e00dc19289c70642280c06a8994807f00dc190803f00a6012c04f8a79064a028c09484d10e5602943f587f30fbe3fbc0a191490a8e1b4c297936b084e13ac274851d2ad6406475b831b11b209d40354129939627d4269833106d21fac3f987df1fde05c2051c0370096014c01f83252a6210840a4962509a6151c42887f50145027e01b804b007e0c9419080111b12058c689908303ca2612025c03f0096056c04f8fc109a200fc01b83250a8e13a4b239584813f012c094803f006e0c9412689ca809704a401f8037064a056c1b787eb0fbe027c4e584d300965972094c037064200fc0bb80532a620c94094814b04be273c15189ba829726dc15189a282531cdc0a587eb02aa3eec23d8493294a046486a812922523e0c4654177806e014c80a84c512e20b04b12854710a21fd4a98803f064a028ea7280a282e3012c2a3415b866600fa0aac7eb0fe63eec7f78ec5147e3e0c4f7414b86d60cdc4e794cf136d052601b83250642124c86a8f5482873b144e2804b1a41014e00880370642058c01b8325007e014c68e412993f2134c3a6409f86660dac3f587df09a24c24b2e804b139d014e126825b139100fe01b8321007e014c04f898b09a625544678489231e27f204fc0370642282c19289bd0286014c01b8321002200fc0b483252a6225544de89a504c20f5c04f4053806e0c8401f8955140a113c0298a0b131604a4503814b229104a609780370642053c3958325137a00fc4aa8269089e1b1c3768f59243a0cbc32493bf1c161ee4500886d0a5e13743404053806e0c84502803f056e255201fc0370642134c01f89fd00a604a42ed89ff0296519a094c0370642282c19289bd0286014c01b8321007e27f428e9531134a04a44f38a5713f504a601b83212a62269436384d305f225c44fd8719140210f403385c12cfa0e348fa4053806e0c8401f89fd0a3a134c0088a05088615144228ef70252282c4c593bf065e3d6402941298a3a134c22190c90a8900fe01b83210022262c01f8053ad56281a01fc037064200fc39588d10d8e3d6484786350c46014c1ad403f806e0c845058129140a233c4688325137a050c363803e828703a45034129806e0c844fd90c91919014e01b872b0d8e25a417c8971057e53ec38c403f8a6229aa01bc03f00222914029803f006e294a029c053007e))))) (q (q (q (ReplayFast.packedGroup 6 0x56c3188d6b02ee09ec86e89a716060ab404b817108564c644d48459013200d44d5426f936626c4137820f13060cbc0a796d7134d055e076807901120b1445f88c113420c3c7ef89b72846260a076c079011226d4076830302ae26ca137c9b704db2b34842415789b20b044c140ed93423e8c4c1408982ae01e404489af05f627c2044c1570112134c136830707560bec18083b113ea233446590f513ee0c8c318852f19fa1d5cb5889f90d521b3c076426d89a6055c04480791346230445f82f505fa436c4d089b3136e43d41e889b5012e0c8c318852f0eae5ac435486cf0d3e4a342158881084e09b20abc07902ae26bc183816f076109b67f7914882af055c1d8830102c209dc1628d251a3a09f4af592612a81055e03c894d0262453c4d340ed8e461a7c14c85d525910226044830705f603b44fa89f1131227cc0ab895281db02241d8830701da05be0b78a4283b72994523416f9d862652076c089060e0ad41d880ed02de292420d899882df3b0c808898c81db258c761894a8113022403c80ed129a26bc4d889a322560adc4db40ed80f225344d789b109a6106c4c1408980f2022418082f5060625344da89af1362268c4d9851f089e1b9456692ea811301e4044830705f60ec407682ed13ed03b603c8089060e04c40768a4f1486258c28f839481db01e4044830705f60ec4075c2951d86076a044c94d134226d44d789b121ea134c76089b310920bf43d589a31606467203cc0ed011201e419180eb0c62056c6b5872f055a4022075c0ed011201e418182f5064609b40b780eb13ea29241a4899904de018418192ab0876025c518915b2af20abc2298cd9227503ae17a80ea84db03b403c808905020c0c17a8a5104da2672140c30305ea06b4a7180a5055a54da075c4d90c3a1a8c4f9408980f20c0c17a80ed064603ac3188d6b0d520ab436993190932025c98080890cce1a5c34984270b820a0414982bb057a27d415c89f0857b5b043d5875d1092220c83e940914850aee4b192d512a50ae6911851b25d50a4e5238967057227e2140c1ad0e564914a718cc3284e316a075c30305ea03ac149816f056a18744fa89f1050227ca15ac4d3055713645214293948e259c5288a4d0503488c15a416f92c2258c055895281d74914149407981da0c8c0b7807905fa0ba416e8097024a0af47bc837501d60aec14089512556261a140c2bb02360aac65e40eb93f20a044ce80eb068e32f2174c0ed00f20c8c0d686310eae1c44389870d10a61a4c30086672012002402c42e78646025c16ec6c526fe124c3ab80490c76496a15ec16105b90aae15e942305550b76076832300f20df40b782fd06c109ee31884db203e08e60418a8e80f305bc03c8a5112c6266409792010f6e1eacb1a8a1680f303b411c816f064601e4318815b0eae1c8c35482dd04f61b8c26c82990e0a192443b86971f761164a2089911586263213dc99d143604bc13d952685bb259c4a5895709b217248854079835a0b74173806128a20aac03c42e7835a0a04171c06100f10b764b089671296136424f42b589a2171486695c2847306b40b082b512c608e44cc42b582de05840d6830f01da0c8c1be82d7056a18c43ab81ad1a3a340c8db81b501a22e8a15ac161035a0ad437182d9226a0aac0308077173d0b66a28894a856b06b4526828105690b3e4f28ec3133905ce5848a5082df03b40d6912b248a538c0b78a73024a025c167802f02e50b3e1918631001a2ab4b0f4173835a324467f811b125d05be0d682788037066c10c400d803600340b78173291602d4319821e858717141c94207933a27947d189f8834b26744c38a65131103b6161820701da137c17e8303002214ec0d681a5059e0dd41238bd2859f06b429d84df034a00447d7809700ee0b3c4b2808104aa01845d942cf835a01dcb3c82a08587081c07684df05fa0c0c0d685eb2d8a0cbc1ba8faf012e0b0c4b290bd13ed0b0e15092ab130e0afe97089888543254c9708950852f266c900812f28b109e686d830e836313b412a894a81db081c07682bf058606c2136c96713f204cc94141b185ea06b413682a106ea4b6c7e382552086025c13c829703610a8612a82a085870afc103878501da06cc16782c312ca1f8c4cd42cf81a6258c4cc80c128c10b0e3c282f505860dd496d8fc709b20e5c04b86ad058e0ac437290f71b6221dcb138abe858f034c63e8e3509da2afa161c785019e141c025825511450b061a3814f254a121c35486ad02323d0404b42a19c5e0d3415042bf805e012c10342bd92a609bc4f942bb869e0d244c442a1835a0a844fc40ed81da081a155c94b04de265a140c96704de2932076c2ab21b60a04076899b130e26644ce84d92d110a861a282a08573146c93242a794a627dc53289e2845f134c8654207845e081c17e82f5148a277452184d921b65a245234207840e0bf417a90db054e0954722420785fa0bd41b68207054f259c1a682a6856b17142f48e38845f08bc0018371035a257c4f882a904aa0a860cd8242853f095414b8daa8487369c42b93b516ce3744716824318ed08be11783711c8a0a84158422f853e0c0c11783751a3a0ac415a8255048325941208966856b06b41e993b5217a0aca117c29f060606b471482b1068a2a8c42b93b51bf208bc749429f853e4d1c15882550567) (ReplayFast.packedGroup 6 0xad401f820313ea2664512929526c900fe03c803f13d627e49d0898880f31cac3ac86a900f227cc4f59599131101e676186e5131e24044cb406d87620c0417d830701360a540758069a1ea27da00dc035015e006c231863300d226041bb8419044501a600d8633006a118c00381d70d35006e00d80598646000a01fcec314ca267200dc035000e0eacb5283b106020bec183801b06ee0dd40f580af291614b4239853f022e1dcc3ba8e5d0dee1bcc0e7803f0cbe044c0c38f6c803700d400383ab2d4a14b405783b106020bec183801b08ae041c085806d03a207ac98e811706e21dcc0e495f9039d006e1d596a5060e0bec15a83b10602006c15382470cca000c1b88e93028e4464327401b87560c1c17d83b10602045c02c83710d4a1dcc3ba86e10c92006c5278a4b143227dc3a28a328037006cb5282b520da242c4fa4059a8ae0df200dc7272d4a13ac28f89f114861b94098827705524152003c03501620044b52815d012e001c18182fd122a5a9c7bc84df241245d4280845b00b209c48ba8427060648247bc82fd012e006c0348a4b1432278c51985c7074643fa034c4cd00d2019c1c680791e620e3c0ac882a80f3046c0ef956e80d3286c4f48a6513a9016627086ed243601a47758223043e217c05680588037289c4f592e113ad001e00389b3000e00d405896a5012e00444d3801b005a04eca5085e9159a42bc4d4401b934e5a9404b815d002226d4356813b1352551c4d8912d08ca0df427f85010ab20cbc25884b304ca56a43b895e71355001e03c82f5006a02c4b52809702ba006c4fa8131000e14ac09d808b10e628945288a1714621ba4255400793ea05745278007225a04ec23285590a02289450b84b3046e1e144cc8a31029e0e8c21494f2800f2924b52809702ba414c2f48a17144a171c1c6819f04ae001c719401b80f20bd401a80b12d4a025c238815d0022132c00d852b005a04ec86786df10e65284213817f159a022c91180a513d2505c4f540a58262029403391c3145e02ac51a40a5943602ac50a408b805a057486786df02fe12b429582f5002214ec39580a529c6515415680bd0fee03f410e401b8022029c045801102ba0df4197912d0a3204ecb5280970f0a492c00d89f7144e286451986e50955006e23886ad0e4e006c2e489e9141a26345078539018e588a00dc509281221dc3e9801a814f5a9404b815d20a617a4566812d13ee292c4cd8a1901021b948448257014e1f243ec412d8d5a05344f98a23142a04b4a044079806a02c4187836d2d4a049404b807913c2046c0ab802d0276119436c8a4f144a050450b86b519c1055eb5280970236055c295813b10e60a920abca510e524d0c5274079861e0db4b528125012e05740088079005a1b641be832f04d61ac408d8cda80f35a9404b84cb06da057400881570a560a44867887305ae05fc566866502e2046c03c4171998232bc11a8ce682af5a9404b86d90bd22b340ab89e30d62046c67441578e4e068439382c2825b2a5c43c40b1806a055c016873702e202c417e81fb025a290452381d9148507ee4db89b113661ca415a8aab0cfe269a096c03502ae00b40b880b105fa0bd40fd812d028b265ca288a48825b00d415a820713320e9409795cf025a0512103c6e30b8a1c24a4f887711023eec7f788fb26c62644a9c898e83f727940ceca4d14a2474c04b852f2296286a058c171006a055c016819d060602c44d78a4113e2291c0558a42816300d40ab802d02e2067418180b1134627e44f989f503b30ad435140b1806a055c0168171033a0c0c05889b704da26ca058c15702e2067418182b50d4e00d4181802d0646293452893d511023fbc9b18a290c7602bc0588260839b073496e8997015626620e6ca4d133a29440a7834704e643a20cec171033a26dc4d18a651341067601a8157005a0c8c0ce89d113e60c3c17382dd023604940ec419d806a055c016817106c20d140cd824304ae29344cb86e92d7905c601a8157005a0c8c89594e302e226bc520819d13e105c60ab912b29c6491424d8035005a0c8c0fd81710606178c0e6819b19fe095c5249587132d07ee4d889832b3226a20edd155130d07364fa814d13e5067e50b8a490336171c5454171a1b605c4187418b853626ba0bbc0370012062c0568a8082af055c17a90f9060605dc52289f7149e266c15a9213068e1edcae78843202607340cf417786060bd40bb8a4313e207ec3e98877244a284a0bbc2f502ee552c4c44177860610e44cc8439068a066c10c87d310ee48944c6415782ae0bf40bb82a7031206964ee81db13e106260d2851f1efa081a0bbc15702e317ac1b8800282b710e44c3415782ae293c52189990a3e09e47be8a5082af09e40ab8a4513ba291c105899482af0ed428f90f5011327947be898680f327944c394a313a900d60448035060e0bec5fc815713ea01e4107823a80f30bec18389f509b20eac8ad8bf907620c044fb80792d1227e20abc089006a2fe41d88301060e055c10783a714ca0b3a0abc089006a0eac5fc83b106020bec18380111d7209dc1a28e4a80f3136c29387b311f211cc008853b022e1dcc3ba81cf0cbe044c28b8ee703120f9c82483e9030e089a01ac079006a268c17e89b306da26dc076c6e3226a260a01ac079117e23044a68089002203b40ab830304de)) (q (ReplayFast.packedGroup 6 0x34426886fd1312073405880ec81a326744fc824701a1027e09a806d000e1cac0aa8097041e0cbc762884510923bdc04f93bf131104d6037813509a227944e889df0e520d2433f89d4826b01b409a852f00de0c8c39587590d5227449528986826b04d4037809710de274209ac06f00da126c4eb962503b6277a063c9d125ba261a03cc12f27b23b5a037c28700da0c8c03782e705ba0494191813480df01bc03c809b949257544cc407980de0f6c03786e3205251444c6406f80da01bc895819c80df01b4191806f0936026c8e980970a5e01e204dc999144a080cad7406f80da003452689f9133a294450d8133244613440e1902b09ca147443b8a29209654e451a406d80de01b40018011160901be063806d800600dc86d806f0006001c03680831a5d01b6001803700d901be001803721b6000c01b8011000e026c838832f027601ba0a1c6a90d6a2b9a037c13713e2277404b827700dd04ee065815b019609dc990809700df01bc724409b800600dc008809a811f023c5b78514813700fc04d89868223044404b413793ba291497089f0826b046c66e40c7815a147c09a40ad89a6151c4228ef71f76031caa480ac8223044409641359336294caea8a4a8223146c088412d812e146c4cd8f7d14a50446044968b1a41041eb48899c81a70d44068c4d1013e1edc424951d2265031e7ea89968117261c4ee8b1b13c9016604589868083010431b8f1e801b016400640c184ea053c4c140b183063e0c44d90130e520d245f290d10d52170416440ab9b5a2622053c4d92119007e0038149003e063489240a5800e2b641bd407b826218aa019c1830065006e1a3801b242500ce8238136801b01ec008800d000e25941bd899b065e04bc9df80330f6d01ee0068965148a266c50c807789a603043b7406d93ee293c72689e280ab2bbc0f840418306001c0a480a51cfe3b1ca84804128f645f2026c011005d0036003800d00220dec1978adc8037027c3db400d801a006c01b804d02c257a2026c04d00ee013400d8037000e01540b0806d15c60de202ac96714a20f044ce404f80aa294200dc04d00360034027807b132a257c4ee81a52e0e137450981d3012d01ee003800d0036013c90386a9009a029cb8384dd02c2025c1bf832f1f4a259c4ce89e5025e01ea053c00d003601340278007078602ac19792070d523e9405340ab800e2e62053c1071339013e026804f00ef265452388851485013e026804e80ab43d44f2404f80da02ac1e08076809b001c02681611cf1013608b801b0bee003400385d3009e177c376920700aa0584b73943b246629ecb0895e904120854069809705422a4402680a70182316462b822918a9029e4c4856d130d013e027829500ee0f044fa8fa313c102960a481150285026e14a803f011710e44e8404f8546254a00dc01b014e013c4ca8a410276291a027c51f009e0444526404f889e483c4228fbb2a5602b200dc00d00360d640458007014a05840278077022e1de404d8a4104ba345204dc1ef149243d44ef408ba80e41c202ed529013e212200dc01b132e252c12e829c8037058468e801b25223bdc42293271621006e4af82b312a5003600d89b5016201742fb801b136e2534003808b130604bc14292a12c2a47a400687b51352269c3548a97012d022e00d80b10bee022a02ec0c70162006c45f894d118226c44c1812f00ba24241f889b680bb026c063801b01620a144c1894d000e0d64a3b850100ba56b4060834b096a48ec64340c7803626c44d7898311c22532058c01b018e26d2006d615002200340588238818f031c00d812d129a268c4c1813101a2260c4a680070f0a034c0608c82825b006c87c40c78036268c06389b081a34a9c4db40c79306253406092cb0f721e847cb89a680df01bc13f40bd8e322504068893e8163137cb6f938d00de402a041c03706e641c203ec07d2011006e00d8011018d01de4ca899b130e43d44cc402f800e397a00dc09b000e02f400d80c7005e0dec1978083016247a4b0a89710d5201dc04b891f1296259c4ac813512ad02c60a08061028e02c44cc825501822f0c0968c7c816302c48bf905711362a3404b4147933a1f8c52840838036031c01780070a7602f40a386f109be47a4b0a871f156a57dc03b851501063c5c768945d0dba0bbc00494270aea12fc0f8885f0d121a3c21182c70362320a0a3c1a30283259c16c896282771c942fe402f800e00ba096d42725c9042e003837a8037006c4a982b105c5006e05e801b0481041e4fc92131dee03f6422921f143502f62fb80bc80bb51dc39985110a1a56b437c853f15664e6c9d285b90b7a0174331854f083d03ae1a58e60817b001c063802f001a174c05e84df0dda1c7c88085dd2c9216c4b09885f0ca64df205ec1a3017900be0178e1e818f058404d40bd9296254cac3896281630a5c52940ada18e2672055c94b12ca257c9d78966814f252c4b2895f12ce25841ab95d3206502964a589652a96257a04dc0071a5d022e4d789b5136e4ebc4c1406d9486293c034c999275e294201acd032b02317200dc19b053d001e01a8007060e0eac17d83010762006c01696a5007f0a5404d8069229a393200dc035000e0eacb52806d000e0eac01a96a507620bec183801b02de27c200dc007075614bc191801b006a5a941d882fb060e) (q (ReplayFast.packedGroup 6 0x4a4a23800d1336134c529812d2552137442297070a96292c2248a18803f003400f80970a3655244cd401f801a007c017835901d6266a017c00d076a293a00fc00d12e226d40038129139a278c0bc8d771e0e24ec361818f03224dd472c8de1178e010c2c081e700c2019c616892d272d006e07280b8802b07fc6eb400d8e6e001c0948002800f0134006801b005a00bc522802f002a00dc026801b001a23a447380070bee291c4ca85370e4a00cc4b88a131846025c16f816b1faa135c510845d029e1ed41c68f930ba2120424183c50d5204649bb8f69003e12c41e74033805e013400385f71269001e017804d132a00cc026802f1426135c4f88133000e26bc0338a88800f001c00d8015006e00341c081830bbe013c94e4033805e01341558a43009a00bc4ca89f1068e053c3728133002a003400d802d000e00cc909402f807e006c00a800d005e0614197802d133628649df8ef7108a01444b8804080a3014400d800d007e00b412f4051802a006c006802f030a0cbc01f802d13364efc77b884514325a84020c1bf0082025a027c051059500fe003801b002a00dc006802f030a0cbc01f8971036605dc611839d2d222afc732403f802a00dc0178185065e032c027803f020d013e003801b002a00dc006802f0702013401696a1012e3b144228ef7027a01ec87c81830c0e177c0f08657059500fe26980a480671edc24387d72026046401990f8805f00bc006801b005a266c0a78a4f007e17dc52986e3069e01e2020d07d087a289a01fc02f001a006c0168a4f1336005400380d313ed00be01785f700d243c42fb9163020d00be00a8037000e0dec19780cb00ba022a00ac02f009a2774017804d001a006c0168a45005e0054026801b008200fc027970709ba025c8f588251dee01349008994809f2654a1189f0807f00fc017804d148d010601f802f009a291c026806f148500fe0178015009a003400d802d000e3a942fb803f0bbe481cb738a7b026e025a017c00d003600b401789e30a3e00bc044802f0bee0162017c015001a006c016802f0082294c027800d003600b4003899b025e053c1a79137149e481cb8386a909ba4ff404b404f801a006c016802f054e0106006801b005a00bc47888ef002a013400385f7133600fc1a5814f240e2a9c53d8096805f00bc00d8015009e5c1c26e8041001a00b4088404f8312010600a8007001a006c01785df2dce481c75285f714f6025c15f801b000e005401785f7240e41c419786a90a3e243c065402f805e43d4034402f801a006c016804d0bee00fa00ac04d002a26bc01785f7002a01344ca8a47142604bc26b80671db900be00a804d13ba005402689af002a003400d804d005a29140178015001a006c026802d031500be00a8007005e01341e986ed276a050c02796110081013e4d789dd1b5a27c200ac00d003600b400a89b51336286409784d300a5005600a851f0112001c017804f0de2050c06d4053a1c63f52027c00d003600b40038015041a01b40424015800e003400d802f009a00b41e980530cb64ed487c80bd0d1a00540408a191b6628ca00ac007001a00bc026801b005a014c87c83d3276a02f42e0865b0a3e00544ea89d900ce019200ac01b000e003401783d3009a00b402990f9276a02f434686890ca61bb40a180412c2202ac03e80830036001c1e9865b0ba6010475e80971a4e005453d8ba511b100be026802f001a006c0168a4513ba290c02785f7148e01be1559688809f00bc006801b005a0a52020cdb71c3a06bc0da81b71afa2f3c8768e6c805f003400d802d005e086c0278069008201ba045d691133101be109808a805f003400d802d000e014c87c802f00db023c70f8209042e379c0d582291b7101061a69162803701b403780410646001c04f801b0d8e421c04a80b106f628842e08995012e290419793bf0f6a1edc2e888070f56284c054843f1e623bcc08c80670c8e26ba00dc06d00de0104521801b13e244ac40d401b80da01bc0208a43008201b4037809f000e006c4ca409f80da01bc0208007013e0b9c25d89dd02364d6204fc06d00de01044ee8a43103601b403780412256265476189f080df00340038ad48083027c0378041133101be037806d014e44aca1990872c4a02b2020c041013e5754524406f80de261c0368041014e44ac06380d1a866034404b40c780de027caea8af88163001c36981750a5e0c8c488937f09ba18dc1c285ae814f0104053806d0162031c843898f1312147411740c78082029c04f806d001a27d452484d31f06226c44f90131fde3b349b189b31a7a2892058c041014e1d7c04f806d02e6421c7be91730a3a27aa053c04100de031a020c06f014e261c4ce809f00da0c8c395815513321b1c488809500824872053c09f00da029c05880ed065e4efc77b8845286a29448438a2881db0c8c08540b180da083c395832f02aa025c7628fdb1089029e037806d014e0cbc9df8ef7108a50d44f2849b13ad029e10789e4813f04ec04f86e30162003403684d1028e265c8d1889b113e210c7f780a726c603b469e898e828f04ec58d809e82770d3404f40d18a3602b204fc09f01a201b4895899d149a4efc09acef7108a323450d40d180da027c8959162816301b404f806f016251444c340b1a256279204fc09f026a01b400380d12cda) (ReplayFast.packedGroup 6 0x23a40278021002e003c00e80231d8a211477b88bd1fd2234202fc5690ae2033c3c280330bc2013c47588ed11a231a4552404fadee083c197912b001e008400e80170046233445e948311d101360678459192644b4468403981fe03c407b4033809a001c00e80330aee15a401c86411be6017a01cc04d000e00cc01c80cf070a15dc2b8856908ae03dc208866122ba18fc1fe80f100c101360198039019e013422b804f27f6054a027c8d1006623ac12d90e6809b00cc1c2804d0e6e234447588dd294a096c71a838d11a90136026803311a215a42bb863d11d62374478825b21f501360b180330072033c2bb85690022116c9fd80f7082218f48ba80f1264a0142019c039019e3a9436480d708ba192405f804d122a4fec46888bd11ea23c41a1872500650136027804d11a223a4031c00d119a4b7445e404f809a23a402788bc809b00e475288f48073013447488a50072033cb0a845911aa23742208eac809b0194031804d115a013c453404d80ca234403188370099018e47a804d0a82003c00b803900e201942bc857d0ad22abc727832f02ce01bcb4888a6809b00e40678385009a4b34478404d809a11eca52404d8a82003c00b803900e20e1403188af116e22c44ae804d071a046c5ed88ab11fe54c4454406391ba003c00b8021003a008c007801700e20e1446a8063071a2f6a027c4d3068657449ec889f0eca192420882db084e02fc622854a807301940078017114a00e426f816900ed00e6452804f023223ac03493dd1192008400b800f003a008c266803900f201ec03388490f5622f409790a30376230203dc07900ca2294027811911d601a40108017001e00740118abb02be237447583850aee15a47bc88f10c7a182cac98d4280f32294027811911d601a49ee88c90aee15a436388f100f22aec46e863d0c16064a03cc8a5009e23ac08c806927ba232436388f10042005c007801d00461aa4445806680ef01c4037d4a711a901a6452838508f613749c68437092a529403388dd0d52211c3058f9b0e79019e47488b925a5013e007801700e201940af80cf070a003c010801d002e013c9c684df0aa6048c01188dd22f62352027c8eb11d222e426992d310921eac97b88cd11aa003c010806320362e4c0958a6d024500e6032800f0042007c01c80670246013c0b48069192101b603880e111a901a60108017001e007403380230236232401b8065009e05a40348071174101a6452806311a9013e007801d0166007c2bb8569009e190403440678aee15a41c2937f0c7e019400f8039271a10dc0b489051a3101960328067029501a645288eb291e2372033c007001e007405980cf071215dc1c381ed19260334212868b00b901962e980cf0dda14f423a8021003a0194395912b02a2324c53796292da5019600e800703d2003c05985770ad218fc02e4061800e007c00b8021003a003c9e681270aee15a42e9863f1a89017e0f6805d800e007c007856900a207f401b819680b3001c0944053abb60fec22a863e809715dc00e81ed009501463098223003d013e06783850712596201cc03904d2099c456404d916225744599183115d012e11292c1003d00fe198827706d21fac3f987df1fde00fc2a34041ac5e33ea019d3d72b9100a61a7830b2345007e4c2834b003e271c01489cd2d222612014c03312da00a400f89c7001a26ec4c2814f09822714b508a72805325b400f89c7001a26ec4e792dd1309007e0198041005227244b6801f2d4a26fc7bc920922ea27144e0864315e6116c1c68e9f13864904811804b1ece273a019c0410052272400f89cb009a271c12989bf0066551c82989c0809b272c4b6800d137600a44e4898502621b9426895d12b9e4014a0188810fb60132020c029139225b400f815d138e00344c284d324965744ae789bb11021f6c02089cb0dca46a4a01804da7aa5014271821900be267c2e082cd033250e2020c01f12da05744e3800d1376261496e89cf06c604fcb508a73008100a64b6801f0052271c4c2802d008100a600f802d139a0044b52815d122a4b6c4e289bf13960e041be89c10d5a2fe4014404b84a606a43258f4713890106b4889cc807f13ac274831a803f26144df894f003e01dc4e3401f807e253c02689cb003e04fc4df804b139e1b8c019825303825514020404d8096273c01f82530e6e07044a78ec9009a04fc4c2915b084e11644e48af305e501360e08ec909be094c39b95f302f9012e12987370382253c3c289c90096272c764864315e6097471d404b83821e144e4803f04a6253c00f8033027e26fcaa38041adf6270201fc94f04b2012a019c985138a007c84189bd2d4a253a00fc985210226f4008801f00660d641b6837a8067094c8de89ce803f136c2938feb13750036006801f05f600cc4da81d5000e092c4e64033803e44ac01782fd000e5c2c4e7402f803e0bec17e912b007e00cc01780c0807f00b40a0824f03a900ce0a28a4c805f098c0ea401f803e44ac017803f12ce00cc07e403f803e44ac017802d149a267409a8fd4805f00bc074802f03ca00bc0038541007e0584689838103d2215401b8c151c0100fe00f802d007e026a017c007005d00fe016912b01a100cea95899c805f261400f912b139e3df428d970d1389007e00680070252007c52783b3288e294a00fc01f000e)))) (q (q (ReplayFast.packedGroup 6 0x1ac4527400d801a259a02fcf09109d017672a828d19d9003600683b90155003602f800d12aa003406a8729066e01744ae84930232296a02ed57f00b9017e006895520ce258a006c00d00bb00444af402b81c6094401540578b3a0fd405b405383aa34ba015c02b00d5005e395801700a64dac3508aae8047420c4ce80231331013660f81f918910026004874f00c5002603080890012346c01b809f18160ddcb5d402d805a0182024c1d1014900e60dc8a7280471d7c833899c802700440b4400b80161aa40088013210600e44ca89970d8a134ca21899a8027001c0058a050092008c0078d411a8a19dc68e400b801601dc03680070cd6012401181ad0dfa1aa400780ab006e1a6c21380132e0e137405d8125009a169c64e8c9f1922323c5f78c9b07be08b406f80d5189e2e4c3a88749011a4cfc5b0404d802202ac841899522de264a009c011000e008c01b8017015602a435c86c5155a4ea41af827f024a32646918249210601744c9957f1339002e024804d05fe015c00980190016003c349869b22d60774333808f00e1015e024800f009a1a4c34d870d0e260bfc01180372722015c0ee85b927ca02ac02682ff006e4e44011804080af02ac01b8cb9016202cc02b8139098602f49fb404d8092008c01b81e100be32e4026405f80920064005920b03c2003c53386930cce023a024c711004634ba01cc0ab0022420c4ca8f891325008e008800702c5003e00780230151003e007807b015600440038163194633ec1478d490e9e0352007c03900de001c007801102c6344c68e8163045208ac68182d70185003e01c8037002e001c092830d06121374054874f00be019403e937f001e01248f287168073012c037807b015600dc3a790e500b652547f6856f0dea00e4055874f00b6439408a8e1f006e241c090803b29a607840d382e0817b14f420a40b78d42580a00ec01d1aea02dc72b40b9815602460488cfa816f0a3c66640b588f202ce5aa8b5105122d62058cb5716a60a245ad40af808202aa026c0ab006e0132056c01102c502ae0558037005a274a055d083006e261a054c00701a901ae2c283b700d5007e6158bf5051a3132003c007003d006e0f9801a814f07cc8e340a583e61b0a04fc1f31291026e0f98f74812b07cc70a408f9c4e007a045c1f31f7902260f9810c810b07cc8ab408383e64a3a040c1f328c901f6312801e80f7085c00f407983e6065a03bc215003d01be108801e80db082400f406983e6063a033c221003d019631b801e80c707cc094406183e6040a02fc63b003d017613b89f0809b013c780804c8053053c014400f801e403a029c00f2af9014602d8fed21c9013e64a8d2d051e33d2026cc95126233d2025c05901a900e679f812480673344721828d1ce100be1228058805b001c00f8bfb0251008e318801e802f005c46790831175008667d8d250516352200ec9451279005e00e8017000e2fec00f401d80b2005e00389b9003d003e0078021002e14bc01c88eb237223548a588e8801f008400b8039019e53d4007802d2d5622f2007c0171d42033c01094f5070a003c00e80b5004600bc019804b000e013a025c037001e15a400f819700e5008e01180338aee00740f84023801e007400b8ea1016a008c31880508047003c00e80171d4202d4172801e802f0134025800f002e229401180d502d201b2011c02300650136478804d0066035c05f86c90c920e1c06783892b5200e447a88bd23820d0c44f87bb2b91013602588d0806715a402685770c7a23ac47888dd0c1600e401985710ad217846348eae809f05a446e81811801013601080cf009a136c9c3404d80660084025852d0072033c1c283890ae2014c02e804f07f618cc22b816929a6013202ec053009623a401c84d9019e15dc1c3856907d6192446888f12a3621147dd91c111ea3e9c31f88eb015e096c06440538096008429680330072033c1c285710ad23b8477185e102d201366348d408097014c02680070aee15a43228df311d200841c280112ab6012a029c04d000e0084007801d009e02ccb5288e8809b23c4006803909a2001c00f85770ad22334029804f0c8a237402688eb26c62124421903727aa23244608037060212e2026c0cf009a117446a90111149013e01080cf070a0e242bb8569009d014e01080cf070a003c1c48577070e00742b48df3016614b477188bd0c7e4b74ad488f4809f14b40294039806623b2017c0210a5e033c29e8385001e0e2423a80370e9e1d4cafc849680470084a7a80ce8043008401180110af200cc2b4802f0071008e0278021805e00cc0078021003a005c47888ed0d5a008a027c033009e00bc2bc85690daa0354746404f91d2001c00f804f00ba017c30688ea80bf001c2bb8569005e017431f8579006615a401786d51d66243401b8e8880bb013c0038569005e033c007857700420e1c00e801700be01847d380b70c8a4f3402e4061801a025c47a8ff91199017e752806311e9013e01788f0809b0e141ec40398daa3a32017c039009e00cc0078021003a005c47a88ed004622f4474804d000e007c017933d1199013642588a5006623b446883111f6a192420880f905b500e602780391aa2052a01cc52b009e00cc06783851d423c8422c804d192600e447a88ed117a23741ec88950c62093400f404f80be) (q (ReplayFast.packedGroup 5 0x36402385f3008a000400283d8808f036403f8eaf1d3e2cf4754800582020012022c0ab1c7e38d402386b500b900c604c803d0012001c009802b006e43b404c803d0012003c0148f17032a160400240018be6003c00087950f323c243c08615008a01aa002cd1d1a8a350469d85f30cee00c41ef8004808b02ac2f986771e2a3ac2015c03d006e00a478b945d0132002400790ed003202ac6ff8e031bae01147028dfb0cee00ac00c803d0052375c06c80dd28f231ba015c001009a1e5435a805e8053026401e80090032071c0158dd71b3e08cc63780291a25011600c8099007a00240078e0307aa0f7c3d28dfa805702640e3803d001200ac6d5823f18fa00a468e4009806e0204004402b845207dc0e3822d18ce340c014c007002203d40b2401d83a2041200ac0191abe301489740098032002471d801518510066016804b000e00dc00881630032197c092811308e614bc00e835f16ba015200ec04b0a5e011200cc011005a001c025816300da01e40348019003a002c01c853f243a0b44032802a803b0044016800702c634bc0348019005a001c02581e305a20b5481e802300510066016806d000e00dcb088019061a0072034c02d000e00440b1806d015d011629f80550cce011202ec031109e3c2c04e405183ae01d2021c007006e028c0218200807300dc838800a803b02ac01b80508033001c05580370016045c90d804b0c0200e40f88125003209f400e4027815630ac606828917e9002e05580370022058c005812500ba328a005c07b00fa00440b180ab0016124c0348090801700440b18cfb035a137423d80ab006e01bc69d937f004e003c00581091a8a00841ef8f39180101f600881631a3a34bc17f81c51a0608c4a7e407b8022058c02584dd015600dc362852f26fe4d4478b802080f302ac01b80b480e300dc563804a80df12342459351004101ae74f86771d3901a6013800a806701a4019403f9312134c01f404d809a039a02ec05d0b4d01a604381f9196d019e01b8f3880bb420c08d8992809f003c033404d9e1a0002021c0430b3601e2014ca0b140e00a44c540478062162c1ef8f0e805702ac0088163009d002688e8009009a01ac6259345186d002610281f71d12380c05580091d6600ac0238f8d00b900ae1028e89006e021474f807900d2166c7578e73009207145f0802b1b9101ae88e804d189219c42f78c37006e02ac0048085189a310c2c4838300de06b403580790ace166ca0e8c47185616a40b6869d186620fc2b081d10d621fe40878b8a80d702ac023806a80df02ac01b8069011601ae7c6801e80cb1d443a486050125018e05580970d6a) (ReplayFast.packedGroup 4 0x600e80011865007e00e80011866001c00e8019015600dc00f809f25f6020c2b380290136025432f8283006500a600f8007006e4bec00c80fb09f5009e00c8e051d6607e471f401f803e0054003401f803a007c05590e500ce016a00fc74f00b1007600e801f004e001c1bb8030802b00646af80151e85009e055801d005200ac00f802701f60102018c0191a2600c467d4027804e1a841f9801d005203ec07780370072317468e8313039655c2014c027003200dc00980290d420fcc01c831303961afc68e403183ea3472014c01d0026007c01580ae804f009c00980ab0056007400f8090804f007400f802b01f602e200fc0372a3d00760158001015600dc0148031004e00747658567003e0fcc01c8312804f0004015802717ea02ac606828f189a00c401486a107e630f400c8c1f006e0c24169823c801300640044031803200dc01d402b803200dc015803100520c4c01dc007009201ca01ac0fb002500c601b802b00620c4c0e58019208202b401a4031806e006400383770092344ca248052805700dc015830701e500ae038803b006e241c092800b09ba1bb40288716805300640e8800980e6013a002c2d3080100060008099003201cc00080990032013a000c099006e00f48768009001e00a40ca945d1e2e1604015807f0062))) (q (ReplayFast.packedGroup 3 0x6468980051802002468e80e3001a1c740008ba31a3a038c0078d450e6e009400c8d13002200541ea83df07ba34ec69f921508d6005cafd40158be601fc05087990f0208a430c8d030b06329c6a0400980120016002801d006e001400380951e6e04741bb8245002a027c97d801b0086018c0134015815600dc00a90e51dd20fdc02b401d800e006401b84fb25f600c2002c019006e00440b4801d000a01dc97d84fa800b006468980ab006e00440488d2f00821a841f980c300720014186401d802205a400080ab006e197c0928f39014e3ad423d807707aa545467d80210212123469d4001803a007c00080351a5d) (q (ReplayFast.packedGroup 2 0x1c4afd8124800b00b400380c5000200e4197800b001e262c7128fc30a3e264c4cd86c52bf500060168007003202ac01b8011018a00044c58163004600fc6978d13022e047c0bd4001805a001c0de80112d56000401780130003006468980051802000400381f700a5000602580191a260184b4180011746) (ReplayFast.packedGroup 1 0x600b40038005210603540168007002200040b1800b001e02ac01b82491946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34990 : (runProg 6 (evenMask 217) (s34990,get4 s34990 0) p34990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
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
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h28 h29 h30 h64 h76 h78 h79 h87 h88 h93 h100 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,(R (R Z5151 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1994,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z7628,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3863,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1304,(R Z5255 u79 79),Z1304,Z1304⟩,⟨Z2176,Z7121,Z2176,Z2176⟩,⟨Z2863,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z397,Z4292,Z397,Z397⟩,⟨Z1450,Z5690,Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R Z7317 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z908,Z4892,Z908,Z908⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z6669 u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨Z2522,(R Z7453 u30 30),Z2522,Z2522⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),(R (R Z5167 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2046,(R (R Z6972 u28 28) u88 88),Z2046,Z2046⟩,⟨Z2764,(R (R Z7652 u30 30) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1341,Z5349,Z1341,Z1341⟩,⟨(R u43 Z2216 43),(R Z7186 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4604 u100 100),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1558,Z5784,Z1558,Z1558⟩,⟨(R u45 Z2334 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z972,(R (R Z5075 u14 14) u78 78),Z972,Z972⟩,⟨Z1784,(R (R Z6770 u16 16) u30 30),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z7501 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1161 23),(R (R Z5183 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2062,Z7018,Z2062,Z2062⟩,⟨Z2783,(R (R Z7688 u28 28) u30 30),Z2783,Z2783⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4128 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R u107 Z2240 107),(R Z7233 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2979⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4716,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u23 Z1581 23),Z5862,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2435,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z1008,(R (R Z5094 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1862,(R Z6824 u88 88),Z1862,Z1862⟩,⟨Z2628,(R (R Z7545 u64 64) u128 128),Z2628,Z2628⟩,Z3489⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3811,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1213,(R Z5210 u79 79),Z1213,Z1213⟩,⟨Z2090,(R Z7070 u88 88),Z2090,Z2090⟩,⟨(R Z2835 u87 87),(R (R (R Z7747 u28 28) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z363,(R (R Z4164 u14 14) u78 78),Z363,Z363⟩,⟨Z1398,Z5505,Z1398,Z1398⟩,⟨(R (R Z2294 u76 76) u100 100),Z7276,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z2999⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u79 79),(R (R Z4764 u14 14) u78 78),(R (R (R Z825 u76 76) u78 78) u79 79),(R (R (R Z825 u76 76) u78 78) u79 79)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R Z6356 u88 88),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2505 49),(R Z7423 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1041 u88 88),(R (R Z5124 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1964,(R (R Z6880 u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2675 u100 100),(R (R Z7588 u28 28) u30 30),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,(R (R Z5155 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2017,Z6938,Z2017,Z2017⟩,⟨Z2734,(R (R Z7634 u30 30) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,(R (R Z5281 u79 79) u100 100),Z1315,Z1315⟩,⟨Z2197,Z7154,Z2197,Z2197⟩,⟨Z2867,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z404 u88 88),Z4360,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1460 u76 76),Z5697,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2321 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z923,(R (R (R Z5061 u14 14) u78 78) u79 79),Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6725,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7457 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1149 23),(R (R Z5171 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2050,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2050,Z2050⟩,⟨Z2771,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z276,Z3988,Z276,Z276⟩,⟨Z1346,(R Z5383 u100 100),Z1346,Z1346⟩,⟨(R u43 Z2224 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R (R Z7839 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4636,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5802 u100 100),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2357 109),(R (R Z7357 u16 16) u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z986,(R (R Z5080 u14 14) u78 78),Z986,Z986⟩,⟨(R Z1833 u100 100),(R Z6781 u88 88),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u49 Z2576 49),(R Z7507 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1168 23),(R (R Z5187 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2066,(R (R Z7033 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2787,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z322,(R (R Z4140 u14 14) u78 78),Z322,Z322⟩,⟨(R Z1381 u28 28),(R Z5475 u100 100),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2244 43),(R Z7239 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2986⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R u29 Z1585 29),(R Z6068 u30 30),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3191⟩,⟨⟨Z1019,(R (R Z5098 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u109 Z1918 109),(R Z6840 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R (R Z7563 u64 64) u128 128),Z2648,Z2648⟩,Z3512⟩⟩,⟨⟨⟨Z164,Z3826,Z164,Z164⟩,⟨Z1217,(R Z5216 u79 79),Z1217,Z1217⟩,⟨(R Z2097 u100 100),(R Z7097 u28 28),(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨(R Z2839 u87 87),(R (R (R Z7758 u28 28) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z372,(R (R Z4172 u14 14) u78 78),Z372,Z372⟩,⟨Z1407,Z5614,Z1407,Z1407⟩,⟨(R u45 Z2300 45),Z7285,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4769 u79 79),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7427 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5129 u14 14) u78 78) u100 100),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1973,Z6893,Z1973,Z1973⟩,⟨(R Z2679 u100 100),(R Z7598 u30 30),(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,(R (R (R Z5159 u14 14) u78 78) u100 100),Z1130,Z1130⟩,⟨Z2022,(R (R Z6958 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2754,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1329 u28 28) u30 30),(R Z5299 u79 79),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2203,(R (R Z7176 u16 16) u88 88),Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R (R Z7814 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1464 u76 76),(R Z5760 u100 100),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2325 109),(R Z7330 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3093⟩,⟨⟨Z931,(R (R (R Z5066 u14 14) u78 78) u79 79),Z931,Z931⟩,⟨Z1755,(R (R Z6747 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1153 23),(R (R Z5175 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2054,(R Z6997 u28 28),Z2054,Z2054⟩,⟨Z2775,(R Z7667 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z292,Z4020,Z292,Z292⟩,⟨Z1350,Z5398,Z1350,Z1350⟩,⟨(R u107 Z2228 107),Z7211,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2962,(R (R Z7848 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4676,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u29 Z1573 29),Z5828,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2363 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z992,(R (R Z5084 u14 14) u78 78),Z992,Z992⟩,⟨Z1847,(R (R Z6792 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7514,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1205 23),(R (R Z5191 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2072,(R Z7043 u28 28),Z2072,Z2072⟩,⟨(R u23 Z2807 23),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4152 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1387,Z5481,Z1387,Z1387⟩,⟨(R u43 Z2248 43),(R Z7253 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2990⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R Z4755 u14 14) u78 78),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u23 Z1589 23),(R Z6170 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2482 u128 128),Z7406,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3203⟩,⟨⟨Z1029,(R (R Z5115 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u109 Z1931 109),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,(R Z7570 u88 88),Z2654,Z2654⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1221,(R Z5235 u79 79),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7107 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R Z7764 u28 28),Z2844,Z2844⟩⟩,⟨⟨Z381,(R (R Z4184 u14 14) u78 78),Z381,Z381⟩,⟨Z1411,Z5637,Z1411,Z1411⟩,⟨(R u45 Z2308 45),(R Z7294 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4812,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1652,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2513 113),(R Z7435 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5133 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1985,Z6906,Z1985,Z1985⟩,⟨(R u49 Z2686 49),(R Z7602 u30 30),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R (R (R Z5163 u14 14) u78 78) u100 100),Z1140,Z1140⟩,⟨Z2038,Z6963,Z2038,Z2038⟩,⟨Z2759,(R (R Z7648 u28 28) u88 88),Z2759,Z2759⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1337,(R Z5306 u79 79),Z1337,Z1337⟩,⟨(R u43 Z2211 43),(R Z7180 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7819,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R (R u29 Z1488 29) u30 30),Z5776,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨Z2329,(R (R Z7339 u16 16) u88 88),Z2329,Z2329⟩,(R Z3100 u128 128)⟩,⟨⟨Z936,(R (R (R Z5070 u14 14) u78 78) u79 79),Z936,Z936⟩,⟨(R Z1779 u100 100),Z6762,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2551 113),Z7490,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1157 23),(R (R Z5179 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2058,Z7009,Z2058,Z2058⟩,⟨Z2779,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),Z4048,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1354,Z5407,Z1354,Z1354⟩,⟨(R u107 Z2234 107),Z7219,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2973⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4696,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u23 Z1577 23),Z5856,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7379 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3163⟩,⟨⟨Z999,(R (R Z5089 u14 14) u78 78),Z999,Z999⟩,⟨Z1856,(R Z6809 u30 30),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1209 23),(R Z5203 u79 79),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2083,(R (R Z7056 u16 16) u88 88),Z2083,Z2083⟩,⟨Z2819,(R (R Z7734 u28 28) u30 30),Z2819,Z2819⟩⟩,⟨⟨Z353,(R (R Z4158 u14 14) u78 78),Z353,Z353⟩,⟨Z1392,Z5490,Z1392,Z1392⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7257 u30 30),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2995⟩,⟨⟨(R Z749 u16 16),(R (R Z4760 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,(R Z6250 u16 16),Z1605,Z1605⟩,⟨(R Z2486 u128 128),(R Z7414 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z1036 u88 88),(R (R Z5120 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1955,Z6863,Z1955,Z1955⟩,⟨Z2665,(R Z7578 u28 28),Z2665,Z2665⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3859,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1284,(R Z5248 u79 79),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7111 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z7769 u30 30),Z2856,Z2856⟩⟩,⟨⟨Z388,(R (R Z4220 u79 79) u100 100),Z388,Z388⟩,⟨Z1443,Z5647,Z1443,Z1443⟩,⟨(R u45 Z2312 45),(R Z7303 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z894,(R Z4870 u100 100),Z894,Z894⟩,⟨(R Z1672 u88 88),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2518 113),(R Z7448 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3263⟩,⟨⟨Z1099,(R (R Z5137 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1990,(R Z6919 u16 16),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R (R Z5152 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1995,Z6933,Z1995,Z1995⟩,⟨(R u113 Z2725 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3864,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1305 u93 93),(R Z5257 u79 79),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2177,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2177,Z2177⟩,⟨(R Z2864 u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z400 u88 88),Z4318,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,Z5692,Z1452,Z1452⟩,⟨(R u109 Z2317 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z920,(R (R (R Z5057 u14 14) u78 78) u79 79),Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6714,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7454 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),(R (R Z5168 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2047,(R (R Z6973 u30 30) u88 88),Z2047,Z2047⟩,⟨Z2768,(R (R Z7653 u30 30) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z3978 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1342,Z5351,Z1342,Z1342⟩,⟨(R u43 Z2221 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),Z7833,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4608 u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1560,Z5785,Z1560,Z1560⟩,⟨(R u45 Z2335 45),(R Z7345 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3105⟩,⟨⟨(R Z983 u87 87),(R (R Z5076 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R (R Z7502 u28 28) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1164 23),(R (R Z5184 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2063,(R (R Z7021 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2784,(R Z7693 u28 28),Z2784,Z2784⟩⟩,⟨⟨Z309,(R (R Z4130 u14 14) u78 78),Z309,Z309⟩,⟨Z1359,Z5453,Z1359,Z1359⟩,⟨(R u107 Z2241 107),(R Z7236 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2983⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4720,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1582,Z5864,Z1582,Z1582⟩,⟨(R Z2456 u64 64),(R Z7393 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z1014 u28 28),(R (R Z5095 u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1863,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1863,Z1863⟩,⟨Z2645,(R (R Z7556 u64 64) u128 128),Z2645,Z2645⟩,Z3491⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3813,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1214,(R (R Z5213 u79 79) u100 100),Z1214,Z1214⟩,⟨Z2091,(R Z7085 u28 28),Z2091,Z2091⟩,⟨(R Z2836 u87 87),(R Z7749 u28 28),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z365,(R (R Z4166 u14 14) u78 78),Z365,Z365⟩,⟨Z1399,Z5507,Z1399,Z1399⟩,⟨(R u45 Z2297 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u79 79),(R (R Z4765 u14 14) u78 78),(R (R (R Z826 u76 76) u78 78) u79 79),(R (R (R Z826 u76 76) u78 78) u79 79)⟩,⟨Z1625,Z6372,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R Z7424 u28 28) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1042,(R (R Z5125 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1965,(R (R Z6883 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2676,(R Z7593 u28 28),Z2676,Z2676⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R (R Z5156 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2018,Z6942,Z2018,Z2018⟩,⟨Z2748,(R Z7635 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R (R Z5282 u79 79) u100 100),Z1316,Z1316⟩,⟨Z2199,(R (R Z7162 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2869,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z405 u88 88),Z4364,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1461,Z5701,Z1461,Z1461⟩,⟨(R u109 Z2322 109),(R Z7325 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z926,(R (R (R Z5063 u14 14) u78 78) u79 79),Z926,Z926⟩,⟨Z1731,(R (R Z6730 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7458 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1150 23),(R (R Z5172 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2051,(R (R Z6991 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2772,(R Z7660 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z277,Z4000,Z277,Z277⟩,⟨Z1347,(R Z5384 u100 100),Z1347,Z1347⟩,⟨(R u43 Z2225 43),(R Z7205 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2953,(R (R Z7841 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z512,Z4640,Z512,Z512⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5803 u100 100),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2358 109),(R (R Z7358 u16 16) u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z988 u87 87),(R (R Z5081 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1840,(R Z6783 u28 28),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1202 23),(R (R Z5188 u14 14) u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2067,(R (R Z7035 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2795,(R Z7697 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z330,(R (R Z4142 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1382 u28 28),(R Z5476 u100 100),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2245 43),Z7240,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2987⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6124 u88 88),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7399 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3193⟩,⟨⟨Z1023,(R (R Z5099 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u109 Z1924 109),(R Z6841 u28 28),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,(R Z7567 u88 88),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨Z173,Z3828,Z173,Z173⟩,⟨Z1218,(R Z5218 u79 79),Z1218,Z1218⟩,⟨Z2099,(R Z7098 u30 30),Z2099,Z2099⟩,⟨Z2840,(R Z7759 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4176 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1408,Z5615,Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4793,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6460 u30 30) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7429 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3248⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z5130 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1979,Z6894,Z1979,Z1979⟩,⟨(R Z2680 u100 100),(R Z7599 u30 30),(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R (R (R Z5160 u14 14) u78 78) u100 100),Z1131,Z1131⟩,⟨Z2025,(R Z6959 u88 88),Z2025,Z2025⟩,⟨Z2756,(R (R (R Z7643 u28 28) u30 30) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5300 u79 79),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2204,(R Z7177 u16 16),Z2204,Z2204⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7816 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4556 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1465 u76 76),Z5771,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2326 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3094⟩,⟨⟨Z932,(R (R (R Z5067 u14 14) u78 78) u79 79),Z932,Z932⟩,⟨Z1756,(R Z6748 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1154 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2055,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2055,Z2055⟩,⟨Z2776,(R Z7668 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z294 u78 78),Z4032,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1351,Z5400,Z1351,Z1351⟩,⟨(R u107 Z2229 107),Z7212,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2964,(R (R Z7851 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u43 Z531 43),Z4680,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5839,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z993,(R (R Z5085 u14 14) u78 78),Z993,Z993⟩,⟨Z1849,(R Z6794 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z7525 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1206 23),(R (R Z5192 u14 14) u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2077,Z7050,Z2077,Z2077⟩,⟨Z2815,(R (R Z7711 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R (R Z4154 u14 14) u78 78) u100 100),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1388,Z5483,Z1388,Z1388⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7254 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2991⟩,⟨⟨(R Z746 u16 16),(R (R Z4756 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1590 23),(R Z6172 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2483,(R (R Z7410 u64 64) u128 128),Z2483,Z2483⟩,Z3204⟩,⟨⟨Z1030,(R (R Z5117 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1939,(R Z6848 u30 30),Z1939,Z1939⟩,⟨Z2659,(R Z7574 u88 88),Z2659,Z2659⟩,Z3572⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3848,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1227,(R Z5239 u79 79),Z1227,Z1227⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7108 u28 28) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R (R (R Z7765 u28 28) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z383,(R (R Z4186 u14 14) u78 78),Z383,Z383⟩,⟨Z1412,Z5640,Z1412,Z1412⟩,⟨(R u45 Z2309 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4865,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2514 113),Z7440,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1095,(R (R Z5134 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1987,Z6910,Z1987,Z1987⟩,⟨(R u49 Z2688 49),(R Z7603 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,(R (R (R Z5164 u14 14) u78 78) u100 100),Z1141,Z1141⟩,⟨Z2041,Z6967,Z2041,Z2041⟩,⟨Z2760,(R (R Z7649 u28 28) u88 88),Z2760,Z2760⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1338,(R Z5307 u79 79),Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R Z7181 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7822 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4584,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5777,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z7340 u16 16) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1780 u100 100),(R (R Z6763 u64 64) u128 128),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2552 113),(R Z7491 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1158 23),(R (R Z5180 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2059,Z7012,Z2059,Z2059⟩,⟨Z2780,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4122 u14 14) u78 78) u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1355,Z5409,Z1355,Z1355⟩,⟨(R u107 Z2236 107),(R (R Z7228 u28 28) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2975⟩,⟨⟨(R u12 Z567 12),Z4700,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1578,Z5857,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1001,(R (R Z5090 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1858,(R (R Z6819 u28 28) u88 88),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7531 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1210 23),(R Z5204 u79 79),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2084,(R Z7065 u16 16),Z2084,Z2084⟩,⟨Z2821,(R (R Z7737 u28 28) u30 30),Z2821,Z2821⟩⟩,⟨⟨Z354,(R (R Z4159 u14 14) u78 78),Z354,Z354⟩,⟨Z1394,Z5494,Z1394,Z1394⟩,⟨(R u107 Z2269 107),(R Z7263 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2996⟩,⟨⟨Z750,(R (R Z4761 u14 14) u78 78),Z750,Z750⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z6252 u16 16),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2490 49),Z7415,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z1037 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1956,(R (R Z6868 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2667,(R Z7579 u30 30),Z2667,Z2667⟩,Z3578⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1290,(R Z5251 u79 79),Z1290,Z1290⟩,⟨Z2155,(R Z7114 u88 88),Z2155,Z2155⟩,⟨Z2859,(R Z7771 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z390,Z4266,Z390,Z390⟩,⟨Z1444,Z5671,Z1444,Z1444⟩,⟨(R u109 Z2313 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z904,(R Z4872 u100 100),Z904,Z904⟩,⟨(R (R Z1673 u88 88) u128 128),Z6620,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7449 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3317⟩,⟨⟨Z1101,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1101,Z1101⟩,⟨Z1991,(R (R Z6920 u16 16) u88 88),Z1991,Z1991⟩,⟨(R u113 Z2714 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,(R (R Z5153 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1996,(R Z6934 u88 88),Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1306 u93 93),(R Z5276 u79 79),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2178,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2178,Z2178⟩,⟨(R Z2865 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z402 u88 88),Z4340,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1454,Z5693,Z1454,Z1454⟩,⟨(R u109 Z2319 109),(R (R Z7320 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z921,(R (R (R Z5058 u14 14) u78 78) u79 79),Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7455 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R (R Z5169 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2048,(R Z6974 u88 88),Z2048,Z2048⟩,⟨Z2769,(R (R Z7655 u30 30) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z3980 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1344,(R Z5354 u100 100),Z1344,Z1344⟩,⟨(R u43 Z2222 43),(R Z7192 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z7834,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4612 u100 100),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1563,Z5786,Z1563,Z1563⟩,⟨(R u45 Z2337 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z984 u87 87),(R (R Z5078 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1827 107),Z6779,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1166 23),(R (R Z5185 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2064,(R (R Z7026 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2785,(R Z7694 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4132 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1360,(R Z5473 u100 100),Z1360,Z1360⟩,⟨Z2242,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2242,Z2242⟩,Z2984⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4724,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5865,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R Z2457 u16 16),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z1017,(R (R Z5096 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1890,(R (R Z6838 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2646,(R (R Z7560 u64 64) u128 128),Z2646,Z2646⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,⟨Z1215,(R Z5214 u79 79),Z1215,Z1215⟩,⟨Z2095,Z7091,Z2095,Z2095⟩,⟨(R Z2837 u87 87),(R (R (R Z7753 u28 28) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z366,(R (R Z4168 u14 14) u78 78),Z366,Z366⟩,⟨Z1403,Z5592,Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z7281,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R Z4766 u14 14) u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6416 u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2507 113),(R (R Z7425 u30 30) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5126 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1967,(R Z6885 u16 16),Z1967,Z1967⟩,⟨(R Z2677 u100 100),(R Z7595 u28 28),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R (R Z5157 u14 14) u78 78) u100 100),Z1128,Z1128⟩,⟨Z2020,(R (R Z6945 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2749,(R Z7636 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1317,(R Z5292 u79 79),Z1317,Z1317⟩,⟨Z2201,Z7167,Z2201,Z2201⟩,⟨Z2872,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1462 u76 76),(R Z5758 u100 100),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2323 109),(R Z7327 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3082⟩,⟨⟨Z927,(R (R (R (R Z5064 u14 14) u78 78) u79 79) u100 100),Z927,Z927⟩,⟨Z1742,(R Z6732 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7459 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1151 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2052,(R (R Z6992 u28 28) u30 30),Z2052,Z2052⟩,⟨Z2773,(R Z7664 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨Z1348,(R Z5385 u100 100),Z1348,Z1348⟩,⟨(R u107 Z2226 107),Z7208,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,(R (R Z7842 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4644,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5804 u100 100),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2360 109),(R (R Z7360 u16 16) u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z989,(R (R Z5082 u14 14) u78 78),Z989,Z989⟩,⟨Z1841,(R Z6784 u30 30),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z7512 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1203 23),(R (R Z5189 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2068,(R (R Z7036 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u23 Z2796 23),(R Z7702 u30 30),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4144 u14 14) u78 78),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R Z1383 u28 28),(R Z5477 u100 100),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7247 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2988⟩,⟨⟨(R u45 Z633 45),(R (R Z4752 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6140,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨Z2476,(R Z7401 u28 28),Z2476,Z2476⟩,Z3201⟩,⟨⟨Z1024,(R (R Z5100 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u109 Z1925 109),(R Z6843 u28 28),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R (R Z7568 u28 28) u88 88),Z2651,Z2651⟩,Z3547⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨Z1219,(R Z5219 u79 79),Z1219,Z1219⟩,⟨(R Z2100 u100 100),Z7100,(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨Z2841,(R Z7761 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4180 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1409,(R Z5620 u100 100),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6464 u88 88),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3252⟩,⟨⟨(R Z1091 u87 87),(R (R Z5131 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1981,Z6898,Z1981,Z1981⟩,⟨Z2681,(R Z7600 u30 30),Z2681,Z2681⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,(R (R (R Z5161 u14 14) u78 78) u100 100),Z1138,Z1138⟩,⟨Z2028,(R Z6961 u28 28),Z2028,Z2028⟩,⟨Z2757,(R (R Z7644 u28 28) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1334,(R Z5302 u79 79),Z1334,Z1334⟩,⟨Z2205,(R (R Z7178 u16 16) u28 28),Z2205,Z2205⟩,⟨(R Z2889 u88 88),(R (R Z7817 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4560,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5772,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2327 109),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3098⟩,⟨⟨Z933,(R (R (R Z5068 u14 14) u78 78) u79 79),Z933,Z933⟩,⟨Z1774,(R Z6754 u28 28),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1155 23),(R (R Z5177 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2056,(R Z7005 u30 30),Z2056,Z2056⟩,⟨Z2777,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),Z4036,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1352,Z5403,Z1352,Z1352⟩,⟨(R u107 Z2230 107),(R (R Z7214 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2965⟩,⟨⟨(R u107 Z554 107),Z4684,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1575 29),Z5842,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z995,(R (R Z5086 u14 14) u78 78),Z995,Z995⟩,⟨Z1850,(R Z6796 u28 28),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z7526 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1207 23),(R Z5195 u79 79),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2078,(R Z7054 u16 16),Z2078,Z2078⟩,⟨Z2816,(R (R Z7729 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R (R Z4156 u14 14) u78 78) u100 100),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨(R u43 Z2250 43),(R Z7255 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2993⟩,⟨⟨(R Z747 u16 16),(R (R Z4758 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1591,(R Z6234 u16 16),Z1591,Z1591⟩,⟨(R Z2484 u128 128),(R Z7411 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1031,(R (R (R Z5118 u14 14) u78 78) u100 100),Z1031,Z1031⟩,⟨Z1943,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1943,Z1943⟩,⟨Z2661,(R Z7576 u88 88),Z2661,Z2661⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3854,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1254,(R Z5240 u79 79),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7109 u30 30) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R (R (R Z7767 u28 28) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z384,(R (R Z4188 u14 14) u78 78),Z384,Z384⟩,⟨Z1440,Z5642,Z1440,Z1440⟩,⟨(R u45 Z2310 45),(R (R Z7297 u16 16) u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4866,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1657,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2515 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1096,(R (R Z5135 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1988,(R (R Z6916 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u113 Z2708 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R (R Z5165 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,Z6969,Z2043,Z2043⟩,⟨Z2762,(R (R Z7650 u28 28) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z268 u14 14),Z3884,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1339,Z5324,Z1339,Z1339⟩,⟨(R u43 Z2213 43),(R Z7183 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4592 u100 100),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5782,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3102⟩,⟨⟨Z970,(R (R (R Z5072 u14 14) u78 78) u79 79),Z970,Z970⟩,⟨(R Z1781 u100 100),(R Z6766 u16 16),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2553 113),(R Z7492 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1159 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2060,(R (R Z7015 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2781,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4124 u14 14) u78 78) u79 79),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1356,Z5411,Z1356,Z1356⟩,⟨(R u107 Z2238 107),(R Z7230 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2976⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4704,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1579,Z5860,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7383 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z1002,(R (R Z5092 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1859,(R (R Z6820 u30 30) u88 88),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z7532 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1211 23),(R Z5205 u79 79),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2085,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2085,Z2085⟩,⟨Z2827,(R (R Z7739 u28 28) u30 30),Z2827,Z2827⟩⟩,⟨⟨Z356,(R (R Z4160 u14 14) u78 78),Z356,Z356⟩,⟨Z1395,Z5496,Z1395,Z1395⟩,⟨(R u107 Z2271 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2997⟩,⟨⟨Z823,(R (R Z4762 u14 14) u78 78),Z823,Z823⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z6264 u16 16),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u49 Z2491 49),Z7419,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1959,(R (R Z6873 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2669,Z7580,Z2669,Z2669⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1301 u93 93),(R Z5252 u79 79),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2173,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2173,Z2173⟩,⟨(R Z2861 u64 64),(R Z7772 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z392,Z4268,Z392,Z392⟩,⟨Z1446,Z5687,Z1446,Z1446⟩,⟨(R u109 Z2314 109),(R Z7307 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩,⟨⟨Z906,(R Z4874 u100 100),Z906,Z906⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z6626 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2520 113),(R Z7451 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3325⟩,⟨⟨Z1102,(R (R Z5149 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1992,(R Z6925 u16 16),Z1992,Z1992⟩,⟨(R u113 Z2718 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5154 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2006,(R Z6937 u30 30),Z2006,Z2006⟩,⟨Z2731,(R (R Z7633 u28 28) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R (R Z5279 u79 79) u100 100),Z1307,Z1307⟩,⟨Z2179,(R (R Z7151 u64 64) u128 128),Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z403 u88 88),Z4356,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1457,Z5695,Z1457,Z1457⟩,⟨(R u109 Z2320 109),(R (R Z7322 u16 16) u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3076 u28 28)⟩,⟨⟨Z922,(R (R (R Z5060 u14 14) u78 78) u79 79),Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6723,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7456 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R (R Z5170 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2049,(R Z6978 u88 88),Z2049,Z2049⟩,⟨Z2770,(R (R Z7656 u30 30) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z273 u14 14),(R Z3984 u79 79),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1345,(R Z5382 u100 100),Z1345,Z1345⟩,⟨(R u43 Z2223 43),(R Z7193 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R (R Z7836 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),(R Z4616 u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5787,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2356 109),(R (R Z7356 u16 16) u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5079 u14 14) u78 78) u100 100),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1828 107),Z6780,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z7504 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1167 23),(R (R Z5186 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2065,(R (R Z7030 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2786,(R Z7695 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4138 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1371,(R Z5474 u100 100),Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R Z7238 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2985⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4728,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1584 29),(R Z5993 u30 30),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3189⟩,⟨⟨Z1018,(R (R Z5097 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u45 Z1892 45),(R (R Z6839 u28 28) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z7561,Z2647,Z2647⟩,Z3496⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3817,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1216,(R Z5215 u79 79),Z1216,Z1216⟩,⟨(R Z2096 u100 100),(R (R Z7094 u64 64) u128 128),(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨(R Z2838 u87 87),(R Z7754 u28 28),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z369,(R (R Z4170 u14 14) u78 78),Z369,Z369⟩,⟨Z1404,Z5611,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z7284,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z828 u76 76) u79 79),(R (R Z4767 u14 14) u78 78),(R (R Z828 u76 76) u79 79),(R (R Z828 u76 76) u79 79)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6440,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7426 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u29 Z1050 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1972,Z6887,Z1972,Z1972⟩,⟨(R Z2678 u100 100),(R (R (R Z7596 u28 28) u64 64) u128 128),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R (R (R Z5158 u14 14) u78 78) u100 100),Z1129,Z1129⟩,⟨Z2021,Z6956,Z2021,Z2021⟩,⟨Z2750,(R Z7639 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R Z5298 u79 79),Z1327,Z1327⟩,⟨Z2202,(R Z7175 u16 16),Z2202,Z2202⟩,⟨Z2878,(R (R Z7811 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z423 1),Z4460,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1463 u76 76),(R Z5759 u100 100),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2324 109),(R Z7328 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3092⟩,⟨⟨Z930,(R (R (R Z5065 u14 14) u78 78) u79 79),Z930,Z930⟩,⟨Z1754,(R Z6738 u28 28),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1152 23),(R (R Z5174 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2053,(R Z6996 u28 28),Z2053,Z2053⟩,⟨Z2774,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z289,(R Z4016 u100 100),Z289,Z289⟩,⟨Z1349,(R Z5389 u100 100),Z1349,Z1349⟩,⟨(R u107 Z2227 107),Z7210,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2959,(R (R Z7845 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4656,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1572,(R Z5806 u100 100),Z1572,Z1572⟩,⟨(R u109 Z2361 109),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z990,(R (R Z5083 u14 14) u78 78),Z990,Z990⟩,⟨Z1844,Z6788,Z1844,Z1844⟩,⟨(R u113 Z2603 113),(R Z7513 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1204 23),(R (R Z5190 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2069,(R Z7037 u16 16),Z2069,Z2069⟩,⟨(R u23 Z2797 23),(R Z7703 u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4150 u14 14) u78 78),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R Z1385 u28 28),(R Z5478 u100 100),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2247 43),(R (R Z7248 u28 28) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2989⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4753 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1588 29),Z6160,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2479,(R Z7402 u30 30),Z2479,Z2479⟩,Z3202⟩,⟨⟨Z1025,(R (R Z5101 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u109 Z1930 109),(R Z6846 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,(R (R Z7569 u30 30) u88 88),Z2653,Z2653⟩,Z3550⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1220,(R Z5221 u79 79),Z1220,Z1220⟩,⟨(R Z2101 u100 100),(R (R Z7106 u64 64) u128 128),(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨Z2843,(R (R (R Z7762 u28 28) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z380,(R (R Z4182 u14 14) u78 78),Z380,Z380⟩,⟨Z1410,Z5631,Z1410,Z1410⟩,⟨(R u45 Z2307 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4806,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6484 u88 88),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7434 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3255⟩,⟨⟨(R Z1093 u93 93),(R (R Z5132 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1982,(R Z6901 u16 16),Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R Z7601 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R (R (R Z5162 u14 14) u78 78) u100 100),Z1139,Z1139⟩,⟨Z2032,(R Z6962 u30 30),Z2032,Z2032⟩,⟨Z2758,(R (R Z7647 u28 28) u88 88),Z2758,Z2758⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1336,(R Z5303 u79 79),Z1336,Z1336⟩,⟨Z2206,(R (R Z7179 u16 16) u30 30),Z2206,Z2206⟩,⟨(R (R Z2890 u88 88) u128 128),Z7818,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨(R (R u29 Z1487 29) u30 30),Z5773,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2328 109),(R (R Z7337 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z934,(R (R (R Z5069 u14 14) u78 78) u79 79),Z934,Z934⟩,⟨(R Z1778 u100 100),Z6759,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2550 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1156 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2057,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2057,Z2057⟩,⟨Z2778,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z296,Z4044,Z296,Z296⟩,⟨Z1353,Z5405,Z1353,Z1353⟩,⟨(R u107 Z2233 107),(R Z7217 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2971⟩,⟨⟨(R u107 Z558 107),Z4688,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1576 29),Z5854,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7377 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3158⟩,⟨⟨Z996,(R (R Z5087 u14 14) u78 78),Z996,Z996⟩,⟨Z1853,Z6801,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z7529 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1208 23),(R (R Z5199 u79 79) u100 100),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2079,(R Z7055 u16 16),Z2079,Z2079⟩,⟨Z2818,(R (R Z7732 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4157 u14 14) u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1391,Z5489,Z1391,Z1391⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2994⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4759 u14 14) u78 78) u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1592 23),(R Z6236 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2485 u128 128),Z7412,(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1035,(R (R Z5119 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1946,(R (R Z6862 u64 64) u128 128),Z1946,Z1946⟩,⟨Z2663,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2663,Z2663⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3858,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u29 Z1255 29),(R Z5241 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7110 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R (R Z7768 u28 28) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z386,(R Z4194 u79 79),Z386,Z386⟩,⟨Z1441,Z5644,Z1441,Z1441⟩,⟨(R u45 Z2311 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z883,Z4867,Z883,Z883⟩,⟨Z1663,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2516 113),(R (R Z7444 u28 28) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1098,(R (R Z5136 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1989,(R Z6917 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2712 113),Z7608,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),(R (R Z5166 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,(R (R Z6970 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2763,(R (R (R (R Z7651 u28 28) u64 64) u88 88) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z269 u14 14),Z3885,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1340,Z5347,Z1340,Z1340⟩,⟨(R u43 Z2214 43),(R Z7184 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z505,(R Z4600 u100 100),Z505,Z505⟩,⟨Z1556,Z5783,Z1556,Z1556⟩,⟨(R u45 Z2332 45),(R (R Z7343 u16 16) u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z971,(R (R Z5073 u14 14) u78 78),Z971,Z971⟩,⟨Z1782,(R (R Z6767 u16 16) u88 88),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1160 23),(R (R Z5182 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2061,Z7016,Z2061,Z2061⟩,⟨Z2782,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z300,(R (R Z4126 u14 14) u78 78),Z300,Z300⟩,⟨Z1357,Z5416,Z1357,Z1357⟩,⟨(R u107 Z2239 107),(R Z7231 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2978⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4712,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u23 Z1580 23),Z5861,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1005,(R (R (R Z5093 u14 14) u78 78) u100 100),Z1005,Z1005⟩,⟨Z1861,(R Z6821 u88 88),Z1861,Z1861⟩,⟨Z2626,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2626,Z2626⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1212,(R Z5209 u79 79),Z1212,Z1212⟩,⟨Z2089,Z7069,Z2089,Z2089⟩,⟨Z2830,(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z359,(R (R Z4162 u14 14) u78 78),Z359,Z359⟩,⟨Z1397,Z5503,Z1397,Z1397⟩,⟨(R u107 Z2274 107),Z7272,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2998⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u79 79),(R (R Z4763 u14 14) u78 78),(R (R (R Z824 u76 76) u78 78) u79 79),(R (R (R Z824 u76 76) u78 78) u79 79)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z6316 u30 30),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2495 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3211⟩,⟨⟨(R Z1040 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1962,(R (R Z6877 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2672,Z7584,Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3862,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1302 u93 93),(R Z5253 u79 79),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,(R Z7119 u30 30),Z2175,Z2175⟩,⟨(R Z2862 u64 64),(R Z7774 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z394,(R Z4280 u100 100),Z394,Z394⟩,⟨Z1448,Z5688,Z1448,Z1448⟩,⟨(R u109 Z2315 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3054⟩,⟨⟨Z907,Z4881,Z907,Z907⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3326⟩,⟨⟨Z1105,(R (R Z5150 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1993,(R Z6928 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34990 ok34990)
