import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s16054 : Store4 := (N (N (N (N (N (L 3589 13490529536014 3589 3589) (lf 25683650215) (lf 64346853) (lf 213313)) (L 20717067 25953925296 12815647716463716 211313) (L 30249665183 6020685853485732934 16808995381 27696077876) (L 62218923 63003 17419644025020 33875359816)) (N (N (L 18106885 43597862 18106885 18106885) (lf 14970409) (lf 60657319) (lf 212301)) (L 18702447680520 15833181032070 17075330639 213919) (L 20217226874374 21274185 33354359 27699223616) (L 16241463478412 32817757 198925 8459669873934412)) (N (N (L 43848327 43020324 43848327 43848327) (lf 66421437) (lf 33481411241) (lf 218455)) (L 41758355 31329723081 15195757137 25811255326) (L 14105727527 30253882057 16271069753 33876408396) (L 14445107 24202299619408 218399 62498414)) (N (N (L 71179 51476548 71179 71179) (lf 34275683999) (lf 62773995) (lf 202083)) (L 41760395 14651005453 32409244337 34135407656) (L 31317118629 60951 33355379 8459663699918878) (L 32932981397 124645 208171 23657996296))) (N (N (N (L 69253 49355790 69253 69253) (lf 16930540709030) (lf 60132005) (lf 220481)) (L 27690344074 100933 63298283 219505) (L 30115185310 6020685853350202382 34022484723 33870116916) (L 62215821 128733 13449173914926142 33340059726)) (N (N (L 51712645 27959271480 51712645 51712645) (lf 16257413685) (lf 16270021161) (lf 215375)) (L 47003283 10890807817 34288819947 221565) (L 24471752326 21273161 33353319 34141699136) (L 90673 59095757 215313 55384076)) (N (N (L 43855495 43544614 43855495 43855495) (lf 17071671) (lf 33481396905) (lf 217435)) (L 48049799 7614145052117128 15195230801 30106239006) (L 7663276581 16520780028104 25854794059832 33876932686) (L 32528492723 47270116432 202021 21510516744)) (N (N (L 11286027 62486638 11286027 11286027) (lf 98881) (lf 65920747) (lf 202089)) (L 10069198377858070 5984586550283113484 32408707761 102472) (L 23800924809 126681 66451179 7191378370007080) (L 16791892478100 32542149860 197939 25537051656))) (N (N (N (L 75399 6908251439390740 75399 75399) (lf 8668436843023510) (lf 29150759) (lf 206149)) (L 21241357 15695473642116 34020383437 214393) (L 20079519484420 7825252091006094 34022484661 27428165686) (L 49635981 108187 17557085600958 34157427836)) (N (N (L 51726981 49889342 51726981 51726981) (lf 31752761) (lf 6489131342348980264) (lf 214357)) (L 27157 11545981419554824 34288293583 215423) (L 30917873286 25469513 65400551 32264740936) (L 29655601 48719 214297 55397414)) (N (N (L 37385 49373232 37385 37385) (lf 17062723103) (lf 8742248285573288) (lf 213345)) (L 37586741256 20748875 6633282059200667696 34132786206) (L 14107824677 124627 33484826856 33881651296) (L 7664330261 15491736383648 200999 6203737748031496)) (N (N (L 53287563 31729965136 53287563 53287563) (lf 42966744120) (lf 61707947) (lf 199021)) (L 21650814607 31864494733 16593398636720 122992) (L 12117354301576 8670640303869078 13378667733375068 26891292726) (L 7664848407 30726757 214327 27952979976))) (N (N (N (L 9703941 38826004 9703941 9703941) (lf 16255315509) (lf 61197991) (lf 213321)) (L 12851721 20746823 66443981 199555) (L 15692244011652 10892384841 17350658483380 33870641206) (L 62225061 8811378329097370 203659 7262026287585352)) (N (N (L 10235399 8174203796737060 10235399 10235399) (lf 21594306536490) (lf 33481412297) (lf 210263)) (L 77335 31325523593 17487022116046 22590017566) (L 5513169417 30253883085 66973367 27702369356) (L 63275697 114383 210207 96351)) (N (N (L 13766479907972 96312 13766479907972 13766479907972) (lf 17062194719) (lf 28628523) (lf 220075)) (L 37595654152 61709003 32409246441 25813876776) (L 14105727497 45658179604 33484296408 34154282096) (L 24340417173 54887 197931 8174200038640648)) (N (L 18427023725572 25954187937 16806894181 209261) (L 7824008820896918 8318658068976780 16808995443 24474840116) (L 40024692234 47691 34019326653 27699223616) (L 5588619561984091158 62247653 212283 49354764)))) (N (N (N (N (L 5637 16239308625934 5637 5637) (lf 25683650199) (lf 62245573) (lf 215361)) (L 20725263 25953925280 12814822679300172 213361) (L 50414238 6020121941324106766 31779429 30112006196) (L 49632933 12182189159519258 17418838718652 34143796296)) (N (N (L 37032581 46219312 37032581 37032581) (lf 16255315497) (lf 119401) (lf 216397)) (L 13380115 102985 6597710796861000782 215421) (L 10351222039006726 25469519 31780407 32262643776) (L 16243075667084 47693 203021 8882984538136672)) (N (N (L 52236935 49367076 52236935 52236935) (lf 66419381) (lf 33483510473) (lf 221527)) (L 48049811 31327621769 15195757105 26885001246) (L 7661178377 32405562061 25854794590312 34144844876) (L 10774259140945426 24202299619408 220447 19899885576)) (N (N (L 3938827 54622288 3938827 3938827) (lf 17480567057566) (lf 65919723) (lf 207203)) (L 21247108234 14649952781 32409232049 92212) (L 23800925833 23517923413014 65147 24471694376) (L 12943601780884 120551 201009 13487288905736))) (N (N (N (L 71301 25538624526 71301 71301) (lf 16930540709014) (lf 118375) (lf 222127)) (L 27690344070 20222533 62248653 203659) (L 58818721 32132931215 33484564149 34138553396) (L 49636005 113307 13449173378055230 33348972656)) (N (N (L 39131781 31180509240 39131781 39131781) (lf 14969385) (lf 15194165801) (lf 216399)) (L 76309 14112033289 34288819943 210303) (L 30917873831 25469517 33353271 27432884296) (L 17064489 66437853 220433 55385102)) (N (N (L 52252295 49368102 52252295 52252295) (lf 17071647) (lf 8742248285587656) (lf 218459)) (L 14954005 8177095005538440 15195230769 32253730846) (L 6587435529 16522794081484 33485089513 34145369166) (L 32527967890 30255981217 207141 16239307053064)) (N (N (L 19682827 64059508 19682827 19682827) (lf 8740696625) (lf 62772939) (lf 207209)) (L 10069198377858062 31864494789 32407659185 104524) (L 31319216805 111255 66975475 8458290652551208) (L 16792832788628 28627557 212277 7331836686534664))) (N (N (N (L 75403 23661142036 75403 75403) (lf 8739122741) (lf 27037223) (lf 209221)) (L 12852745 30654171780 66446061 215971) (L 47534757 8389164252632206 33484556981 27696602166) (L 62225073 128715 17556546632894 6767930561817652)) (N (N (L 69127 51462212 69127 69127) (lf 31748649) (lf 6489413298765205544) (lf 217429)) (L 39134340 11547631627308040 17487022118118 217471) (L 86569 29663817 65400503 33338486856) (L 20905770115624 65119 217369 55402544)) (N (N (L 19157513 25547537456 19157513 19157513) (lf 16543263) (lf 8742248285049000) (lf 215393)) (L 37595655188 20223499 12955629021863984 86056) (L 14103628297 108179 33484826840 34150087776) (L 15718443571 15491736379552 202023 8174062599686152)) (N (N (L 44899979 32803711056 44899979 44899979) (lf 42966744112) (lf 121453) (lf 200045)) (L 25677872791 31863442061 16593130201264 127096) (L 15966585310372 59093705 26130210416732 32260022326) (L 15986880039 28625477 219447 32784836616))) (N (N (N (L 18092549 49358868 18092549 18092549) (lf 8739122729) (lf 62770887) (lf 214345)) (L 21240329 11477125175479814 8882986311862476 201607) (L 85543 15187877453 17350255036596 34139077686) (L 62212749 113245 206083 8458294947518536)) (N (N (L 18632199 22323153956 18632199 18632199) (lf 21594306536474) (lf 33481412265) (lf 213335)) (L 15895 31327621829 17486886587598 80926) (L 14103629349 32401366733 64868023 30118297676) (L 32397157033 130783 213279 114364)) (N (N (L 13766479907972 49839160 13766479907972 13766479907972) (lf 25954184863) (lf 29152811) (lf 221537)) (L 15899 105037 32409246417 27424495656) (L 14107824649 45664483348 128635 33887942776) (L 32930883237 24342023425124 199979 22315813896)) (N (L 53811845 25954181793 15195228749 197999) (L 7824008820896910 8318658068973708 31779443 25817022516) (L 61429386 47643 17419646130396 27432884296) (L 5588619149531696150 64344805 219451 25538100236)))) (N (N (N (N (L 5639 42015758 5639 5639) (lf 33201942195) (lf 64342725) (lf 217409)) (L 21243958406 25953919136 12815647313021004 216433) (L 58802846 6020685853485732878 31779381 32259498036) (L 44911245 113363 13449173917031518 33876408396)) (N (N (L 39129733 23932727346 39129733 39129733) (lf 31748663) (lf 16270021223) (lf 218445)) (L 40708755 14112034373 12886153900119142 217469) (L 24606232199 29663823 33353331 33336389696) (L 16243074091148 64093 206093 8953353282838624)) (N (N (L 43851399 8174891259944998 43851399 43851399) (lf 33873296052) (lf 33483510441) (lf 212315)) (L 41758343 31329718921 15195755089 27421874206) (L 14107824679 32405562057 25854794590264 32266313806) (L 24609384083 47270116444 198949 11428943645704)) (N (N (L 11278859 60913768 11278859 11278859) (lf 34141732510) (lf 62248651) (lf 199017)) (L 81439 5984586550283113540 32408720081 93238) (L 31319216807 111315 66976507 26887622696) (L 16792832795812 124647 203057 35680264))) (N (N (N (L 75397 32786409486 75397 75397) (lf 16929599868054) (lf 29151847) (lf 198981)) (L 3938825 11406618723912196 32408718029 211321) (L 84517 32132402831 34021435061 25817546806) (L 46484109 128735 6885977045520137278 33885845616)) (N (N (L 43326085 81976 43326085 43326085) (lf 31748661) (lf 6489413298765219912) (lf 221519)) (L 10771 14114132489 32409243343 211867) (L 30914203270 29663821 65400563 27701320776) (L 15183667753 66435789 211225 55394360)) (N (N (L 70153 49370154 70153 70153) (lf 33325631) (lf 8742248285587624) (lf 207763)) (L 14953993 8177645701663880 15195218481 33327476766) (L 14105727525 16522794081480 33484559065 32271032416) (L 32528492178 15491736383696 208165 42012680)) (N (N (L 37558923 27967135806 37558923 37558923) (lf 21998972989488) (lf 62772907) (lf 209257)) (L 10069198377856014 28105345677 16593399697584 105550) (L 31317117577 126663 66975467 26890768436) (L 7664854567 27576901 210231 8316999112361992))) (N (N (N (L 19632032900 14313536385044 19632032900 19632032900) (lf 7664855593) (lf 62771943) (lf 206151)) (L 21241353 30655220356 63298253 217465) (L 47532677 8389164117101710 34021427893 30112530486) (L 62218893 104091 8989227831901374 8950049110786102)) (N (N (L 10228231 61948012 10228231 10228231) (lf 13391387) (lf 6489413298764681256) (lf 218453)) (L 47262354 11547631627307016 16524813913294 219519) (L 6587436581 29672017 64874167 33875359816) (L 50684585 48671 218393 108088)) (N (N (L 22584560772 8317004481071152 22584560772 22584560772) (lf 33324599) (lf 120427) (lf 217441)) (L 19248975456264 28089931 12955629020815408 24203257896) (L 7663276553 30706197 17144231350488 33348972656) (L 10844765592773668 15491735330976 207143 22047377416)) (N (L 53302923 21998972989488 16806894187 203117) (L 25677872783 8318658068976836 64349875 129148) (L 15966585310344 65389273 26130210412636 33870641206) (L 5586648824694721558 28625445 220471 11014211902476))) (N (N (N (L 9705989 32787982356 9705989 9705989) (lf 17068599) (lf 62770855) (lf 216393)) (L 21258765 54366919 122479 211325) (L 20210784423430 21274189 17350658476212 26893914176) (L 12942928595084 49757 209815 8458432386473032)) (N (N (L 37556871 8174890991509540 37556871 37556871) (lf 50690741) (lf 33483510501) (lf 214359)) (L 28183 28104297097 123505 24200636446) (L 7663276583 30253883081 127609 32265789516) (L 32262677160 114335 215327 55412804)) (N (N (L 26887656070 60870712 26887656070 26887656070) (lf 34276212407) (lf 28087851) (lf 197987)) (L 13835 14651005509 32409246385 32256352296) (L 23800925861 60999 33356411 34156379256) (L 32930883221 118501 203051 8174887233413128)) (N (L 27417449604 25953657505 16806894157 203119) (L 7824008820894862 106063 32828019 26890768436) (L 46487205 63051 17419646130364 32264740936) (L 5588619561984085014 61196997 209815 11703823127566)))) (N (N (N (N (L 17732043541508 37253134 17732043541508 17732043541508) (lf 13081309170838) (lf 64342693) (lf 219457)) (L 27686409350 25953394848 32408721101 218023) (L 30115185310 6020685853485730830 32827957 33333243956) (L 62215845 113355 13449173917023294 34144844876)) (N (N (L 43324037 46743602 43324037 43324037) (lf 17068597) (lf 16270021193) (lf 210255)) (L 47000211 14114132549 12885191691914318 219517) (L 31052354215 15187876425 31254071 33873262656) (L 16243075664012 32815693 211217 55382024)) (N (N (L 52240007 23665860646 52240007 52240007) (lf 97855) (lf 32407655081) (lf 215387)) (L 48053911 8177645701663940 15195755057 27690310686) (L 14103629321 15421268400328 25854794584120 33340059726) (L 32662973107 24202299619408 199973 12253577372680)) (N (N (L 11279883 61962348 11279883 11279883) (lf 34141465758) (lf 62248619) (lf 201065)) (L 10069194215795726 5984022775292528652 32408720049 98368) (L 31317118601 111303 66451187 27424495656) (L 16792832795796 124651 208177 49352712))) (N (N (N (L 71303 42018836 71303 71303) (lf 16930540702870) (lf 27577895) (lf 202053)) (L 12852749 30655221957 63298277 213369) (L 20079522631717 8389164252632262 34022484709 26891292726) (L 62218917 128723 17557085609182 33887942776)) (N (N (L 51714693 96416 51714693 51714693) (lf 17068585) (lf 6489413298765219880) (lf 212309)) (L 10757 11547631627308100 34288819919 213375) (L 15829951401606 15192072777 66974455 30117249096) (L 29647401 49759 213273 55396388)) (N (N (L 21001 46166064 21001 21001) (lf 17062723127) (lf 8460291869348008) (lf 211297)) (L 14952969 8177645701662856 12955629021876272 33864349726) (L 7661177353 16522794080456 17144231350488 33344778336) (L 92725 7931769028452512 197927 5851894024521736)) (N (N (L 44898955 31726819396 44898955 44898955) (lf 21998972989488) (lf 65918635) (lf 216427)) (L 5155429569463331854 29717011085 16593399685296 114784) (L 31319216777 126615 17488635880682 25817546806) (L 8470687271 27576869 213303 26342361096))) (N (N (N (L 3412485 16787446984724 3412485 3412485) (lf 14970421) (lf 64869095) (lf 211273)) (L 21258767 101959 62245581 219513) (L 60123813 107089 17350658483428 33333768246) (L 49629837 128667 199555 8954172279420982)) (N (N (L 10231303 6203878945082404 10231303 10231303) (lf 21586250322970) (lf 33483510503) (lf 221525)) (L 47262340 31327621831 17487022118094 221567) (L 7661178405 28105874121 66973415 34143796296) (L 63267497 115423 220441 108220)) (N (N (L 26879528068 8317004749506610 26879528068 26879528068) (lf 33324575) (lf 29153899) (lf 218465)) (L 37595655176 54368971 12955628752379952 24471694376) (L 14107828777 45664483396 33484820696 33885845616) (L 32932981427 52837 208167 6203875186985992)) (N (L 72205 42966741040 15195231821 207213) (L 7821947101064334 8317833031813260 125557 130174) (L 15966585309320 65385161 34023004861 34139077686) (L 5588619561984091174 26511909 210235 21511565324))) (N (N (N (L 18094597 43073572 18094597 18094597) (lf 16257413687) (lf 64868007) (lf 221513)) (L 21258761 60658375 15195756111 212349) (L 20217230544935 15187877449 126583 27430787136) (L 16243075667108 25475661 222127 8458432923343948)) (N (N (L 39654023 23665336356 39654023 39654023) (lf 34007775925) (lf 33481411273) (lf 217431)) (L 14433815 31325522569 15195757161 24469072926) (L 6587436553 32405562063 16271594041 33339535436) (L 91699 115297 217375 61974124)) (N (N (L 26887656068 49903678 26887656068 26887656068) (lf 34276212383) (lf 6525512327493358634) (lf 200035)) (L 41760403 10891856397 32409244369 33866971176) (L 22726658697 36375 64123 34157427836) (L 32932981413 120549 207147 8315624722817032)) (N (L 73231 13288409751712 6561611630829422668 209263) (L 7824008685366414 14919441935 32830069 27427641396) (L 46487181 38427 17419646122172 33338486856) (L 5588619561848556566 61196965 211265 21512089614)))))
set_option maxRecDepth 524288 in
private def p16054 : Prog := (q (q (q (packedGroup 6 0x1dd8b292c7c7762c741fb1de81f907bc77a07b41f31de81f107dc77a07d4b231dd8b212c9c7762c9479f1b9879d4becaca49d52f712e92693e2c6e63e241ff1de81fd14fc53e1b850e323e90e14bcc1ce1bf860541ac8fa41a478305e875e06b92021e052ef16b85f12cfcb3e32d52eb3468a89462c04602a4a6f29b91894b9caca45952e31dc853a1b852df2fc8b754b6c5721b8479f1db87521a0879d4b5c35e26a4c1f2418ba72e98c1d312ccb2312520f3058d4d469c76e48345cf14c85ce15891a631052d31ff889d4b3ca5e2a98aae28591811e2c75e1e252cb2af918546cc17646c52c706b91622a352c33478a854afca9e2bd884623989a14aec76a05d81d12b4cb6206b4acf2b48ace1f44c373498c354add20206c51e34a081ad28ac75648f4a1b2868a2a47852631d98ac64984d5735687663558b0d4acc76e45e52af45d8a8d4aaca662888aa54a9cac61d984aa2958b0d4a8ca662ab529f111929b2918a8d459c77a13091654a5cc4e30b52934a184ed4a3c76e08187a1497c76a497443714c85650d6c4360d684e92cdca5e2a9400f0038c9a2cd50f302781ad31ac76a12c90f1305ccb231a4b573058b55313cd5a313528b26a91d2340528706992832d88c05342cd0e342475b1d689222bd527f298886e2a7527b1d68af549dc7762978b2146ccabe290927134fca8a104c41234f51731258176138917246c527312b91131d99111495d2562a251c71d991c549bc84e15952271d787422ae9225104cd42347440f10386de10452174858a85444d112074526b29c92371dd9235499c84e26a5263290849a471525f074925b45c84e945bd16e13952572198d1d494c1b649451871d7874246152530fc924f11d8bde2fccd422fc4bdb3568bd9492cd1e2a24d1b4748d1931ccd5a31c86c5491c37e0fc52431c091c948fc76e1a286e61e64c133058c1148ecd66315cd0e31552372b28b2148cc0a206b522f291843243f522b1d78a462b184aa489cb0e4758789488c492138521f2138a8d486c65e1e052171ae8565484ca662a9520f1d486861e6520b1af81a1481c0a20684b873058b852f8cd262f852033298b633498b6147fca6229687d1470c49e47091cd45bd16e35544df2ff84dd47ec77612f81f21cb8b2147dc61625a51f32b68ad61f4478f1d0875e2ff8c9e34e84e61e3899a2ba4caf32c8cad02fc17646c40bb02e801202f518321e91812acc82a1fc8ab147bc8462ab51eb2858a261f451e72af8ae5478c95225587d1477c42e0fc4b731d98b71465c77a12d818e07c4b731e28c9e3568b723559195448c7664484beb3058be9476c6ee2218aad475cc9e474cd5a35551cf1d98a561278b0d472c76629584b22c351c72c391c33558d5a46fcbfe13851231d0912245a51bb06d8abe1da817e0e084a611d8bf23508b76074518f1db918d46dcd4234f51b31da849606d81d146bcc6a32c8d4e2b951ab15a8c5f31791a73508c31318cd2631851a334f8d42357519f1ad81a6466cc5e3508b5d465c1d21b08b0d464cc5e3508b75463c6ea45e518b20a8b1d461cae6448c78a4488d3d460ca5e1dd886e1f48ada2548b1d45fca1228787d12e0ccb22e0517b1d587a145dccae32c8d2d45ccb7245bcd5a2ff516b2ae8ae5210c042088483f210883e1b8516729c8b21458cd2e2daccb22da515f1bb86e1456c8b6454515720c82ca2ce4c3b1b386d230e43bb05383ba44e515303382f12aac6ee2248aa9450c5f62e24c233268c21345c8362e2490325f890133cc0ca03c490322b89012acc9b22274aa32a886d22ac4cd33458cd12f4cbba1868f392e9cd1633a4b6f34c8bd12cfc1ae2c1cb3e2db4afb2be87122c14b9f02586e12cbc8b22cb4b3b02282592cbc0ca17189063388b2e4504b332ce8cf120dcd322e7461b2cc8ba5023c08e186883615048cb24d88c62328731453c1921074bb72e88d362ed481317d8b41018c06220485212ecc062204852517dcd322ec45ef17d870e17b4b4b3268b49452cb46451cd1630751432ec82f144fccea2e4cd162e4513b27a8395330cb3233087b53cfcbb234c8ce13cec06e09041173568b71044c11200781153cccf3e3cc8f3618e8f393ccc65a1928f313cfc66619486423cf513701a9133207824144bc9ea1fd8a2d44ac0e623382f5449cd223498c0530ec76e1e58b1e1c9861d229cd0e30e48a322987ba2284fa70a0826a3e9510b1db86ea1e848d71db867216b8621234c8da25a459f44281fe070c1c200a459716786ce165486b23588d21cc48673508c5d1ebc86a1eb8865448cd4232845cf16885cd3e3c6e61db867a3e3870e1e6511f1dc853a16b866e1884f8f14e876e19e86213e2c76e1a087521e643db3e48f8a0f68f8d25cc8da0bd496f25c87c625b511b06b91172dc8d5a2d651132c38b8232c8d69443c81a22d894d442c18206f81fd441c7f62255103109849243fc3820fc50fb1128a8943dc75e1ce878943cc17e07450ef1d7866a1e450eb01580f9) (q (packedGroup 6 0xa3829a0a082b23e7428f0a382a609d8fad0a3c28e3e8546f0f5814e0e6546b00580260595467004802205954630da850150bc8da50b545f19c877141bc84e432428f0a3906d516c8524ab8789515ce0e0e08e2d514c05e513c0da03e544b03780f9511c9e618589d9510cb7a1da853231e4c4b1be8601070c5a225085d23128b09062c18207e81f606281c1505c0da04352df2188c9a2e641f3295922506fd2de11d418306f818207c4c273098519493c1b62af924d2f9c4a605f941606d8be62e081dd50fc6161a5543b01180f950dc5a218254330cf834e50bc0de0bd541f505941e45e519f058919d493c382129924e505542b05e817635f534f2918a4238d51fb4d3879a1b486d647e534f1c5871212f934e12f8b214ffc7524ff46c722986c5509c8fa2af8ae9508c6e61a287a9505c17e50553d705893d5507cb822f9541b28092c9505c4a648b4c873218d4d467c74a46751af46b86b5504cb922d1512b35191e53cbc33a44a834d320ca462908f2d2fac6d61e645832fa8c8115bc58215b86e146ac64e46a5257282874649546b314586b1483d20e45a52eb2ae92ea2c351772a291761e153d71d293d5503c67e1e8540b0da834d501cbea35b54032d881a54ffc6861e853fb1b98799346d0fa34692a54fdcb32241416f29991d905ac16e00681694fcc9fe2a253d705e8a0e4f553ef20c82614fad1b62dd53e700580ad4f8c6ea4844a131d586ea28453df46d8ae500ac0e600a53db1fc8aa14f5c42e46753d31c387710e8c1a206b83a211d53cf058842e06950f311990f14f2c9ee4edccba43e52fb2f68b592c0c05214a4a1f32d8b560504a132b28a5e4be8b1e13c8b362ab8b022878a1220a93b5220c8822a853c706d92b94f0c82a47c53bf2c88b262cd8aae2b68ad620a87f61f44b7306d84ae2b18b714eec8024edc8c21f44c933248c2214653b32da81ad4ebcada25a43f72248aad0f3c10607342373298b623278bda05e81a606b815602683ce0ba837e08d83f54eac4ba47c8b214d6c1b64d653a70a5909d1e0c09e1e04c273098b994e8c8061484d6b2c78b2224e848e4e8860d150c5421b84d4305f8d41312cc4a35a4c2b46d8c294e8cc5a2e181d54e7cc7a358539b202851d4e5ccae1e2539314e861d4e3c95e2c7538b14c8cfd4e1c88a2ab53832228aa14dfc6de2ab537b2978aad4ddcaca4dcca5e2c7521730d8cba485512f0f1912e0f5517b12981b645e536f250936b183860a1af86fe073536702082e54d8c4c207c51ab145874646a86b1495d2561ad535f24e8b094d6c4ae4ae41ab05e842e06a5357017852131dc76605e8a5631d8d6a2c253532d88cd94d3c6de07c534b14c81064d28cd92a1ca861ad534b30d8565482c1622a1934515ac56a15986aa48253471d2816228386b54d0ca721308b29350c1b6350533f01e80ad4cecaba4c9ca424c95337358817a31e5333058919d4cbcaba2c2532b1b08a894c9c9422c2532317a805e149519b46681b1490c6fa2c24c6b04591d24908c6932fc8ae1f588622418cbe333531f31586094c6caba4c5ca422c2531301280ad4c3c7ca28b4c5f15a8c5e1ab51cb31e8cdb2de8c5233651634bc916243e51b312c91b2472530b2b193072908b0d4a6c44a4a6530305e842e06b52f305e844a06b526f2909225492c85e3238ccd485c9fe2139215144c5121ab4cdf1ba87a9064c19233751b335a8b82076514f1ba87712bbcaee1cc4c474758789172c5161ac85ca3118c6544dc53249b51132908aba2c349a723e89a53e9c80a1484a3b16b861d28cca3a1f08a31356c9fe1d286b646788661b09249350cac6129911134dc6fe1814d3320e826121ac86a25a400f0038c91349ca722c84d231fe85212a1d19a068424b092914d157ca861ae855d343caca2c74cff16886010ecc3b20b0841933dc7fa14747831108781021c19202186e1339c9ee2398ae1337c18600a4cdb1d892f1167c77a1674cc706d91b1210c7ee21049031f5890132cc27e3e947930a39135075c76a075475f1d78791181c7621814b0f1d98b0d077c76a07741cf1da81cd076c76a0764b131d98b112c2c7662c24b1b1d98b19184c762184460f1d8860d180c762180460b1d88609321ccb23214c7732c8c75323cd363234b8f34d8b8d32fcd3633948bf34388bd311cd0e3114c7b3498c7932ecd263484c7f3508c7d310cd423104bd73508bd52fbcd5a2fb4bfb2fe8cfd326cbfa3364c272fe8c2514dcc9a14d47b734c87b5325cd3233d48bf33788bd1edccba1ed4c9333187b5323ccbe1ed47073248705322cc8e1c14c87325870531fcc8a1c146c731f86c5320cc861b14c7b31e86c531dcc821b14c2b31d86c514dcc2a14d52ff29092732b181b649c42472078245486c75e486517b05f81d31da81d11e1c75e1e14b171d98b1543eca4643e4a6f1dd8a6d1e9c77645e47a31db87a51e6c76e1e847731db8799188c77218847ab1db87a9189c772189461f1dc861d18ac77218a4b2b) (packedGroup 6 0x1189261246c91a1f455b3058842e46655af28993d92f2c3662f2861a01b4bd32f4915156aca5e2c955a720c8b39149c7fa14955a322c9151567c576147559b007801602c5597007801602a559326194c1260c9825304baf2eb8bc2563c24200282f1164d4525138591562c72e07f54f310e9221466d19a1ac463718d94f1490cfce15590c1009c022009810d052c14a071523b171913d2bcc04e08cc7fe08c4aef2bc8aed0e4c9ea0e44b2b06d817e12981dd2c6c07a02b801604345671af8565066c6be06685652a2c4622a24afb12d85051c0c29a51e40b702082be02d454320f85410feca560fe46ff1218af91a8c6a228d461329c8b29076c60e18286ba49041d707681d61af86c21bf8702184923a2c6558700b87d6171958315585194e5c49e45b91cd21fc426136487321f887247c536b31381164e548e304181163138d361238b2624e936903ac8e203a53ab29c93a9173c632173535f1ae8b1918ac3b627a8a3514bc35e215814215980fe14b86ba4d786292c3c1b647481162b18b0d3c4c1063c441cf04181ce182557f0b2837955ec80e28d55772988aad55ccaba2ba4bf727b91692c5cb161ae8bf53c5cf162508f1155ac09e55a556f19a878155ac44206b4d37313811604181da07586be34d462716b862519dc5ae19d85f14dbc1064db539704193694a7c466516466f16b866e4e4510729c84ba2c94f2b214929d286c942390475b2b2875a2868b1d3b7cede1298f29225ca6e22591062bd43b30ba83b20b850432fe8bad303d3963034cab3e6903e09c904126accaa26a47a71e986d248d427f09f94a94f7c162385475b2b287594e2cabe1d293dd158c53218c8561316c05605941cf3168b86073527324e938946bc74a46b455f27f855d479ce6a1458e81402c4624164c3b0d884e526bd27226b495f1d289fe479470f0449009187cc3a257867e1c3871218786da2c7538b18c9389559c7421e255632fe8b99356c162356464f0d58da5157c64e1574e9b23e8e991abc5161ab455f1d18516213855d551c5a255146af1d186ad14fca7614f555f201851d418c4c6418555b1d391e5555c6e619e8771157c6ae31988662298d1e15755530d884ed553c106168874e1da81b61258abe31f81d5552d3ea45e554718e8605550c84e4a64f27116844a3c94b4f2d3814154fcc0613a4c3b257867e5038c3a1dc55371da953554eca722c7553716881060738c7f31f8b7546bc16246b48971fc889554cc3d620094e154bc9fe2b94707315870545cc46245c49371ee8935042c07a042552b107840e29a8395549c36a143552302e8f99322cc7a32242b30ac851d4b1c09e4b148a316188a151bd46e0f242570948256024883d03ac0ea0bd54e70bb82e220c9105352d4e6352540b0899409348c57634849371f18935547c07a02a50732ae9071349c4ba3494a2f1ef87ce28b4187103841e06183952a4c2e62a482ed14ac05e14a55131f09511546ca722c9507341c91111f0c7c21f38935545c80e08c55132008a2d2decb7a2d890f1543ca42497525711692554aed2ba0bb550b0dc8501541c22a0d3536724487d14aed36602b4a930208261104c4122a452733428c09497c17649c51bf004801604248f712891be04591d223d51bf11891bd355ca4212884ea4978bfe1c08d5523dc4a24c187024ae48ef23d88ee323550308982e153fc07a01180b153ecd5e2fc847553dc74631f54f32508b1648e94352fac3d60f189ea0e641f707d81fa1c58be9495c162495519f126849238d46b31d186b1283ca0e46754271d3942546cc17e46c546311e946153bc47e2be51cf2ae91cd517c7525174b371ba8b354d8c18e4d851fb08091f953ac756453508b2b1849a4c14a13284918d2fdc9423128b112e0c4762fd8bf22e08d5e42254e734289ad34fca4234f9169538c3d60f189ea28b4afb2888af946bca0e46b507335791b62b841c318d81c13eec47a1434fb31ba8cb31d487990a3c28e3ee8cb241c82963ec508b06d8b0f12b8b0e1b081d141ec3761434fbb0a38fba41e827242254df063841d536c2260da82ed269c46206948c751c89362318b1d11cc65a269446f11c870211b53bf1ba8a5e4ef51d747592a5097c2ce09754d716180b12cbc7e62cb425f20c808209754d322c82f14b1c1764b154cf20e8255532c94237654c702282513bcc1063bc54c322b89053b7c4b23b754bf2dc8ded52ec08209654b702094b320c8259350ca5635054af1d08b7152ac06a52354a70b194a3020949f20e8259526c8b60bc54972639493206886101bc06e523c822090491724587d144cc06e44c548b0398971521cc9a2eb514320e8b390fbd1420bc43eb0fb86c20fa548300c822151fc096022862144fc7ea51e913e24152df20687de4b7947947dc8c220e89b647d547b00e822151dc57a018544f011944d51cc8c224d4faf15f87fa01485253e8c7f22008a9d148c0521fe857e1484f9f0bd833932acd0a32a42b3201880a2be428f))) (q (packedGroup 6 0xeb815244e4c834f58ee531cc69232c8699314c6c25724bab1fa94812e8c18e54a4b87089912d2dfc7521cc4b171d582061e84af31b48d0d18fcc52358863d2b9ca4605e8c71137c43a1374a072b19325221c9fe22148ef0d88ac6126894245b48bf21390b9076cabe1d885a207641bb0288fcd003c1ba00348872b991b64b0480f130916606395890fdc6ee0fd471b0418ac6192860d1b7c2aa0a1908d1b1c17654d460f2e18d6e2df8c5625084ae4d7860d18dc7561ba928d18ac6ea46945ab2619571166d3f227f938a347453711e940911cc2da2bc446b1c7871a1b843fb05d85990fcc91e4d9439b2fe8bc10a3c80e18a41c307a8109009c4b612f802607082020a38ddd0bac11e404428f3728dee37891d643b41c34fb802612d84be123839a070828e0ba86e64ac84723c88c823c28f1a3ba930a3588cba3ca8be23598d5e2b1876605e844a43e929a0fe83f231e8a0627d884a01d82422e88baa32388ee14d85aa24f88be11a94f511cc0263788abe0a381c212d84be11c8eee3c3874a27f88fa2b893b63514473070828e123874a27f90720f6c8fa37542eb0a381c20e6802612f848e3be8f063bd930a35791b60ba94263c042eb123839a12f8f0607080263be930a3588cba12d8ee24778f2a3b682ea3b2428f0e6879e37441c30e681c20a38efe3c786e6575428f4638de9070c0261d28de212f8dee0a38ac60e684b612388fa3728dd23798a56337867a376847218d81c10e6c4be37b84b6372802637892a63588cba35791b629595ae0e694260a3439b37a918e37942eb11f95250a3cde63ec8dd5098d0ea0ce4257374851637541f314c851616885624a58605009c1f208093fe50884b612f802646387565038de637b8dca3748dd64d38dda1d9817a028851607bc5321b18561009c4b612f848e0098de637b8dca37a844a4ba402707c82024ff942244286ea337871619f88864f389ee098922a00988463758c5e374402707c8202508910a1c586ea337867e221826248a870a12d877a09593ce2ab86de29681ee009839a0ba8372143828e0ef95790bac3da3b142631ba886e080910a1c584b62c5888a0dd82ea1b7826202281ed4f3c1f2080910a1c594221ba8cde19f88864e08f9a48ac09e1e0c0a23b241f337784b612f81f23798dee372873a48a41f312d8dca12f848e05e8dee29581f237a873a1e094fa4f38dc51e0d4ee28889224e08dd61e08da557ac43242c5583123926d4fbd3ee37754fb1238b5a2f68c8637153ef41793ee501c48237a53ef12d84be1238dca4e1c1f237b537f11090594d4c29242342e30b893ee0bb53172b194f9487c4aa477ca5647792a5137c36212784a213748972b28895312c6ea4aa463f14c863e2508c4a4c54d2f27b8af5159c0a221386664878d2a34b88a62da85651b6c0a21b6534b2998b154ceca664e151df5018c8705e83824774b171ba9385075c64a07544a34748c4e250864a2c541d712881d5076cc8650941d725081da04181d545bd16e2c44d1734594814c7d33a16889420708472359811e4c74637047863531fc67e1ea488702e8b1a222937e07b46db1139199163c6ea1a288864768aa21b6858d2e7c4c25464b2b041864214c81764d492312c0c1b631f8b29166c0a24d2458f163859a2028b01150cb9e15053bb161869d494c2ce52d417f05f925121bca6221b8aad278ca6229689e64ee89e10e5c7ca29d8396105504b10b904900dc03656055e712e841d55ac17a10e953f54f923121cca5e1bb88722ab53c329795aa4f08b21023c08e07f45cf14585cd531c77653382561c79371466c162466425305e9569062d4c6094801206247831958781317c7463174b4f041936a2d355b302895b1494c38249454871c49371348c5da3484a831fe93551ebc9922a0855a0ad87ad3cec81e21894863ce53d3325894d4e8c0524e844eb0288462199884e13a8c0630d8b62159c56648c41db2e18d6e2df8c56041894207653931b9867a4f493914d0c6ee29983f54cac08a043525b4d8872e4d0443f125843e49691794bac9fe29092e9269c4624ca89a54a0d28206c55e301180ae577c01e03e55db1ba82021ea55d708092b1355c1761188d5554fcb6254f511b05d845e446558f1fe8a9d166c6ee16655831f69581454c82222d958d268c8fa26847b320d85f63ce87b245452b74ad87894b5c8524b555d322c80ca03c944320482f106fc4a62ca81b606f52c7291817e129810606d9442077514b45280f1457c85211992c5226c89e2268a6645753c742c908609b9095446c09e44693c50e6c4b60e64c5f194851631755cf1fa9479572c64230d8b6210d8a7e48c4473250864a2ae84723408b0b31391d233f86ba2c255c729984152fdcbf64f855c3468942556bc44a487482f1ba875611f94ee28895ae20b54fb0e094fa4a955bf30384e553cc09609651834608ad64dc508b1d08c0e53c4aff311908920bcafe2a88aa620b8acd470c43a47055bb290846247155b7) (q (packedGroup 6 0x312882d1a0c7561a08a2220bcec237d468338e8e4628e8e49131c4c63b790bd0e8c20e1a08dde28486ea53a8f1a0e88c4a29993e227b90b22ab8f1e21181620678dfe3f38c5e1618df90e8c7563cc955631d817606d8ac63508b0e4d684ae3878b5a2dd882e0288bf20e88df13cccc76350935a3b9871a3894c7738d882e31d8e153c6c82e35e8ec30588f1d284c68235d8dee05d92fe37949373a1851639b48c752990951a0c20e3778a124bd90b2379844a37244cb13290be1258dcd0f6d54a509420f1a0820e0f68d923658d8a36788fa43389362318d9a3b093aa4108d7d1a0c20e0f6868237748cb1a790c51a0cdea3788dd623e90ce2318f6e3dd942634e811645e8de61a087121cb88ca3b0c8023c646833498dc9104c9fe104420f35d905e37383da0838dd63b08eae45c80be3aa8b761a08b353b0cdea39dd4264fa80bd238c8e22ff46933cc869243148c729788c52b7c74e55c468346d89ee55643db2b783da39d8e7a3658eae1a08eb139dcdd637a8d763158ded2fdd01241c8ff10f6c3da39e8d963ab8eb21d38d422c38cc63b98d3a2fd8ea90f6c3da37a4adf2b788e63b08ea239d8d923158ea53b0cf4a3d08ec23d186831d38b0e1a04adf2b790cd3a6d0b242193c60a794a63f34adf3a88e9a39d48132049499237c8de2b748872908aba2214c573159425359c0464ae4c572c38d39192c1ca08143cf1c689420f3864a1b08c56359932d31dc42e42c4a77250853231d424f29d824d34bd2fa48b4a3b225906d259c96628e43270c98d2d3cac9fe1ad435b3ca91260d6486b07888692a2d41e3b944a713891262a2417f129817d477c82225351d71f591dd130c4c249647f729987f545fca72579513300c9131348c5c647547031f78701017c05e348516f4dd8952255917d183cac6183417f2af817d13ac36213a511b125911932fc81a32f43fb19083f92b3c362126916d18cd1c613886c24a141f318c81f1298caba46b4a5b2988a5a0fc43430fc83412a7c36e4ca487b49f8a9e21e89ca2b38af5163c62a16344a31288bfd3c0cf661b84a3b1d48f0120fc67228e46e31b8883e53c52834a0955115ac0a21988569411c37a41151ab21191a9483c7fa22746b748386b5245c92e24544d713590bd4afc1363f3527b0b2914f29c84c25374347011959a03e42ab0cf82aa0d149b327289b2521914d15bc56e15052071ba9379066d206199819924cc93249e4b672d989ee34292bd4e9d1ea2cd4a232888b35267c8fa26748c72b288c5050c0a2190814144dc49e55a4af308193f92b4cc061b08ad129ac93a2bc468334e957118fc66618f8c3611ac0a244d408f25d84c20638a721a087964598b9e1cb808e11a441729a84154cac88a0898a914c7c22614d944a0cf4fa3290865a23e8aba1d3931d004c01257747ab19e87a935aca5e3e888c5277c10614c864235a45b34ca89de14985ae16c528b12d84fd17cc4b614045eb2c8847a2ad452727985ea14985f1281c84e250928a281538b42884f642f53632c38c9e43b49774d8872e45945b316c89754a7ca424a7536f29c84ba2c893522ad491b0dc8fb9243c90e24640f703d95054d7c846536535311e95094c5c4ae06d9315424c4c24ef43772228375420c47a50c42ab01682310a9cfce42182a6432425f0aa935e0979076427826a424507709b93510aad08241f82aa09e8faa09790754d9d35e420907e0aa8fa94d7d35e3f282923f0535f0a793a5412c382412532b277882a279532711f8dc52e0cac606d84ae2e0530f27b9211149c05e14947bb1ee930d141d2c211e85052bccaf24ac4a1f19a8a1e43b525b29c818e107925a45081f9043c07a565810d3b5c66a1958ed54c8c36a369530b060818e07e8ba20e58b394bbcab634952c32978ab62c84caf57092a51bfc9321bf49e332b9565053c16a05383c90ddd3820dd89e22ab529719f8cdd4a3c07a18580e5477c97e53051d71f9803e1464cbf25f8cbd039c0e604351331f782a6088512f032827205950e71ff82d622750bb46f951d423c5523094ee31958ee141cd44e3f3504311290b1093c24e107502f13c93bd3ecc4ba4ef4f371158db93c8c45a0588a0a40b47f71fd92113c7c16a40d4ab72ad8dc53c6c9fe4354f0b083905d135c4d642c4acb29786ea2cd87f71fd8aad2adcaca2ad91ad3c1d1425464acb2b28de93c0c67216b93224bb4d4b23e8d4a5094c0f1268c0e1384eff1fe959d3bec28244c401700582f53bdc2be52e423f208823d3bbc8b6526898e2068bc22fe894926ec9ba2308969316c2c652d46a71a98c5901bc82201b90422534eeb2d681b1259c7ba1ef89653b8c66219a8f353b6c1ea13d82053b2c9fe43942132c582112edc7521d59471059c8b652a8bb60bc414f05381653b1c54e309451f147939a5634d6f03686164ca4d1f271943d309c04230941c303981c102dc04e02d464b192936d172c7461724d0f0b394b932cc7ba1f28a35309c7ee3098841323c7ea0884153) (packedGroup 6 0x15805a03e80da17f40570cf80de03e80560bc903517fc12640442f33f3819e42c406f1f790c640490d226285fe22d910e33e8cd20a8881a01b886242585460b1959903bc8422e2883617d9152456909640482ce53f40cf42190a21df895a432829a18b88e603b831242685a643489b650f869e404854615e80ce43088423098b8a1ce875e17d8ca20bc8c4222e85d1169c95a43287de0a6868e151857a52585a6430468f25690ca263829a1a393a217e90c24439562210495b27293b9205c7de0a58b9a326812641c480742187de3f390a20a5869e26d90d220190c24909496169ccce2e38841017d086428805e43087ee1df89ca1a7854618b829623980ee5208c262e2873a1d785f632881263109012174906e16990d25268312426480b15682a243246630bf909a1fa88b215690ca198854615e90c241088424348b9a32687ad198c55a43280460bf909a1a789c6434881a0db94fe02c90120208bd2425455b27593b90e6c2660c2909a0e690ca0abc2ae42c439b22c858635b869e1a394fe020897a26f85fa404909643495a20e691dd0e8d0ce428877e0e890c6266830a42688b2156854619890ca27987d62028ed60af9095198d0c643385220b690c216e8ecd156c77e0e890c63b889e62a082da1988ed10e8d0a2433947643087e60c2909a0e885461618cc2432901226595a23ce8bba4258cd221888163bd43a30c2909a42890ce1a7868e17e8f0a404855a56890ca2768bba256861a3bd83a1156c97a0b68d6e26f808215690d135bc0465354cc343390ca1f590a2265830a42688b2202909635b90d22769496206869633285fa4f4480b20788623268bad1fed08628e8fcd1ebc97e524455725e89d627190ca4348556524452b4218fce33090c228e8fce2ea8b9a326852a1fe880a43290d61eb90b1330d0863f3855216e8a3a30949f719580f1251c11a404485b3f389464218fce151820e1df92be431857643282a6046901234790d225f92dd1cfd09a0328f4a1cf811e404906e434898e22d881a5268eee2ee8cd233094962168a4a0ab89f645d514b4288ff204e90c53d1c54631787e63488c2204e8f4a0478cee43180ca4048f46426512f3488c2233b87e6083877e3d291d603190d23479011449c7020a68b9a326811e41cd49640490d241bc9b650f43ef0a888b60fb8841410cd1e529901242582761ec8b8a2104f4b00f914a1464f47161928e43291d64344f432ce9011286cec2083877e28690ca44c8b8a17d811a4048d1e0c090d25269099286c9d2083877e0c0909a046869640486164558a193ccd0863f385c630982a609c90963c7c11a45590110a4d086210829242c48cb3fc90a2083877e04e88c93c6d0a2083877e1a382ea3c2c04e01e94460b680b13b7c2be5284cd720a82da4b44c933fc894704c90a1018c97a3f3820e1df813643189d627190d201888ff17e868d018c8ae432881a3f3820e23f90c201890860a98baa4f48b8923fc8ae20687d600b85c615595863068c223248c9633b8cd625188fe218885a29087420ad89f245d4ec303283024264d431df869e04d90c52a0d0c643389e616e8a81201c8064d54a832a090c1170c5c216f90ce4e890c1273c9ce4324c7717f8e89317c5c217190c6312c57a4304b1b1708dd52bcc36e36942a30a890b128ec29e42c4a1b434912e425434b433909a22c82660b782d20b190ca0d29096513881e2f4901125bc0a2398455b42588ae01b44c7209807609043a33be90950d4c616234420f08383a2377905e080835207a90be2fd8b7618791661c4923e2c681bb06e8dd10d4c3524289012156812604784c5156c352428868a20b435341782020d481ea42f8bf62dd861e4598b9e1c489c6270923e43190ca2c68fce1568e5a18e8e550d4c35241782023758dce25b8a3a374880e19480a22fd8dee4318fce2b195ba1e580ba4ce8de525bc68a3e390c618e8dd90e8c20e0e88ddd1b9cac629d46932868e5114fd19e39484aa38643a3378905e080896e4178f6e3dd8af21a483a21b98c4a06391662e7853e4eb4c4b0808dce372843a42c4b7737384923724af341782020de8af207a90be2fd8b764598b9e49e871218590ca55590c6264914e19690ce0b18e5655792412ddc35228e867a431865a3754af341782020de8f8e2bc880e2dd90be2fdcdce1268ded2ddcdce1238dd6374865a02884ea4318fce37987960b792a12bccf8e41782020d48a3b3738a233748dca284c49255a496f42887ab0d88dcd132c6e61ea44c73f395e23fc43a325b90d25328ded083c20e0e88d7637784c6132482f28490c50e8c82e083905e3778d7628883a24284a230d4938a12b8ded0e8ca12431867e0e84a1304e812e04f8bf50e8c3a235d482f0838dde131cd7618783a304490120acc106376420f08383a23c287562bc84c60ac90c21328683362851636144c713187562bc86361d58896432868245c8de51a0cd96366884e36144c71d58af2360868239484c65438e4a)))) (q (q (packedGroup 6 0x2f1811e03c90120328061002c00601485e24218ff217590c200f805642885b60a48b8a2e588362d2811e03c90120028066425826a52340670b395a5001d0a201990c6001806f04e8ff1001d0ce01b90ca1f590a22658006015805216d80fa43390d222b806601b89e643190a24328996015800601485b603591d63388c9601c90960a091de1908cbd01cc07a434804e16d80dd019d0ce01b90ca1f590a22658006015805216d80723fc80664348ede425828220780d242680b74a382e9019d0ce0148056001806e01c8ff204990a2432899616d88ae20691d6338883617d8c9602d90960a08efa45491de090901242685fa01980e5049c0564288f46312407343390ca16d85da01c87d6428899616d80fb3b790960a0881e034830a426407343090ce43290a23dc90d203e90960a0881a22b87d62658cbe475854a3388cea2cc883632587b63348bce08f82422528a4e2b0885e0d9849e01c939e4c140fb01390ce4288082037c2be02c85460ab8cbd01bc05600182da42894b6425806e01580060b68da5036c586036406f09e90b1001d0a2001806e27990ce431899a37840d322c93f62eb400743390a201b90c6266805242187ea16d80d2425826a03790d204b9012522909a22c89063388cea17d8b92534800632340df09a87ea2608ce233a88362e4948e0008c8d035d0d24318052404862631d406f01b834d034d252015406f43390a242187ea015805216d804617690c2010806e43289960a68c8e3098b8a2e6854620d8b32475890643488b2426928e4048efa425808202b406f421804243390a21fa8f72017909609a8c8e2e28b9a20d85f62cc9592434942e42694d2131800a03490b1017c0820b38d6d015c0563f390a201b8052178805d015cfce428805e4288fce01b90ce01485da43087e60158fce42885b60c2909a22c80d643289963078035035c05601490a23f380de43485de20a89be3f390a20148f6e3dd8126417901218581ba3e2886a08240d322c87e62e28b9a20d85f62cc823a534890a0f983e203480d61d28abe32240df17690c21f985b65648ce233a883617d914609f803642590ca20c82c20c2909a5688f41015cfce4288052015805e42890860a585b617885e6431908e43040573f390a201790a23f3805601bc13e43140573f3805216d90a243390861fa80320a58c8e2e68b3256490d22e58c2217690c200d90ca20a80560cf835217f405725e89be24188ae4344053014806e0c780de43180fa1519086014805601b832a3fc803a3b0820e27d8b462e48132430852243287de0a8947904cc7ee16f8f4903ec052015806e0ca8ff208393a217090c2395865e15389ce39e40df4218056083877e01b8052274869e15e90c215690ca0ca8ff23b0830242690420fb90d101bd0a220b80fa151805601b947643080520cd8ff203790ca1f6862e428820e1df830e1cf40fb083877e1a7805201b83363fc830e42680ca03790ca083877e25e89b6434949a2f08bfa23f910d037c06e01483364528052015820e1df8959033cb462e4829101bd0a220b90864288056014820e1df80ce3fc806e151858643287de449406f421820e01580520338ff2428877e4e890c20a488ca2e3897a27289b62f190ca434811e0a690121698063426905e07084d60d9405701580620c78051018cfce01890c601b81363fc406f015832a01440633f3908601580520ca8a1a3fc40573f390a201780560cd8051015cfce4288056017c1323fc40574288fce014820e015854620b9086428877e01790ca2059131015d0a2014820e20b8fce1df805e20190c9014c0564338ff2037806e0158ff2433820e1df806215690ca01490860b4804e51d90c21718db603e854644b40fb02c8082038d0960a290b1014c20e1df806e018855a43280563fc90ce0148546317857a44b90c1014c77e15690ca1a7897a27190d20a8881a22b87d6573923a2e28b9a4308b3232680523e9890221790d627c87b5018c0563fc8fce2518fce03890ca01882b642c4063018854643380e243287d601b820e1df8d1e43487ae3328c96206897e22b80fa1a585fa25340fb2bc806d018c06e0158ff2433820e1df80621a740e30388fce01b80563fc90ce08382d62759156350909615d90c21718db60a190b1038c0563fc8fce01b90ce08380e20188d41038c06e0158ff243385462168f3243040df2c690c5036c9be335406f428882e01b8fce42880563fc90ce083877e0d394764308f463c6869d01bc056324405b02280e5015c056433820e1df82fe0c6909a421805a51380460d280fa0d180e203690c603782f24328276231806d0bcd0c6083852215c90c218885ba1918e71037c65636d40db2028661016c31a42182fe426877e3f3852a43187fa2ea8b8a17d805a5689011016c31a4218baa2e68c9a2e285f620d87ea0bf909a5148d1e43090d215591521a7909615191561eb90c9015c05601190a2433820e1df80fa037833e0e8839a20b40574288fce) (q (packedGroup 6 0x23d8d95033ca0a05889a5032ca4605e90fd031c74617340c314c8766295933647340b727f874a1ad40b346880af1d2952d024c74a27f8d3d00ed1da00e407f0588dc5007c01e4f9407b0fd80ad01cc8024f6406320c94b2025806101bc04e545406b2a58a9a4b680b9019c6ee2ec40630248899017c58602e405747f83f5014c0a239b40471ea8de1010c64e373403f32c8aa100ecd660bb4037064841900cc2b235d402f2ca8d95002c83e1b3945d001c07e02a400300180020c7800a0018e9a4218002002800601485b600b8fce00d909a0ca8ff200e80562d18b9208888421f790c243282de15f8ab100bd086001800201485b600b909600f90c600d909a00c8ff20158b462d0861a1ec804100cc03216d85e643087ee154851a306883604a8043404806242c403f421800201485b617585e24308ff21fb80364268056504948100dc0020c0800500bd086026800a0008006014883a26e85ae00b947e09682ca4328302010909900bc002002805217891f63fc805e4044003002800600f90ca00b800200d402f0118052001800a433803e43287d616d80023f394a60b4804e425881e00b90c626482fa42688b22f489064048cea01e8cd202c8546218402f52990960b4802e40482fa42688b22f4402f185810d000c06642580060028052433803e43280023fc802e01185b60be909a33c8b461868791019c052001800a433803e43280023fc80460ae9142251404700f90ca002800642180460a982762314047014800600290ce00f90ca0008ff200e85b65738b962d2805603c909a030897100dcfce52980e1000c0020c69085000c2fe42688b216d80363f394a64258276529909620782fe42688b21f58bd2404807a505861643189922418ce233a88362e48cd2323821e217800257a824500dc7d616d91322e58b9a3088b3200d8906430899217690c500fd0ce002800601489c220a803e42580463fc806a01980063a68009019c052001800a00f90960118ff220a89c24338066421806b43982fa426806a3f380da15f85ed01ac05216d802e01a8b4633c406b15191463488136430857643140670148006002803e42580463fc882a27090ce16d803a5738b962d2805603c909a03188d2404861643185ee04d8fae3f34047433831a3a6831a42182fe42687ea20a89c201190121ec8b8a2ea88423f390c20b7857e48340470c6908642c80663f382de011951d019d4822e28836018c06a4178eda42f83de08e403f002882a00189c20148f6e3dd94a645582ca3f394ce0968096024889a1ef87fe25a911e3a68781002c006002831e00f405f0468fcd010c05216d91322e58b4a308805600d90c21798ff100fd08600290d2001805216d832a0c08ff24268ec222d9442015400b43490ce22b800601485b600290ca206897e4758ce217d8c9600f80423f382fa426915a526894e40480ca17e807a5058ff1010c03e434805216d91d633b8b4a001805216d82fa426831a3fc80ca00b80f100fd0d201485b64758cee2d28cea2e48ce217d8836001908644c8fce00f909a45690120158ff2010909609d9151015c03a33c40430b1807a505866e53f403f25f88ae421800601485b60bf8ff20a8913d002d0ce434800601485b6002831a3fc80423f382fa42680ca5268bbe2d280f200f8fae4304043001831a3fc805216d802e0be805d002d0ce434800601485b6421800a3f380423fc803a015805f5749099015d086014800643490ce0028fce0108ff200e85b6316805640480c603c8b462e493c657340570b7807a039866e02e40430b790861fa88ae16d82fe4268056425882201090124f18bd1010c7ea01e94fe35b854615f90c643089820108ba61464057455805e40490c64568f3e260400b42187ea434800a3fc80624258f1e001400b1fa90d2001800a4268056425806301a82722088d16090405745590124568bba2e48a3a2ea400b0bf800703390864288056432829a00290c6001805216d8065015d08642880520158006018800a4318072426806e42880d2425826a16d85e601190c22108c262e285461ec80b501cc00a431800601c90a1034c82a34340730c4806d018c00a43190a2001807201840cf00290c600190a201cc33601b406300290c600190a201485b64218062432829a019c13a3fc85e63b190c1018d08600290c6428806204b9011018c00a43190a24348006015805216d8062425826a04e8ff21798312430909a309854603b40630198055002c006002805601380521788ff217590c200f90a216d806243480da43287da01c909a03280f23d28b46151861a3b790963be80b74cf901101cc05601890d200180521788ff202d90a1018c00600280521788ff217590c200f85b6018830e4264063032881203c400b001805217590c242880ce00290d200180521788ff217590c200f805642885b604780f240480ca4a39099002c00601485e24218ff217590c200f805642885b600290ca0a6898e1c08b962e38b4a) (packedGroup 6 0x118f01004d1c202386ea034801214f8e1e028815a117886e2a78dad004c97a1ba800a1db8a66063934a14780ba2a98aae21b8a1647a83ae0ef83f222a841a52c86e20048f5e3da8f7e3d48f7a3d3829e48e40d3163808d033cac618c40c33a18a6237f40af0028dd5026cd8e3e88da1023cde6023848202680ae28c8ebe27f816a4f7903902bc47a023409b290809a023874611e80ae01f8f2902bd256384409b023809a11f932605a845a0589031026c00a3a1800a0238e82298847a37f40931a2867a090408f0238e4a024808e002848637d8e5238f8a42495409302b808f3798462002808e12180e2118809203580de28a86da03640934988e15023c21e11895b627f815e2578abe02680523548136304868a049407706d89dd00bd1ee0fe400f3fd90da04e90a5002c75200286ea1e6800e13c862a3e2945e4ef8482080877218b802e11e807602380923808e963898d8e10b84b242d409350a80921b98da23af91ba385409338d8d7e04184ae04c408f3a28d963828ee610b8b2901dc02e4848a6627b8aae211807637680a214c83fa10d8da23678c2e30c894231391b606e860101dce8a0fe8d9500bce6a3968e6e3618e622ae8942041936a0f391b234e86f6387930e45a400f373800a00387521ba87721e68206023862a3e28046288400f373800a1ba945e3e2802e003853e01d400f002800e024802e1d486ea1e682065178f8a1db8a6606380c23a58e1639b805211383620338c062d484da050848e03f81fe1c8872e15089320548421033cb624f781b1030c8ee3808e5a11380a202cc49a2b18159024c48a003c00a1bf800d01dc36201d8e6e55a8e3501dc09244d8c3a1288e25003cf8a002862a1ba945e1d4879a0818dea1dc800e03080ce02c8aba02480d201d8e19034d1c229d8e41033c6ea1db818e2ab8aa60eb841a15b957e0118f65030c00a00bc62a378400f3e2800a18a86ea5178dea299802e00380b3394805203e400f01d8092028800d024ce3a39684de387402f3918e8a3988eb20308ee5002c7523e2802e024867251787a21b4820212080b211e800a3668eb63838e6602dc176028920902cc4f217a400b024802e002893a11e848228c816a3c88e123858aba02c9319024cde600b8482033802e04b809237691fa19080b6365846a2298d2a5508d7e11e92ed02dc532190876205d81062ca83fa3368a7e31e409300b80ce04b87523e2822202480d204f884e18f83fa368409308087a218b874a0248e8a0648e95024c9fe1d280a21d88532024921644a409327f874a3ac8a4202d8092065916904bcf8a37440cf00b87523e293fe469868608084fa13c86d237480ce2c88b261c98ad6255890e14940cf12080ce3a480d33638cc63a540cf12086420338a3205a8eca04b40cf13c935100bc7523e2876e096826a00b800a19c85ae51787a208486ca1b386d223581ea07892362bb896500bc26a0968f8a00b8e4238e8e4a3918166190846a028863e30f8e522c192e64bc8e1900bc0ce09a825a3e28b1618b820600b8e663aa8e8e36680a20d881d62d38a6a3ae402f4ac86d211880d21e9848e08384ea00b8e89083c4623988d8639688e255440d3034836208e8d5608340cf09a825a3e280ce09d8eaa0d8823e3ae92e62848e2d033cf8a3988e6611895523018cba2d880ce1218df908fcac608f427711882764b98b7601184ea1368e8a3b98bfe1d885322b9427711880de09d866618f823909dc4623a28e96290856509ac25a1d48f8a248868609a85ae19d8322149426b3738de6118825a4ff868608491a61b48f8a09a92e62dd8dd20288276389875a05e92f234b8e0109dc25a1a18642121816a01f902909cc0a211884e245884a63018c52389426b1188f8a03692621a18e96190848605a93de40a416738e8e4a3908e460598d81096cdce3e28de637a8dd2091c0a205742431a48e4502bce4e02b8e4908fceaa3c58acd08ece6e3ae8e963ac846a1188c3e3049551088ceae3ad8ebe39a863e3a4421f3ad95b63af41970658c29077c8fa05881dd068c44e056415f118895e1668d4e1b093b102bce522ae80ae34e91d22fd9111056c4e22b491c503ec53e38d8c3a10e817a478407725e80f9003ce5238692a63588be22d88d5e46d8bf2295817a14f8aba1d9874a31e957245a81a209488f223a89ee27e8156057815a36c82260f4837e0ff84762098076003420f3688d8e2818d85077c74e1ac85ca31886fa3518ae9070c1b61b141bb1bc9169064c84e221416721383f904fceb25438d9504dc74a02b813635388463058512165413710480ad04cc1b618381dd04bcf22384412b1c69359049c4d201184ee1188de5040cc0246d94262578e7d03ec4d2011939637240ef134853e0d88c3a4e58c0203b8e2103cc8fa2b740ef23e91b62b740e705e84920e091020fa846e1ae9302094954633f810205940e34988f0d037d2623ac40db4988e6d035c4620d884ee30192622d88cba0338e15034ceb2))) (q (q (packedGroup 6 0xd789a23408d063138c4250d85d20468f9500bc00a1ba800e3379206297910a1c48b1e26f8d6a02b91fa25d8046023807200b906a0168ee5023ccde0039206297910a1c48b1e26f91fa0118892411402f39188fa00b407300391fa01c8e4d022ce3a1328e41010c486010405b2848e61010c00e014808a016902e360402f3bf802e38e80a21458fda01180ba0b790a900bc8921618db2010837a00b408b003805248188461ba80ae0228d9e4b38d961968091022c00e48180ae01c808a02384d22118a5e1ba80c61c287122c8937212381e624e804602c88461398c0a342899e030843a05e953e18e8e624b88e8902ccee619680b1031c8461ba877218b80b21ba877218b80c305e843a21180c24888c062d8825206b8dba224896d030c36223e89ae55440b33b980930d88d49023c00e1ba92cd022d092003407300392061ba92ce3ab83624248e3210e849228484da39a8c062248b620948dbd014c052016847a360405b00391fa373405337a8d7637980521c4800e45984d21188b761388c0246d895d014c4620168052378405b00281025544053118923e014805a2918599016c2463874053003861e45391662e7880e20e808a0168b3a2b59416089836e0d0402f0278fbd003c00e37b40134f5920a0148e35003c08e01c8cde18b800e037802e0348012033809205d80b2028920a3158e0902cca6237e40933658d860778d79004c0d2023801201c910a1cd918e00380de39a8d9e028817611e8e122e0816246683a62a1402f004808e01c8cde18b800e1d980de1ba800a4a5802e024817602c80c639680a2482847a38040b3002808e1ba80de1d9800e01c8cde18b929600b918e03380ee04b4093002808e1ba80de1d9800e01c8cde18b929600b8d8636380a200c81f100bce563628e7205d810600b407301c809202c80f234e8b0e0378d7502cc07200280ce0304093024807200380de365896e05d80ce4828e09024c072004800e023800a034809205d80ce03186ea02c80e20288652145920a380867e0dd80d9038c6ea3968dfa19f920a0dd9229031c74e2ae81c100bc02e14c8a3e4724093034801213e800e037808e1ba800a36180a219480c6363867e02483761a080db02e8fd5031c08e00480de00380d203384fa0028d7a36180a21a080b205a816207c80c60479021034c07200380de0028e5636280a205d80ce4828dfd01cd406004400f02380d203e95564e4807219e80e200380da19690e101cc0722ed40db004808e12080d20378d9605d80ce382810e03693423cd40fb0388aba003874e00480d2037847a03e80f22988d3a2c38d7903ecd960708e89038c012120800e03480de0238d9e3ab817619680e23a4867a033816a384816240a842e1158e324d08dbd038c65a168894206d81cd003c0d20028e7a00384ca0388e71003c08e00480d20028e7a0378d8a1ba84fa13c80e239c8f8e14e867a16484ae00340e300280de04a8d89037c08e00480de038820244287164658e3603393d638540e31ba95d63af40df023801208080ce04980de02b910a1c591961ba95d604c8aba03e8cae038413339a8e3256c8e11049c012033808e08086ea31f80de02b910a1c59196575800a04b812605893463198c6e2298b0604c8516028856206a8e2504cd3d638741271d98dfa37c8e02145812504bc7664798e6a38c8e92049c17a0288a5607b410f3ab8c8238240df004808e08095da19e910a1c5919600980dd03eceae46b8e09037c20207d850a0da93220c5818a0438ca9036ceae2838e09033c47a00440b34e68cf62a8409333d955e27940130248e52023801202c8eb20338e3610e817a0d880da4f79291033c6ea4aa8e1611393de4a08053014809e4d08dc1024c0b20338e46023801253a80ae1ba8ac60368df64878e1a29981620248e3a02891aa2ab409318b867a02493423908db22c2809e1158ee9033c0da0338dc5036c48600440cf113816212680cd02cc08e02c8e5202b800a03e40b3023801228a80b238e84860288df6487812e38640b3023801253a867e28a848604980a20368e0211380b1036c08e0048a2a02b848604980a2249812e036853e13880de2ff888a0db8c4e49c89d904bd4ea28a87561ba800a299934a21e80ba4e680d5049cdfa1268ac648781a2387934a48a40fb1638e6e01480fa38d817a10e8a1248c83562d78dc2219938227b86ad03ec9361ba8a664d2851e37080ba1178fc5004cdee0048dcd03bd4224d280ba03b809e3e640ef36a8a6236f40130048489038cdf22988e31037c0ba48a8fc9036c43a1138df1035c2563f7401302386ea002839e00482063378ac647080d62998aa62ab905a0f083ae0ef845e3bf901e413903e419819e05188423e68b8a1618b6e1a08386292925d035c49a41840132b191c2004808e1ba800a0368a6606380d62a98aae28983c20eb841a55f8832011889e42790260b3819e3f040db38c80ee3b940d71ba876e299818e4d08aa62ab83ae106957e) (packedGroup 6 0x17cda605980860028afa027808a33786ea2998aae0178f99022cde602784663e480ba565810a1e78ffe50e8fee0488d76414867a0ac4087059808a0dc808612d80ce4c240870228086059809e04981a6119818204b8d925438ea5060c1823af412f1d0812e35d412705b9521022c08605981a20638089021c1664db81261308a721dd8085051c4661158e0d021cde602784663e495960428ffe0218146415408702e8f5a16288a2021905246281223fb4167369937e372413704d8166372413704d8e9d068cdde0688d9e3af93623ab41a73a78eb636694ae3ae41a335d819f1d094bd059c44637787420598de1026cd96362809a367419705d90f244581d1064c25248090ed062ca4221492ae43b4183367935a05d8b7905fcebe38c921e384404737c804638541672919459057cdea371941a379415b12a8ded054cd923a88e2a381924e3a741373ad874204d41472148de1050c35e378413f3f98fde1aa8f8504ecf8a1a1892a1d485b104dce2e55b8ea901bc06e41f413337a8742372956e378412f05d8b3e1e240e71ef87c603940a7029852d04ac0760328ce60cf412712e850503dc07603d411f486865e21589a9046c7ca1ee80d9022c4b607e8182022850a0e58ba20da8b39043c09e0d78a1d041c38e105410301d87be08b891e50c40fb12f850103cc4be4538f0620340ef1f480e747c861223688c20cf40e327b80bf3298cba112929a21180bd037c45a356403f21d803d036c07651b40d301d8be9033c0764a240cb01d83d5031c0760f240c301d83c502fc07608d40b301d931d02bc0762e1407301c850d024c07654c400f00394e1023c07617c408b2be8077121800f0038de9011cc464a9402f12a90b5003c00e01d874200b808a11e804600b8e4a2fd926d00bcabe1d0807225e8a7a00b849a303808e55c845e55992263278a3e47491da2c488ae5598ca62d88c364898a5229291221d0808e55c87e2374924a15a408f2788d4d01cc00e37a8de201d8aba00b849a01c408b2bf8de501dc04637b40731d0956656f878e32891d246d85aa2c4405b2dc8d95014ca262204047003802e0118dea5598c9e04580be35d404700b8dea00284d208589764228dc9010ca264f0402b00a859d00bc47a373400f377800b0038042011848200b8ab634991fa002805201686ea29792c24dc8d6a13c8cde2b28b362ab8a360e48a6e3bf87ce25a84ca3728dd63718de237a88fa095838242b405b3838eb636691ba38b40530038042011848200b8ab634991fa18780521ba8a5e4b0937213c8cde26f8aad014ceb63668e2e5158abe3c481bd011c00a003802e0108052011863637940471d58ab601680720228dc601d8e4a39186ea2979372058865a05e842e24e80461d193322d981a501dcdc61d5842602392c2123804601d408f1098eaa196836212484da2848bfe3018e662f68bee3138b6255580e63a3408b37f8e3e39e84260d8849201dc17a21f8c06058940101cd2e6372405b2ad8de61d5892645b8af5014c02e1224043010848200b800e2ad804234991fa0168dca291805210c807205f8de901cc59a3674053002800e00b91fa2ad8d2637280523828d7a0f68e11016c00a00b800e01091fa2ad8d26014861e016807201d82b22f9407747e8d7501ccd7a3848e021da82b21d38abe1688b01016cab647e861e0448d2629e8e3235f8df228082b228c9019014cdfe3a08d8a4938e21010cdce002800e00b848a010875629e8dd60148b1618b805a1188076022836213b8bfe045808e01c955622588be361917a387408f0d884ee3018cba2ff8c4e2fb8bda023849634d408f1688d7e124838248b8a460fa846e1af8a8e0d6860633f884a24f8bd1022ca8a36540773828d7a37c836210f405b2c5862e1d58ab649a953a011848e24e8dc611484da2ff8c0a342805a37695563789266374405b34d8d75014c02e122846200392e601080462dd84da2ff8bda0148dca2918c85014c02e122846200392e60108b7601184da3018cba1d58ab637c90fa0c9909d010cab61d589262bd804228a861e01480720168d765078dc901ccd8e380941e389405b37e8d7a4b18df1014cab629c8dda35d8076374404327b8a2a18792e62dd804237d8e1a3908e3a3c98a461d8853205e858203240434b98b7609c8dd100bc48611e8092010802e02b800e0148e46393874619681b62af805a392910a481871229b937224e807225893a501cc76a3bc8e421688706182405b1d1855e0768089014c092010802e02b800e002805a1ba920635a8cde1ba80521328b3627b808e41a8de9014cc72224807241a805101cd11a36f405b024804200b80ae016900a01c4093003861e010802e07282b21c3408f39880be46486ad01cce763aa405b3ad917239340535538e89010c47a192802f121800a01486ea00380423379206297910a1c48b1e26f8d6a24e8efe1cd80ae00b8d9e36588fa0168682437405b23e8cde18b884613285862248d8e35c85a2)) (q (packedGroup 6 0x1208001001cdea006801200280060da802a08980164db950a4d2802228b810204e800e51a82f60984017001836a004801a00a8032089800a14084ba008802e1ba802647a8a1600580c251a814a00788ce2458261007c006089800a1db836a14d833e1a990ea23780ea2df4017001836a004800a006802a0898502008802e285803212e86ea00991ea4d0876e09984d2100838a540801e071810a00585360cf943a25c88de03a87521cc8f7e3e08f563d98f622618bc9005c8ce005402f001836a0898a2e420809254494663e2802d00cc202033402f4c494e5008c0ca031814e1028406100804a0ec401b001802a0898012002836a3ee8502080802e0069466133836a29782e20fd9311006c36a3ee8202002850208980d2133801a008836a297807a0b8402f004802a0018226046836a2a480ae51982e24c4804a2238f8a00182260da80b21f09512036402b004800a05a807e40d402721d9575005c33a2459439004c0060da801600480760898026222907a01494da0b9808200a8d32023820900ac36a22289da2448056296803a0078f9d009cdde0098032001836a004807600a85f208281a656084fd00ac36a01d819e17c8da1009c032001801208980263a98e9e38a934e12a92a605e844a3468d6227b8be249180c5009c01200187420da8de61e2802e372401300580060da801200d888a4e0802606384b605b95c644e828e00692b9009c00600580364e089ee0da888a00f80320098ea63818e2a0e084aa2958c8610b8bde2f583aa0868a91009c00600580364e089ee4b2401300c801600980123648e0600a816e02d8e5d004c00600580264e089ee00c91223688e1605d8011009cdde00c819e009403300580060da803201d891a03e820900cc00601084be00c8035010cab6005936e25e80060da80422228a5e4e0803e082937a2a4938e0e4907a01983060cc832e04480460ac90023fe90062cb8fe9011cd7e4128d79010c152021802500bca4632993ca02f402b38a8d923a993163814017377802e001836a010804e0168de206384b6299800609295c61d0824e0da8dee2ae90ee328886646d804608981060e2805e27b83ba2b8812a23e802a0058dd5017c22643b8ca62d88c362998aaa0328dd2055931202892b64d78199016c08e057404f3778742013805a3ac404f35d936237b40474d18dc5010cdde001802e010804612e818e041822601d824e29c824a0da80e603b908224b88021fc80ca0bb804a167944e3cb404700b84ba00180320574043001802e12e80320da820a01c80370578ddd00bcdde00b8dca056938500bcdde3788dca001802e12f8032379866a1d080060da8a461e18ca632e815e03890f900cd4624b0402f0228d75001cda6001800a017820a13c84fa01d8032027802e06395c600d913a008801a54580aa4d9403748486ee05a80ba4d9806604f402f4b0809e05f80363a98e0600b8e2900dcabe1d0918601189ee1158aa23f284720974033001800a01d80323a88e060378e9d00cc00601d815d00bc42a00b40273648d9e35e941a366401724580f5001c05e001801600980320dc850212380364f8862a16380ba4e6809e03540370808dee379818211992e900cc05e009876e0058006050804e0108a661ba93e22ab87f600c84f63d9909e01886de41d8fc241f959608a83b600d40330138016017800600980424f886ea2998aae08085020278dee00c91be455951e1038fb63f283b609b8fa900ccd7612b8fd200c9015010cde60278202119804242e8fc9013c05e009801601381421db84f63d9909e0518a661ba93e22ab87f601886de41d806e3f0404f0178006009876e005804e29986ea4f88aae1fd86a2018840e27a8185013c202027804e46f951e0518fc9013cde6010c09e08084664038fca02e8f8a3e382b202640270178016082802612d950a3778dea08284b61de818e0108aba299841e43d8c9e3298cb64748c362d58de2027810e19a80fe07f87221ca86e21bb80ba3748fe20298699010c0423a88eae3ad846606240433778742378929e37940270018ded005c006005805e0808dca37b802637a40330ac8f8e02e4027110942a2ae8d7631a91b22d680fe0ac92323e38dd1005c05e37781320828026542400701780064db801634991061c4893a0108fb2379803237840433498ada1c9871e4418a721dd917e450949e20e86e2025896a1e5862100cc6d605c877200c862e4b540333448b6a43c4017001805e03c8209001c05e04591fa0018372187850212380321ba8a5e2ab92ce26c918209782320aa89520054033379803235f81b60654033044844600c900d001d1fa1dd814204786ea2978b362ab94c601084f64278f6609786de3f0804e0018069010c0424b0411f372811e2918de5047cde6378915e35d4117017820a12f811e0458e323a881923ab411f0dc80f9045c13649d95aa24e81421d28dde43d8ca62d882523b988720478e1d022cdde021d566327811645e8dc9) (packedGroup 0 0x8006003807605a800a085901d003c16201d8dc5001c006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16054 : (runProg 6 (evenMask 217) (s16054,get4 s16054 0) p16054).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s30269 : Store4 := (N (N (N (N (N (L 3589 212283 3589 3589) (L 15966585309320 6415121812836382 15966585309320 15966585309320) (L 8318658068973708 8458431312731200 8318658068973708 8318658068973708) (L 28087851 49354764 28087851 28087851)) (N (L 26879528068 209251 26879528068 26879528068) (L 24340417173 24471694376 24340417173 24340417173) (L 6128983214411523140 28355620872 6128983214411523140 6128983214411523140) (L 12955629020815408 25279152176 12955629020815408 12955629020815408)) (N (L 22309397 44123688 22309397 22309397) (L 17071671 47753270 17071671 17071671) (L 32815693 16246160021542 32815693 32815693) (L 127609 16243074062378 127609 127609)) (N (L 84643 26220210230 84643 84643) (L 14112034373 8738942608244788 14112034373 14112034373) (L 61196997 11014210853896 61196997 61196997) (lf 205711))) (N (N (L 83603 209221 83603 83603) (L 62225073 33327476766 62225073 62225073) (L 8389164252632206 8954173621598272 8389164252632206 8389164252632206) (L 12815647313021004 7330463102296078 12815647313021004 12815647313021004)) (N (L 44906123 216433 44906123 44906123) (L 8470687271 6767928951204904 8470687271 8470687271) (L 126681 14521858541582 126681 126681) (L 30729779 54607952 30729779 30729779)) (N (L 41758343 47744566 41758343 41758343) (L 34141732534 27701320776 34141732534 34141732534) (L 12391577405141072 16795918985266 12391577405141072 12391577405141072) (L 32831083 13081980206130 32831083 32831083)) (N (L 85543 16518897262656 85543 85543) (L 31325522569 17341499877428 31325522569 31325522569) (L 62771943 16789062871048 62771943 62771943) (lf 220441))) (N (N (L 39131781 210255 39131781 39131781) (L 29655601 12528173214750 29655601 29655601) (L 21273161 8883531072729160 21273161 21273161) (L 122479 12941312149524 122479 122479)) (N (L 14177456166022 212349 14177456166022 14177456166022) (L 8668436843023510 8950596987555880 8668436843023510 8668436843023510) (L 49753 14526155098132 49753 49753) (L 6705727369736931380 8597240898675748 6705727369736931380 6705727369736931380)) (N (L 74459148 58769475 74459148 74459148) (L 25953925296 32266313806 25953925296 25953925296) (L 58983 108220 58983 58983) (L 26130208839772 64022584 26130208839772 26130208839772)) (N (L 14103629349 16520097620044 14103629349 14103629349) (L 5948486421909898250 8738942876680246 5948486421909898250 5948486421909898250) (L 15194165801 13494286059528 15194165801 15194165801) (lf 204069))) (N (N (L 52236935 212315 52236935 52236935) (L 16654588003474 8458289310373918 16654588003474 16654588003474) (L 32405562061 17486992433236 32405562061 32405562061) (L 17487022118118 16792824113172 17487022118118 17487022118118)) (N (L 18702447680520 12391424747550 18702447680520 18702447680520) (L 17068585 8954170400372776 17068585 17068585) (L 113307 114336 113307 113307) (L 33354359 12116922753062 33354359 33354359)) (N (L 25677346447 13426114986036 25677346447 25677346447) (L 27567426181 33887942776 27567426181 27567426181) (L 120483 55418960 120483 120483) (L 13449173914926142 8388200543854660 13449173914926142 13449173914926142)) (N (L 14107824649 17072546181216 14107824649 14107824649) (L 5984022775292528652 17479207790646 5984022775292528652 5984022775292528652) (L 31332864681 6273007517968396 31332864681 31332864681) (lf 201009)))) (N (N (N (L 69253 209815 69253 69253) (L 46487205 8737290388000798 46487205 46487205) (L 14918915599 16518473623616 14918915599 14918915599) (L 65920747 8317824282959884 65920747 65920747)) (N (L 26887656068 209257 26887656068 26887656068) (L 32932981413 27692932136 32932981413 32932981413) (L 45639 55382024 45639 45639) (L 32409246385 25279676466 32409246385 32409246385)) (N (L 47262354 12529536101416 47262354 47262354) (L 17062723127 33870641206 17062723127 17062723127) (L 66437853 55399466 66437853 66437853) (L 13237654830231608 12943198544944 13237654830231608 13237654830231608)) (N (L 84517 17068650459190 84517 84517) (L 14112033289 13768076595252 14112033289 14112033289) (L 62245541 11015016163336 62245541 62245541) (lf 218023))) (N (N (L 9703941 214345 9703941 9703941) (L 62212749 6767790170073118 62212749 62212749) (L 10892384841 8950876160432200 10892384841 10892384841) (L 66444011 49355790 66444011 66444011)) (N (L 6661 209269 6661 6661) (L 5588619561984091158 7893828866436136 5588619561984091158 5588619561984091158) (L 108183 28369296398 108183 108183) (L 8813030826419378 64045172 8813030826419378 8813030826419378)) (N (L 14953993 51216448 14953993 14953993) (L 98881 33338486856 98881 98881) (L 30257029793 28371355704 30257029793 30257029793) (L 66976507 32795846706 66976507 66976507)) (N (L 5299825683971458054 17343530989632 5299825683971458054 5299825683971458054) (L 8177645701663940 8881879120920628 8177645701663940 8177645701663940) (L 64872167 8174062599686152 64872167 64872167) (lf 217373))) (N (N (L 51718789 211285 51718789 51718789) (L 63275697 7050089782607902 63275697 63275697) (L 15192072777 8881882342146124 15192072777 15192072777) (L 17074804303 22855832596 17074804303 17074804303)) (N (L 3938825 221565 3938825 3938825) (L 8739122729 8950871865464872 8739122729 8739122729) (L 59093705 16795911120916 59093705 59093705) (L 33484564149 16789594468388 33484564149 33484564149)) (N (L 38141962252 63014512 38141962252 38141962252) (L 99907 58769492 99907 99907) (L 6381115388755739682 16383605267518 6381115388755739682 6381115388755739682) (L 34021431997 14320007159876 34021431997 34021431997)) (N (L 7661178377 17482178690124 7661178377 7661178377) (L 54367883 13768345030710 54367883 54367883) (L 6489413298765205544 25537051656 6489413298765205544 6489413298765205544) (lf 200999))) (N (N (L 43855495 207763 43855495 43855495) (L 15718443571 8880639217540126 15718443571 15718443571) (L 16520780028104 8882984538136672 16520780028104 16520780028104) (L 17486886587598 8599300335509524 17486886587598 17486886587598)) (N (L 9646159666096147 13426109218846 9646159666096147 9646159666096147) (L 5624718865320142888 27427641396 5624718865320142888 5624718865320142888) (L 108187 28369307684 108187 108187) (L 31254071 15965226037286 31254071 31254071)) (N (L 7824008820894862 15417364758580 7824008820894862 7824008820894862) (L 8036082504795268 7190143030029364 8036082504795268 8036082504795268) (L 28627557 60925544 28627557 28627557) (L 34291445439 31193092176 34291445439 34291445439)) (N (L 23800925833 17347424090208 23800925833 23800925833) (L 28105348749 8954172279420982 28105348749 28105348749) (L 33481396905 21511565324 33481396905 33481396905) (lf 199987)))) (N (N (N (L 99973 219457 99973 99973) (L 49632933 24469072926 49632933 49632933) (L 6020685853485730830 8459668263321664 6020685853485730830 6020685853485730830) (L 61707947 31712139276 61707947 61707947)) (N (L 19682827 207213 19682827 19682827) (L 16792832795812 33330098216 16792832795812 16792832795812) (L 61011 13487829714956 61011 61011) (L 32408720081 25550733374 32408720081 32408720081)) (N (L 77335 14044989790248 77335 77335) (L 33324575 27699223616 33324575 33324575) (L 48719 58548272 48719 48719) (L 33484826856 14318930272304 33484826856 33484826856)) (N (L 5263726380768838660 13769707917376 5263726380768838660 5263726380768838660) (L 5912387943877872648 14042954504244 5912387943877872648 5912387943877872648) (L 8601235784829092 19899885576 8601235784829092 8601235784829092) (lf 216337))) (N (N (L 18094597 203083 18094597 18094597) (L 16241463478412 12390734260254 16241463478412 16241463478412) (L 13040393801 15420031543368 13040393801 13040393801) (L 63298277 12116141563924 63298277 63298277)) (N (L 27417449604 214393 27417449604 27417449604) (L 25683650199 7190828614189096 25683650199 25683650199) (L 8670640303869078 55385102 8670640303869078 8670640303869078) (L 16807945813 22323153956 16807945813 16807945813)) (N (L 19253270423560 53577292 19253270423560 19253270423560) (L 42966744112 53520460 42966744112 42966744112) (L 15491736383648 31999188024 15491736383648 15491736383648) (L 66975467 49839160 66975467 66975467)) (N (L 15829951401634 15420057501768 15829951401634 15829951401634) (L 8177645701663880 8953347377258548 8177645701663880 8177645701663880) (L 60657319 8174200038640648 60657319 60657319) (lf 213279))) (N (N (L 10228231 218453 10228231 10228231) (L 14445107 8457464676646942 14445107 14445107) (L 28105874121 17482429016142 28105874121 28105874121) (L 34288819947 12251945788436 34288819947 34288819947)) (N (L 21241353 215423 21241353 21241353) (L 16255315497 17477328742440 16255315497 16255315497) (L 63069 55394360 63069 63069) (L 33484556981 25544391716 33484556981 33484556981)) (N (L 19666403081742 66123811 19666403081742 19666403081742) (L 101059 66649172 101059 101059) (L 117443 14527778299972 117443 117443) (L 17419646130364 16245763135568 17419646130364 17419646130364)) (N (L 6587435529 32241657923 6587435529 6587435529) (L 14649955909 7262023871666230 14649955909 14649955909) (L 33481412297 31174217736 33481412297 33481412297) (lf 208167))) (N (N (L 4613 217441 4613 4613) (L 7664323093 17338547087390 7664323093 7664323093) (L 43603 8954181137791096 43603 43603) (L 15195757105 31982672916 15195757105 15195757105)) (N (L 47003283 26213918750 47003283 47003283) (L 42176373802 32259498036 42176373802 42176373802) (L 113245 16246159497252 113245 113245) (L 66974455 25544916006 66974455 66974455)) (N (L 58802846 16518894116916 58802846 58802846) (L 20746823 8738255413472308 20746823 20746823) (L 30726757 16799551514734 30726757 30726757) (L 17557085600958 32810002536 17557085600958 17557085600958)) (N (L 31319216805 17487010528368 31319216805 31319216805) (L 31864494733 8880231464079424 31864494733 31864494733) (L 8741766846058664 22316862476 8741766846058664 8741766846058664) (lf 214325)))) (N (N (N (L 99975 200005 99975 99975) (L 49636005 27690310686 49636005 49636005) (L 32132404879 8882980243169344 32132404879 32132404879) (L 16806894181 14315163262990 16806894181 16806894181)) (N (L 53287563 209263 53287563 53287563) (L 16792832788628 6767791512250408 16792832788628 16792832788628) (L 6165082517612825622 36742668 6165082517612825622 6165082517612825622) (L 16593399697584 14319999819844 16593399697584 16593399697584)) (N (L 28183 17068646789160 28183 28183) (L 34276212407 33336389696 34276212407 34276212407) (L 114383 14526162962482 114383 114383) (L 33484296408 31184703536 33484296408 33484296408)) (N (L 30783394469 14182024780864 30783394469 30783394469) (L 31327621831 8739904680926260 31327621831 31327621831) (L 29150791 21510516744 29150791 29150791) (lf 213273))) (N (N (L 37032581 212301 37032581 37032581) (L 90673 8878852511131678 90673 90673) (L 25469519 17481623709768 25469519 25469519) (L 66444005 16376749153300 66444005 66444005)) (N (L 20725263 221561 20725263 20725263) (L 16930540709030 8738940997632040 16930540709030 16930540709030) (L 31765077 14523470733332 31765077 31765077) (L 16271067733 8174890991509540 16271067733 16271067733)) (N (L 19253279336456 43075 19253279336456 19253279336456) (L 25954187937 33876408396 25954187937 25954187937) (L 54885 31193921640 54885 54885) (L 13378667733375068 54566968 13378667733375068 13378667733375068)) (N (L 86569 17344202864712 86569 86569) (L 28088907 7190830493237302 28088907 28088907) (L 15194181193 8174887233413128 15194181193 15194181193) (lf 220447))) (N (N (L 18632199 214359 18632199 18632199) (L 32662973107 13765123805214 32662973107 32662973107) (L 32401366729 17347405463636 32401366729 32401366729) (L 34288819919 13488899518484 34288819919 34288819919)) (N (L 21258765 26213893662 21258765 21258765) (L 16257413685 8742239532539944 16257413685 16257413685) (L 12182189159523402 32804520052 12182189159523402 12182189159523402) (L 17075377129652 31718430756 17075377129652 17075377129652)) (N (L 25677872795 66649123 25677872795 25677872795) (L 11428729413 34150087776 11428729413 11428729413) (L 118467 15971293122640 118467 118467) (L 17418838718652 62486638 17418838718652 17418838718652)) (N (L 14103628297 33874049108 14103628297 14103628297) (L 10891856397 8880642438765622 10891856397 10891856397) (L 32407669449 12938357251084 32407669449 32407669449) (lf 204075))) (N (N (L 19157513 197987 19157513 19157513) (L 10844765592773652 8882975679766558 10844765592773652 10844765592773652) (L 124627 14519709476872 124627 124627) (L 15195218481 43597862 15195218481 15195218481)) (N (L 22293011 17339227109406 22293011 22293011) (L 66421437 25817546806 66421437 66421437) (L 49757 14523743888422 49757 49757) (L 64874167 31718955046 64874167 64874167)) (N (L 18979 13426115510326 18979 18979) (L 60661447 7190830224801844 60661447 60661447) (L 30722597 11013942417416 30722597 30722597) (lf 197891)) (N (L 15966585310372 17488084270200 15966585310372 15966585310372) (L 7754883078391948 8739768852584512 7754883078391948 7754883078391948) (L 29153899 23659044876 29153899 29153899) (lf 214327))))) (N (N (N (N (L 5639 219451 5639 5639) (L 87595 7048440515153950 87595 87595) (L 106063 8739906291539008 106063 106063) (L 62773995 25538100236 62773995 62773995)) (N (L 13766479907972 199017 13766479907972 13766479907972) (L 32930883237 25813876776 32930883237 32930883237) (L 6128138514200037396 28369293320 6128138514200037396 6128138514200037396) (L 12955628752379952 14317315465264 12955628752379952 12955628752379952)) (N (L 22309397 44074536 22309397 22309397) (L 17071647 30112530486 17071647 17071647) (L 47693 16383598976038 47693 47693) (L 16271594041 49370154 16271594041 16271594041)) (N (L 85667 15417615608867 85667 85667) (L 14114132549 8879680097648692 14114132549 14114132549) (L 61196965 6202225919532040 61196965 61196965) (lf 206083))) (N (N (L 99987 206151 99987 99987) (L 62218893 33864349726 62218893 62218893) (L 8389164252630158 7262026287585352 8389164252630158 8389164252630158) (L 12815647716460620 23659569166 12815647716460620 12815647716460620)) (N (L 53302923 218023 53302923 53302923) (L 7664848407 7049403930012712 7664848407 7664848407) (L 111255 14522126978062 111255 111255) (L 64349875 60899432 64349875 64349875)) (N (L 48053911 51211318 48053911 48053911) (L 17480567057566 52471880 17480567057566 17480567057566) (L 12391577405141072 55403570 12391577405141072 12391577405141072) (L 64123 15968198250546 64123 64123)) (N (L 10347921624810502 17068242825280 10347921624810502 10347921624810502) (L 31329723081 17478939355188 31329723081 31329723081) (L 64869095 42012680 64869095 64869095) (lf 211229))) (N (N (L 43326085 215375 43326085 43326085) (L 20905770115624 8738252460682270 20905770115624 20905770115624) (L 15192072781 8458432923343948 15192072781 15192072781) (L 17075330667 7329639273875476 17075330667 17075330667)) (N (L 27686409350 213919 27686409350 27686409350) (L 8739122741 14041343891496 8739122741 8739122741) (L 31765065 15971277393940 31765065 31765065) (L 6705586425683814452 23933772836 6705586425683814452 6705586425683814452)) (N (L 38141962252 58820192 38141962252 38141962252) (L 25953925280 33340059726 25953925280 25953925280) (L 58987 96351 58987 58987) (L 34023008957 15968469307454 34023008957 34023008957)) (N (L 7663276583 16520106008652 7663276583 7663276583) (L 54368971 8879680366084150 54368971 54368971) (L 6489413298765219880 14318919786504 6489413298765219880 6489413298765219880) (lf 207141))) (N (N (L 39657095 215387 39657095 39657095) (L 92725 8739764289181726 92725 92725) (L 32405562057 17350626701396 32405562057 32405562057) (L 16524813913294 49358868 16524813913294 16524813913294)) (N (L 18702447679496 13424498599966 18702447679496 18702447679496) (L 16257413673 24474840116 16257413673 16257413673) (L 128735 14522132745252 128735 128735) (L 31780455 8174891259944998 31780455 31780455)) (N (L 25677344399 14044992935988 25677344399 25677344399) (L 30789700229 34156379256 30789700229 30789700229) (L 124611 16248990390376 124611 124611) (L 13449173378055230 27968708676 13449173378055230 13449173378055230)) (N (L 23800925861 17347405463587 23800925861 23800925861) (L 5984585725245949964 8741141899952182 5984585725245949964 5984585725245949964) (L 33483510473 7328538688497676 33483510473 33483510473) (lf 203057)))) (N (N (N (L 71301 211265 71301 71301) (L 49636011 8878027877404702 49636011 49636011) (L 6020685853485732934 17068231534656 6020685853485732934 6020685853485732934) (L 62772939 27954028556 62772939 62772939)) (N (L 11278859 199021 11278859 11278859) (L 32932981397 44083240 32932981397 32932981397) (L 61017 14519710525452 61017 61017) (L 32409244369 46743602 32409244369 32409244369)) (N (L 24198325380 13424769657896 24198325380 24198325380) (L 17062723103 34139077686 17062723103 17062723103) (L 66435789 14523746509872 66435789 66435789) (L 6777679273082794040 25279098928 6777679273082794040 6777679273082794040)) (N (L 10277415441155076 17341778556982 10277415441155076 10277415441155076) (L 14114132489 8458017385254964 14114132489 14114132489) (L 64342725 10188750858248 64342725 64342725) (lf 220075))) (N (N (L 18092549 216393 18092549 18092549) (L 62225037 7049265148880926 62225037 62225037) (L 13040393805 14183077813320 13040393805 13040393805) (L 62248653 27954552846 62248653 62248653)) (N (L 39437 203659 39437 39437) (L 5588619149531696150 8878991292263464 5588619149531696150 5588619149531696150) (L 126663 14525348215822 126663 126663) (L 125557 6203878945082404 125557 125557)) (N (L 14952969 52512328 14952969 14952969) (L 8740696625 33875359816 8740696625 8740696625) (L 30255981217 28374507576 30255981217 30255981217) (L 66451187 25550683192 66451187 66451187)) (N (L 24606232199 14045667956808 24606232199 24606232199) (L 7614145052117128 8952247865622580 7614145052117128 7614145052117128) (L 62770887 22047377416 62770887 62770887) (lf 218397))) (N (N (L 51726981 212309 51726981 51726981) (L 32397157033 7190827272011806 32397157033 32397157033) (L 25469513 8883531609600076 25469513 25469513) (L 17074802255 12114506833940 17074802255 17074802255)) (N (L 12852749 210303 12852749 12852749) (L 17068599 15415736576040 17068599 17068599) (L 65389273 55388180 65389273 65389273) (L 34021435061 43020324 34021435061 34021435061)) (N (L 81439 65073187 81439 81439) (L 35395 62971988 35395 35395) (L 118501 16795922131006 118501 118501) (L 34021423805 15969274613828 34021423805 34021423805)) (N (L 14107824679 15420862808142 14107824679 14107824679) (L 8247326714725514 7895067696074806 8247326714725514 8247326714725514) (L 6489413298764681256 7331836686534664 6489413298764681256 6489413298764681256) (lf 202023))) (N (N (L 52252295 211297 52252295 52252295) (L 7126927893 15414394398750 7126927893 7126927893) (L 16522794081484 8883534293954656 16522794081484 16522794081484) (L 123505 27956125716 123505 123505)) (N (L 40708755 13770109259806 40708755 40708755) (L 16541227 27696077876 16541227 16541227) (L 128715 14525353983012 128715 128715) (L 33353319 43544614 33353319 33353319)) (N (L 7824008685366414 15417347180084 7824008685366414 7824008685366414) (L 15694935983236 7260511774731316 15694935983236 15694935983236) (L 30724709 16386966215788 30724709 30724709) (L 34291441343 8390126299830352 34291441343 34291441343)) (N (L 31319216807 17484863044704 31319216807 31319216807) (L 27567950477 13769687208000 27567950477 27567950477) (L 8742248285587656 14315162738700 8742248285587656 8742248285587656) (lf 202035)))) (N (N (N (L 71303 220481 71303 71303) (L 44911245 25811255326 44911245 44911245) (L 32132931275 8741143242129472 32132931275 32132931275) (L 8812479994762410 19901458446 8812479994762410 8812479994762410)) (N (L 37558923 209261 37558923 37558923) (L 16792832795796 33866971176 16792832795796 16792832795796) (L 60999 14312463441932 60999 60999) (L 32408720049 32798490740 32408720049 32408720049)) (N (L 11795 26216540200 11795 11795) (L 17062194719 50374720 17062194719 17062194719) (L 65119 28366630962 65119 65119) (L 33484826840 49373232 33484826840 33484826840)) (N (L 10280715586651140 13770118172736 10280715586651140 10280715586651140) (L 5912387943877871624 8739767241971764 5912387943877871624 5912387943877871624) (L 118375 11428943645704 118375 118375) (lf 220433))) (N (N (L 9710085 206155 9710085 9710085) (L 16243075667084 7893690085304350 16243075667084 16243075667084) (L 15187877449 16519547365448 15187877449 15187877449) (L 34020383437 21513662484 34020383437 34020383437)) (N (L 73231 215971 73231 73231) (L 33201942195 13216710164520 33201942195 33201942195) (L 111193 28361959444 111193 111193) (L 16808995429 12942121653284 16808995429 16808995429)) (N (L 19253279337492 54101582 19253279337492 19253279337492) (L 21998972989488 30118297676 21998972989488 21998972989488) (L 15491736379552 32804497464 15491736379552 15491736379552) (L 17488635880682 14319978842168 17488635880682 17488635880682)) (N (L 15828072088710 16519560749128 15828072088710 15828072088710) (L 8177645701662856 8883528388374580 8177645701662856 8177645701662856) (L 8671741968485542 22315813896 8671741968485542 8671741968485542) (lf 215327))) (N (N (L 18616839 221525 18616839 18616839) (L 30174771 8738939655454750 30174771 30174771) (L 30253883085 8882982122217550 30253883085 30253883085) (L 32409245391 8597238751192084 32409245391 32409245391)) (N (L 21258767 217471 21258767 21258767) (L 31748663 8459665042096168 31748663 31748663) (L 48715 28371402820 48715 48715) (L 34021427893 26349701156 34021427893 34021427893)) (N (L 10069198377856014 66143868 10069198377856014 10069198377856014) (L 102083 32271032416 102083 102083) (L 117411 15971289976900 117411 117411) (L 17419646122172 54622288 17419646122172 17419646122172)) (N (L 14105727525 32263430228 14105727525 14105727525) (L 10354461197 7895342573983798 10354461197 10354461197) (L 33481412265 31979527176 33481412265 33481412265) (lf 197931))) (N (N (L 21001 218465 21001 21001) (L 15718443557 17475986565150 15718443557 15718443557) (L 58963 9639002118152 58963 58963) (L 15195755057 32787982356 15195755057 15195755057)) (N (L 7400970914441363 15419376713758 7400970914441363 7400970914441363) (L 21594306536490 33333243956 21594306536490 21594306536490) (L 25475669 16383598451748 25475669 25475669) (L 65400551 26350225446 65400551 65400551)) (N (L 30115185310 17066632212532 30115185310 30115185310) (L 5876288089845695494 8878992902876212 5876288089845695494 5876288089845695494) (L 28625477 62498414 28625477 28625477) (lf 17557083503806)) (N (L 31317117577 17350626701347 31317117577 31317117577) (L 29715958413 8950600208781376 29715958413 29715958413) (L 8742248285573288 22853735436 8742248285573288 8742248285573288) (lf 219445)))) (N (N (N (L 75403 202053 75403 75403) (L 46484109 41461790 46484109 46484109) (L 32132402831 8953348987871296 32132402831 32132402831) (L 16806894157 42015758 16806894157 16806894157)) (N (L 40705675 211313 40705675 40705675) (L 93751 12392076437544 93751 93751) (L 111315 36748812 111315 111315) (L 16593399685296 51462212 16593399685296 16593399685296)) (N (L 14433815 17343524698152 14433815 14433815) (L 34276212383 33873262656 34276212383 34276212383) (L 130783 15971285258290 130783 130783) (L 128635 25279623218 128635 128635)) (N (L 47532677 25812576320 47532677 47532677) (L 31327621829 15417347188788 31327621829 31327621829) (L 29150759 25274945544 29150759 29150759) (lf 214297))) (N (N (L 39129733 215373 39129733 39129733) (L 17064489 8949221255833630 17064489 17064489) (L 29663823 8881881805275208 29663823 29663823) (L 62245581 42018836 62245581 62245581)) (N (L 27824823947 199555 27824823947 27824823947) (L 16930540709014 8879678487035944 16930540709014 16930540709014) (L 45653 14523739169812 45653 45653) (L 16271059509 23665336356 16271059509 16271059509)) (N (L 41760403 99924 41760403 41760403) (L 25954181793 34144844876 25954181793 25954181793) (L 58981 31999228014 58981 58981) (L 26130210416748 60870712 26130210416748 26130210416748)) (N (L 6587436581 17481641819208 6587436581 6587436581) (L 20223499 7261199237939254 20223499 20223499) (L 16270021221 23657996296 16270021221 16270021221) (lf 198949))) (N (N (L 37556871 218455 37556871 37556871) (L 12531150963858 7895064474849310 12531150963858 12531150963858) (L 32405562063 17484844941396 32405562063 32405562063) (L 34288293583 14313536385044 34288293583 34288293583)) (N (L 21258761 33337176099 21258761 21258761) (L 14969385 8882977021943848 14969385 14969385) (L 113363 82003 113363 113363) (L 17350255036596 31986867236 17350255036596 17350255036596)) (N (L 21650812559 66684542 21650812559 21650812559) (L 5840188786643076100 33348972656 5840188786643076100 5840188786643076100) (L 118435 16383609986128 118435 118435) (L 130687 64059508 130687 130687)) (N (L 7663276553 34134096980 7663276553 7663276553) (L 14651005453 15417615624246 14651005453 14651005453) (L 32407669417 7328126371634188 32407669417 32407669417) (lf 207147))) (N (N (L 27022135943 200035 27022135943 27022135943) (L 25414690469 8883525435584542 25414690469 25414690469) (L 108179 28361953288 108179 108179) (L 12955629021876304 25277579306 12955629021876304 12955629021876304)) (N (L 10757 17343522076702 10757 10757) (L 66419381 26891292726 66419381 66419381) (L 24422989 28363485222 24422989 24422989) (L 66973415 25277526058 66973415 66973415)) (N (L 20003 13770115551286 20003 20003) (L 54365831 7261198969503796 54365831 54365831) (L 26511909 6202088480577544 26511909 26511909) (lf 199555)) (N (L 8174891678910600 17488621141116 8174891678910600 8174891678910600) (L 8317833031813260 8880506341988416 8317833031813260 8317833031813260) (L 28628555 23927481356 28628555 28628555) (lf 220471))))) (N (N (N (N (L 9735 220475 9735 9735) (L 20492642436106 7189178004557854 20492642436106 20492642436106) (L 14919441935 8880643780942912 14919441935 14919441935) (L 65919723 8316999649232908 65919723 65919723)) (N (L 13766479907972 201065 13766479907972 13766479907972) (L 32930883221 26887622696 32930883221 32930883221) (L 6128983214411523092 14527762571272 6128983214411523092 6128983214411523092) (L 32409246441 16791216646192 32409246441 32409246441)) (N (L 24198325380 51204136 24198325380 24198325380) (L 33325631 32260022326 33325631 33325631) (L 64093 16795915839526 64093 64093) (L 16271069753 25545964586 16271069753 16271069753)) (N (L 87715 15417615615542 87715 87715) (L 10890807817 8950048842350644 10890807817 10890807817) (L 64346853 12938356202504 64346853 64346853) (lf 208131))) (N (N (L 6836920372497540 211273 6836920372497540 6836920372497540) (L 49629837 34132786206 49629837 49629837) (L 8389164117101710 7895344989902920 8389164117101710 8389164117101710) (L 34020383467 37253134 34020383467 34020383467)) (N (L 72205 199029 72205 72205) (L 15986880039 7190141419416616 15986880039 15986880039) (L 108231 14523737596942 108231 108231) (L 64874163 61948012 64874163 64874163)) (N (L 48049799 50364451 48049799 48049799) (L 34141732510 30117249096 34141732510 34141732510) (L 24202299619416 55408696 24202299619416 24202299619416) (L 33355379 16243076159538 33355379 33355379)) (N (L 10351222039006754 17068653080640 10351222039006754 10351222039006754) (L 31327621769 8459666652708916 31327621769 31327621769) (L 61198023 5851894024521736 61198023 61198023) (lf 212253))) (N (N (L 51714693 216399 51714693 51714693) (L 50684585 8878989950086174 50684585 50684585) (L 25469517 17069842147404 25469517 25469517) (L 17075330663 8596276678510612 17075330663 17075330663)) (N (L 27690344074 215421 27690344074 27690344074) (L 14970421 7895340694935592 14970421 14970421) (L 45641 16246155302932 45641 45641) (L 6705727163172169780 25275953188 6705727163172169780 6705727163172169780)) (N (L 74496020 62971939 74496020 74496020) (L 25953919136 33876932686 25953919136 25953919136) (L 54851 114364 54851 54851) (L 34023004861 16243347216446 34023004861 34023004861)) (N (L 6587436553 17069861826636 6587436553 6587436553) (L 61709003 8950049110786102 61709003 61709003) (L 6489131342348980264 15968187240456 6489131342348980264 6489131342348980264) (lf 208165))) (N (N (L 43851399 218459 43851399 43851399) (L 7664330277 8880501778585630 7664330277 7664330277) (L 8459670569720008 17488066179156 8459670569720008 8459670569720008) (L 17487022118094 25540197396 17487022118094 17487022118094)) (N (L 6040083 12528863702046 6040083 6040083) (L 31752761 25817022516 31752761 31752761) (L 108235 14523743364132 108235 108235) (L 31780407 23665860646 31780407 31780407)) (N (L 7821947101064334 24201963572 7821947101064334 7821947101064334) (L 15695473642178 34157427836 15695473642178 15695473642178) (L 8530729332999330 16386429344872 8530729332999330 8530729332999330) (L 6885977045520137278 31189946436 6885977045520137278 6885977045520137278)) (N (L 22726658697 17347415701600 22726658697 22726658697) (L 5984586550283113484 8952248134058038 5984586550283113484 5984586550283113484) (L 33483510441 19900934156 33483510441 33483510441) (lf 208177)))) (N (N (N (L 75397 213313 75397 75397) (L 46487181 8948396622106654 46487181 46487181) (L 6020121941324106766 17343110490176 6020121941324106766 6020121941324106766) (L 62772907 8319473550413836 62772907 62772907)) (N (L 19667467 200045 19667467 19667467) (L 32930876053 30108860456 32930876053 32930876053) (L 45591 28361955340 45591 45591) (L 32409244337 49365048 32409244337 32409244337)) (N (L 24198325380 13426111840296 24198325380 24198325380) (L 16543263 26893914176 16543263 16543263) (L 33881701068 16246162642992 33881701068 33881701068) (L 13237654827085880 15966568214576 13237654827085880 13237654827085880)) (N (L 10280715587439138 17343528368182 10280715587439138 10280715587439138) (L 5912387943877872708 8739492364062772 5912387943877872708 5912387943877872708) (L 64342693 12939161511944 64342693 64342693) (lf 222127))) (N (N (L 5511685 218441 5511685 5511685) (L 12942928595084 7190002638284830 12942928595084 12942928595084) (L 15187877453 8458432386473032 15187877453 15187877453) (L 34020383461 8600948797657102 34020383461 34020383461)) (N (L 53811851 211321 53811851 53811851) (L 5588619561984085014 8949360036965416 5588619561984085014 5588619561984085014) (L 102039 16383592684558 102039 102039) (L 16808995443 11429459545124 16808995443 16808995443)) (N (L 23360021 52528712 23360021 23360021) (L 21998972989488 34143796296 21998972989488 21998972989488) (L 15491736383696 31193878584 15491736383696 15491736383696) (L 66451179 32798468152 66451179 66451179)) (N (L 31052354215 26886318152 31052354215 31052354215) (L 8177095005538440 8742241143152692 8177095005538440 8177095005538440) (L 62770855 6203875186985992 62770855 62770855) (lf 220445))) (N (N (L 69127 214357 69127 69127) (L 32262677160 7261196016713758 32262677160 32262677160) (L 29663817 16520352671822 29663817 29663817) (L 12886153900119142 12942922768404 12886153900119142 12886153900119142)) (N (L 21241357 211867 21241357 21241357) (L 16257413687 16515252398120 16257413687 16257413687) (L 65385161 28363538470 65385161 65385161) (L 34022484709 16792828307492 34022484709 34022484709)) (N (L 19666394950670 65095288 19666394950670 19666394950670) (L 36419 65073236 36419 36419) (L 120549 55409726 120549 120549) (L 34019326653 51476548 34019326653 34019326653)) (N (L 14103629321 30115938388 14103629321 14103629321) (L 105037 8880230121902134 105037 105037) (L 33483510503 8176261622958088 33483510503 33483510503) (lf 204071))) (N (N (L 70153 213345 70153 70153) (L 15717393957 16513910220830 15717393957 15717393957) (L 16522794081480 8954177916565600 16522794081480 16522794081480) (L 15195757161 31177363476 15195757161 15195757161)) (N (L 47000211 14044987168798 47000211 47000211) (L 42176379954 47228980 42176379954 42176379954) (L 128667 14527769911332 128667 128667) (L 33353271 13081977060390 33353271 33353271)) (N (L 30249665183 15419382480948 30249665183 30249665183) (L 15695472854148 12531126004788 15695472854148 15695472854148) (L 27576901 16799283079276 27576901 27576901) (L 34290392767 31729965136 34290392767 34290392767)) (N (L 31317118601 17074693664880 31317118601 31317118601) (L 31864494789 8458018995867712 31864494789 31864494789) (L 8742248285587624 42014732 8742248285587624 8742248285587624) (lf 205107)))) (N (N (N (L 75399 222127 75399 75399) (L 62225067 26885001246 62225067 62225067) (L 28105870991 8881880731533376 28105870991 28105870991) (L 121453 12116139991054 121453 121453)) (N (L 40704651 197999 40704651 40704651) (L 16791892478100 34135407656 16791892478100 16791892478100) (L 36375 16236615345676 36375 36375) (L 32407659185 96416 32407659185 32407659185)) (N (L 15895 15415736567336 15895 15895) (L 11197297584794654 30115151936 11197297584794654 11197297584794654) (L 48671 28369314866 48671 48671) (L 17144231350488 26352846896 17144231350488 17144231350488)) (N (L 47534757 14044585826368 47534757 47534757) (L 31325523653 8950873476077620 31325523653 31325523653) (L 29151847 12116138418184 29151847 29151847) (lf 212243))) (N (N (L 18098693 209227 18098693 18098693) (L 16243074091148 8456640042919966 16243074091148 16243074091148) (L 21274185 17069305276488 21274185 21274185) (L 66446061 25274951700 66446061 66446061)) (N (L 20717067 217465 20717067 20717067) (L 25683644055 7894516061208616 25683644055 25683644055) (L 25473621 14521860114452 25473621 25473621) (L 16808995413 22860026916 16808995413 16808995413)) (N (L 9857679020795912 43043 9857679020795912 9857679020795912) (L 42966741040 32265789516 42966741040 42966741040) (L 15491735330976 108088 15491735330976 15491735330976) (L 129661 51415096 129661 129661)) (N (L 8104935117636742 16519569137736 8104935117636742 8104935117636742) (L 104011 8953897133076532 104011 104011) (L 119401 12112896221192 119401 119401) (lf 217375))) (N (N (L 10231303 210263 10231303 10231303) (L 5516420680164066322 8879677144858654 5516420680164066322 5516420680164066322) (L 32401366733 8883531878035534 32401366733 32401366733) (L 34288819943 23929578516 34288819943 34288819943)) (N (L 12851721 219519 12851721 12851721) (L 8739121705 8881877510307880 8739121705 8739121705) (L 42571 31730778220 42571 42571) (L 17350658483428 27960320036 17350658483428 17350658483428)) (N (L 21650814615 66123843 21650814615 21650814615) (L 104131 33344778336 104131 104131) (L 120551 16795923703876 120551 120551) (L 17419644025020 60913768 17419644025020 17419644025020)) (N (L 7661177353 33337176148 7661177353 7661177353) (L 14649955853 14180661894198 14649955853 14649955853) (L 31333388969 11014211902476 31333388969 31333388969) (lf 199979))) (N (N (L 37385 220075 37385 37385) (L 15718443541 8881876168130590 15718443541 15718443541) (L 42515 14518635730952 42515 42515) (L 15195230801 25276006436 15195230801 15195230801)) (N (L 76309 16518888349726 76309 76309) (L 50690741 33870116916 50690741 50690741) (L 25475661 16795915315236 25475661 25475661) (L 65400503 27960844326 65400503 65400503)) (N (L 30115185310 17068649934900 30115185310 30115185310) (L 54366919 8949361647578164 54366919 54366919) (L 28625445 64071284 28625445 28625445) (lf 17556546632894)) (N (L 31319216777 17350626701379 31319216777 31319216777) (L 31863442061 7262025213843520 31863442061 31863442061) (L 8742248285049000 12942920671244 8742248285049000 8742248285049000) (lf 210231)))) (N (N (N (L 83595 204101 83595 83595) (L 62218917 30106239006 62218917 62218917) (L 8389164252632262 8883529998987328 8389164252632262 8389164252632262) (L 12815647716463716 22048950286 12815647716463716 12815647716463716)) (N (L 44899979 213361 44899979 44899979) (L 8470687283 8738116363905064 8470687283 8470687283) (L 114393 14519711049742 114393 114393) (L 16593398636720 16245755795536 16593398636720 16593398636720)) (N (L 41758355 47269428 41758355 41758355) (L 34275683999 34141699136 34275683999 34275683999) (L 114335 16246163167282 114335 114335) (L 33356411 16791473516594 33356411 33356411)) (N (L 60123813 26222831680 60123813 60123813) (L 28104297097 16516863010868 28104297097 28104297097) (L 31247911 14315161690120 31247911 31247911) (lf 217369))) (N (N (L 43324037 216397 43324037 43324037) (L 15183667753 7049402587835422 15183667753 15183667753) (L 13040392777 8952250549977160 13040392777 13040392777) (L 66443981 6274108103346196 66443981 66443981)) (N (L 27824823943 201607 27824823943 27824823943) (L 16929599868054 8950047231737896 16929599868054 16929599868054) (L 25473609 28358766612 25473609 25473609) (L 16807938645 12254093272100 16807938645 16807938645)) (N (L 41760395 58769443 41760395 41760395) (L 25953657505 54044750 25953657505 25953657505) (L 51779 32804534388 51779 51779) (L 26130210416732 61921336 26130210416732 26130210416732)) (N (L 7661178405 27423189068 7661178405 7661178405) (L 28089931 13218589212726 28089931 28089931) (L 16270021193 15961199505416 16270021193 16270021193) (lf 199973))) (N (N (L 39654023 221527 39654023 39654023) (L 16654588274338 8880226900676638 16654588274338 16654588274338) (L 30253882057 17074673999956 30253882057 30253882057) (L 34288291535 16787446984724 34288291535 34288291535)) (N (L 18702438766600 13422887981086 18702438766600 18702438766600) (L 16255314473 8953345766645800 16255314473 16255314473) (L 113355 108192 113355 113355) (L 17350658476212 32792176676 17350658476212 17350658476212)) (N (L 25677872791 12531146714164 25677872791 25677872791) (L 5840189336935760900 33885845616 5840189336935760900 5840189336935760900) (L 124651 16795926849616 124651 124651) (L 13449173917031518 31993683006 13449173917031518 13449173917031518)) (N (L 14107828777 34142485588 14107828777 14107828777) (L 14649952781 17066889357366 14649952781 14649952781) (L 33481411273 19095624716 33481411273 33481411273) (lf 208171))) (N (N (L 27022135941 202083 27022135941 27022135941) (L 25414690453 8954169058195486 25414690453 25414690453) (L 15726848581 14523467587592 15726848581 15726848581) (L 12955629021876272 44646442 12955629021876272 12955629021876272)) (N (L 27157 17480961031198 27157 27157) (L 33873296052 27428165686 33873296052 33873296052) (L 32815701 28369308710 32815701 32815701) (L 66973367 44593194 66973367 66973367)) (N (L 22051 14044993460278 22051 22051) (L 8106588688450694 13218320777268 8106588688450694 8106588688450694) (L 62247653 12938087766024 62247653 62247653) (lf 201987)) (N (L 15965644998792 22590017566 15965644998792 15965644998792) (L 8318658068976780 8950875086690368 8318658068976780 8318658068976780) (L 28628523 36728844 28628523 28628523) (lf 205113))))) (N (N (N (N (L 4650039322884967428 205119 4650039322884967428 4650039322884967428) (L 31451858058 7892865451577374 31451858058 31451858058) (L 14918915655 15418957801536 14918915655 14918915655) (L 62248619 26343409676 62248619 62248619)) (N (L 26887656070 202089 26887656070 26887656070) (L 25414683285 27424495656 25414683285 25414683285) (L 45651 16246152157192 45651 45651) (L 32409246417 46219312 32409246417 32409246417)) (N (L 39134340 12392097146920 39134340 39134340) (L 8740695583 33333768246 8740695583 8740695583) (L 59095757 55397414 59095757 59095757) (L 13237654830239832 27961892906 13237654830239832 13237654830239832)) (N (L 91811 15419383005238 91811 91811) (L 14116229701 7191379980619828 14116229701 14116229701) (L 62245573 19094576136 62245573 62245573) (lf 209815))) (N (N (L 68101 213321 68101 68101) (L 62225061 6415946446563358 62225061 62225061) (L 107089 8458294947518536 107089 107089) (L 63298283 14318921359374 63298283 63298283)) (N (L 6667 205173 6667 6667) (L 8470160935 12529515392040 8470160935 8470160935) (L 126675 28357193742 126675 126675) (L 65922739 62472302 65922739 65922739)) (N (L 12528190825606 50415168 12528190825606 12528190825606) (L 34141465758 32264740936 34141465758 34141465758) (L 24202299617360 28369779768 24202299617360 24202299617360) (L 65147 49374258 65147 65147)) (N (L 10351220159693830 17343120734272 10351220159693830 10351220159693830) (L 31329718921 8741141631516724 31329718921 31329718921) (L 61197991 6203737748031496 61197991 61197991) (lf 215325))) (N (N (L 43330181 221519 43330181 43330181) (L 63267497 8949358694788126 63267497 63267497) (L 29663821 17344721102924 29663821 29663821) (L 17075330639 22050523156 17075330639 17075330639)) (N (L 27690344070 219517 27690344070 27690344070) (L 16255315509 8458290652551208 16255315509 16255315509) (L 62041 16383594257428 62041 62041) (L 34022484723 15964957601828 34022484723 34022484723)) (N (L 74496012 62971971 74496012 74496012) (L 25953394848 34145369166 25953394848 25953394848) (L 58915 16246166313022 58915 58915) (L 34021432029 49903678 34021432029 34021432029)) (N (L 14105727527 17344739735628 14105727527 14105727527) (L 61710027 7191380249055286 61710027 61710027) (L 6489412817325690920 49352712 6489412817325690920 6489412817325690920) (lf 197927))) (N (N (L 52240007 221531 52240007 52240007) (L 7664330261 14177440668702 7664330261 7664330261) (L 15421268400328 17488603052116 15421268400328 15421268400328) (L 17487022116046 26345506836 17487022116046 17487022116046)) (N (L 13380115 13424767036446 13380115 13380115) (L 31748649 26890768436 31748649 31748649) (L 128723 28362960932 128723 128723) (L 33353331 12943195923494 33353331 33353331)) (N (L 7824008820896918 26219685940 7824008820896918 7824008820896918) (L 14045668541572 6767930561817652 14045668541572 14045668541572) (L 117349 16798746208360 117349 117349) (L 34291445487 31726819396 34291445487 34291445487)) (N (L 31317118629 17347405463619 31317118629 31317118629) (L 5984586550283110412 8883528656810038 5984586550283110412 5984586550283110412) (L 32407655081 12116139466764 32407655081 32407655081) (lf 197939)))) (N (N (N (L 83589 215361 83589 83589) (L 62218923 24200636446 62218923 62218923) (L 6020685853485732878 17480549967936 6020685853485732878 6020685853485732878) (L 65918635 31175266316 65918635 65918635)) (N (L 11279883 203117 11279883 11279883) (L 12943601780884 32256352296 12943601780884 12943601780884) (L 42567 14523737072652 42567 42567) (L 32409232049 81976 32409232049 32409232049)) (N (L 47262340 13770111881256 47262340 47262340) (L 33324599 27430787136 33324599 33324599) (L 49759 55402544 49759 49759) (L 17144231350488 46166064 17144231350488 17144231350488)) (N (L 10280713976038404 17480967322678 10280713976038404 10280713976038404) (L 5911824443228325896 7262023603230772 5911824443228325896 5911824443228325896) (L 60132005 8384069322156040 60132005 60132005) (lf 211217))) (N (N (L 9705989 221513 9705989 9705989) (L 16243075667108 7260371382986782 16243075667108 16243075667108) (L 21274189 8880644854684744 21274189 21274189) (L 32408718029 11291507836948 32408718029 32408718029)) (N (L 53811845 213369 53811845 53811845) (L 25683650215 7050091124785192 25683650215 25683650215) (L 126615 16795909548046 126615 126615) (L 16271074901 8174203796737060 16271074901 16271074901)) (N (L 19248975456264 53560908 19248975456264 19248975456264) (L 42966744120 27702369356 42966744120 42966744120) (L 7931769028452512 31730751544 7931769028452512 7931769028452512) (L 66975475 96312 66975475 66975475)) (N (L 12529537205382 26894706760 12529537205382 12529537205382) (L 8177644761352328 8882978632556596 8177644761352328 8177644761352328) (L 64868007 11425701448712 64868007 64868007) (lf 210207))) (N (N (L 3936775 217429 3936775 3936775) (L 91699 13215367987230 91699 91699) (L 29672017 17344989538382 29672017 29672017) (L 12885191691914318 23661142036 12885191691914318 12885191691914318)) (N (L 12852745 213375 12852745 12852745) (L 14970409 17339889264680 14970409 14970409) (L 47691 28366684210 47691 47691) (L 34022484661 49367076 34022484661 34022484661)) (N (L 19666403081750 65111672 19666403081750 19666403081750) (L 38467 66123860 38467 38467) (L 124645 58555454 124645 124645) (L 17419646130396 15970885226576 17419646130396 17419646130396)) (N (L 7663276581 32241657891 7663276581 7663276581) (L 10891859525 8950598866604086 10891859525 10891859525) (L 32407670441 27952979976 32407670441 32407670441) (lf 207143))) (N (N (L 4615 215393 4615 4615) (L 15717393941 17063668131870 15717393941 15717393941) (L 16522794080456 8883536441438320 16522794080456 16522794080456) (L 15195757137 31714236436 15195757137 15195757137)) (N (L 47001235 21918951454 47001235 47001235) (L 42176379946 30112006196 42176379946 42176379946) (L 8811378329097370 15971281588260 8811378329097370 8811378329097370) (L 65400563 49368102 65400563 65400563)) (N (L 50414238 16516876394548 50414238 50414238) (L 101959 7893830477048884 101959 101959) (L 27576869 61974124 27576869 27576869) (L 17557085609182 31736256616 17557085609182 17557085609182)) (N (L 23800924809 17349571573872 23800924809 23800924809) (L 28105345677 8739493974675520 28105345677 28105345677) (L 8460291869348008 22048425996 8460291869348008 8460291869348008) (lf 208179)))) (N (N (N (L 83591 198981 83591 83591) (L 62215821 27421874206 62215821 62215821) (L 32132931215 8742242753765440 32132931215 32132931215) (L 16806894187 25274948622 16806894187 16806894187)) (N (L 44898955 205711 44898955 44898955) (L 8597930391455892 6415947788740648 8597930391455892 8597930391455892) (L 60951 16795909023756 60951 60951) (L 16593399697616 49889342 16593399697616 16593399697616)) (N (L 11783 16515252389416 11783 11783) (L 25954184863 32262643776 25954184863 25954184863) (L 115423 14525357653042 115423 115423) (L 33484820696 27963465776 33484820696 33484820696)) (N (L 60117669 14044996081728 60117669 60117669) (L 27030030985 14180393458740 27030030985 27030030985) (L 27577895 12253577372680 27577895 27577895) (lf 211225))) (N (N (L 18106885 211277 18106885 18106885) (L 16243075664012 8738115021727774 16243075664012 16243075664012) (L 15192072783 17344184232008 15192072783 15192072783) (L 63298253 16239310198804 63298253 63298253)) (N (L 8134151 219513 8134151 8134151) (L 13081309170838 8457466018824232 13081309170838 13081309170838) (L 23374409 14522128550932 23374409 23374409) (L 16808995381 12116654317604 16808995381 16808995381)) (N (L 19253279337480 83540 19253279337480 19253279337480) (L 25954187953 33339535436 25954187953 25954187953) (L 52837 28371417156 52837 52837) (L 16809519725 16383181627448 16809519725 16809519725)) (N (L 15829951136902 17069324955720 15829951136902 15829951136902) (L 20748875 7050093003833398 20748875 20748875) (L 16270021223 12942919622664 16270021223 16270021223) (lf 218399))) (N (N (L 10235399 213335 10235399 10235399) (L 24609384083 8950045889560606 24609384083 24609384083) (L 30253883081 17072526508116 30253883081 30253883081) (L 32409243343 25271758868 32409243343 32409243343)) (N (L 21240329 221567 21240329 21240329) (L 17068597 8952246255009832 17068597 17068597) (L 63051 31999213678 63051 63051) (L 17350658483380 31181557796 17350658483380 17350658483380)) (N (L 21650814607 66160252 21650814607 21650814607) (L 100933 33881651296 100933 100933) (L 124647 55412804 124647 124647) (L 8918858818762940 61962348 8918858818762940 8918858818762940)) (N (L 14107824677 33865660500 14107824677 14107824677) (L 14651005509 7895480012938294 14651005509 14651005509) (L 33483510501 6202226456402956 33483510501 33483510501) (lf 203051))) (N (N (L 19157513 221537 19157513 19157513) (L 15717386773 8952244912832542 15717386773 15717386773) (L 108227 14518904167432 108227 108227) (L 15195230769 43073572 15195230769 15195230769)) (N (L 10771 17068644167710 10771 10771) (L 34007775925 34138553396 34007775925 34007775925) (L 32817757 55396388 32817757 32817757) (L 66973427 31182082086 66973427 66973427)) (N (L 58818721 17343527843892 58818721 58818721) (L 60658375 7050092735397940 60658375 60658375) (L 30722629 5005819820644360 30722629 30722629) (lf 8989227831901374)) (N (L 12117354301576 17350645315704 12117354301576 12117354301576) (L 8318658068976836 14044565116992 8318658068976836 8318658068976836) (L 120427 7330462833860620 120427 120427) (lf 213303)))) (N (N (N (L 99979 206149 99979 99979) (L 49635981 32253730846 49635981 49635981) (L 7825252091006094 8953898743689280 7825252091006094 7825252091006094) (L 12814822679300172 12942921195534 12814822679300172 12814822679300172)) (N (L 53288587 215409 53288587 53288587) (L 7664854567 8949222598010920 7664854567 7664854567) (L 111303 28361956366 111303 111303) (L 16593130201264 16795511613520 16593130201264 16593130201264)) (N (L 48049811 51210292 48049811 48049811) (L 25819966622 27432884296 25819966622 25819966622) (L 115297 16383602121778 115297 115297) (L 32831091 46690354 32831091 32831091)) (N (L 8034428933981316 15419385626688 8034428933981316 8034428933981316) (L 31329718981 17066620921908 31329718981 31329718981) (L 27037223 15964429144072 27037223 27037223) (lf 218393))) (N (N (L 51712645 218445 51712645 51712645) (L 29647401 7190140077239326 29647401 29647401) (L 15187876425 8882981316911176 15187876425 15187876425) (L 8882986311862476 11289873106964 8882986311862476 8882986311862476)) (N (L 21243958406 211325 21243958406 21243958406) (L 16930540702870 13766465982504 16930540702870 16930540702870) (L 31769177 28369299476 31769177 31769177) (L 16807930421 12943195399204 16807930421 16807930421)) (N (L 21247108234 58803808 21247108234 21247108234) (L 13288409751712 30118821966 13288409751712 13288409751712) (L 54887 96339 54887 54887) (L 26130210412636 62446648 26130210412636 26130210412636)) (N (L 5513169417 27431577676 5513169417 5513169417) (L 20747787 7894517940256822 20747787 20747787) (L 16270021161 35680264 16270021161 16270021161) (lf 202021))) (N (N (L 43848327 210267 43848327 43848327) (L 16654319568018 8950595645378590 16654319568018 16654319568018) (L 32401365705 17349552955476 32401365705 32401365705) (L 8953355324476622 38826004 8953355324476622 8953355324476622)) (N (L 18702447680524 51199006 18702447680524 18702447680524) (L 31748661 8953895522463784 31748661 31748661) (L 128733 82015 128733 128733) (L 126583 12942122177574 126583 126583)) (N (L 25677872783 13424772803636 25677872783 25677872783) (L 30789702341 34154282096 30789702341 30789702341) (L 120515 54568528 120515 120515) (L 13449173917023294 8177094309748804 13449173917023294 13449173917023294)) (N (L 14105727497 16522790363232 14105727497 14105727497) (L 5984586550283113540 17341768312886 5984586550283113540 5984586550283113540) (L 33481411241 11015017211916 33481411241 33481411241) (lf 198961))) (N (N (L 22584560772 207203 22584560772 22584560772) (L 32932981427 24203257896 32932981427 32932981427) (L 15725791765 14523736024072 15725791765 15725791765) (L 12955629021863984 23664291888 12955629021863984 12955629021863984)) (N (L 43541 44060707 43541 43541) (L 97855 27696602166 97855 97855) (L 47701 14525354507302 47701 47701) (L 64868023 15968196153386 64868023 64868023)) (N (L 26147 24470399030 26147 26147) (L 102985 8457467629436980 102985 102985) (L 64344805 18826139656 64344805 64344805) (lf 203659)) (N (L 15966585310344 6344753068134430 15966585310344 15966585310344) (L 8318657665534092 14182004071488 8318657665534092 8318657665534092) (L 29152811 14318920835084 29152811 29152811) (lf 210235))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (q (packedGroup 6 0x28388c229660832eba0822b2616b07e8289859c92a098616303a8261820cc4a3968e9d80ece3a188828a80ea081857e03a46560cf38ea0ce7bb615b25e889629160cb27ca0c9855c49e15d6153832822a43b829e3dcd02a3dc614f7469d261399ce9852cf661548ff34598ff1851c9f2260a0ca099a143437a13f4598f3584ecde63778ac9833df1a8336137461918239f60d324c8f2e46690a9830c612830a0d1813e04e46560fb28d86360b389da3b84f5f83e8f5d84cc82e331612f3988e5e2b260eb23c8e5e3544f6f3dba0ea198612b43a90e512dc1da12d61270a2a1233d28f31810c22a810829d847df22099411308aa0ad043c10e0048111846ca123a9606f2eba06d454cb422be9151845cd923688ac9841cde228d8d8e3668e52841611307fa07b238a079843ce4639e610b1289e41841cede840cca232a8ac983fc58a15460f3289a0f183ed19a4356083289a08183dcdbe38b60f329290d6466a0833d7919682060bf289a0bd821ca0a821608f25d88e28234ff740a8ff583bc65e439a0eb43a9021839c99a2f18e2d838d0d6837d19a46560db0648285835ca163198ea9834ca2637686123af60cf2898dda1898ebd821c61682160cb2608a49831cebe830d196466901619760bf27ba04a825918224591864368a4982ece4628a8236128861a17690024618f620a7607f28ba07d82dc6ea1d860b3461918182bca2a181829d82ad0a243a918e39e60a705580ea6bc60a3425a09f461904d426d166426609b238896a2429f667bc60972898e3a8128ebe824d182461919d823c90a099a08b42591863cc60872898e3a81291824618f62467a0830a7892e3af607f265a05d81ec90a42691663d3828981dcb423b7607339e8a4a7d2df4a460606f3788a362e68aca3988ca23b7606b3638d9a2b2606743a8f6d818df4e0a24f4b4618f49817ca12298605b43990ea45b60571839ef6197a0533d7a04f4669015812ce3a39e60477bda0430a2a03f3d7a03b4668f450c7c06e0c76037172898e09b4b632d88b5e258603337e8ee180bd16e3cfd0ea3cf602b2be8bd9809c79a30f602353f85ea541600b1508b36802601f2668961142c30e142601b2ffa0113eacb4e0f59fd13e3c0aa0bc8f8e0d38a6e29f831a801a0113e3c2f23e38f9245d917a3dd8faa0c68a728044f1324f89423c460172d08cc1142c1da1429f91804c11e102463f0af863d803cdea2668bd238a600b0bc837a0d260073e98f75800c01205f503f434903d7ffdfca3dd5ffb2fe8c417fcccda7fc5ff718186025135fcf3de9fce1215ff32fc8c397dbcafe2f751533428bdd3c3c0927db4e333c39151388ce222508e31443d1564435fef3eb8efe7e24ef33bc800d7fac2c605f5fe73398b857f8d1564474fcf1a58aee23f86b93d0d1763f34f1b3c68f413accfd64558fad3a8cea226f8eb11b6c6a21b65fdf03589617f6cb422f75fd72d08bd9453d12e4534f0330e84867f391193bdc1ce35082fe40b903a3bd8f023f3914e12a85a63615f9f2fe82fa7e75fd303283657f3d17a3f05f9f04587ba30f91163bd9f9d449cf0e4495fcb45d8f8d7f1c3020258b1e0cf4f974458c3d3bfcefe3e551032a48f0e4405fc31a980ce20d8b561be5fbf1219fbb3e391763ef5fb7092857d7eccf927ebd17a3ea4fdb3c08fd97eac6a20258b1e1b45fa71a880962c786d53e9d1763e94fd345e8fd1200c2fe002809a12a85360da47f720089ba1fd5fa345590357e7cfa61025f9b4478f7f4558f7d7e5caea01983257e4cd4612f50fb3bf90fa2a45f8f3e991764455f8b0be80aa0d3418f4668f5d062c18a009818d621cd461418db1611d886611984e2179859611c88e21d9845621c89a220886a6215f870288b2e0d355b356d95b235a95997e0c1462775f7f3518afe36a505704e8c0e1034f1745891664074f1328b8a563b789d620e426b45a916e3c48f164158f3e1c8892a09a4beb45190552f9cbea2a58be56d4c38e0dd9b517deca2e2658a617ceca2e229878620f473f28c9f391cac73e1ca89617ddcc1a3315f733b68cc91d9df6a32f427b7c482d609e80491d6c76624f87597dbc6a22c586d97dacc1630489dd7d9d0da2e5d1864254b932e58a6e2e45f6327f89067d7c2867d6d09a7d5d1663d35f5327c82862919f4f3d29f4b46190d91f0c76e1f05f471e488497d0c99228b88ae7cd89ba2965f3f28c86ea1e188a220f5f3b1ba88457cdc6ea28b88ae20f5f3328b88ba2838a596cbc7861fb5b276cc9b2614f9b2d7cbcd4e12f5f2b6d69b6a0e59b71333cc1a1034ccb3338aaa3325f2709b9f233d7919a3cb5f1f3af9f1b3db90ea46a5f172ca8bfe3275f1308e82760b55f0f2bf8bd57c2c15606f5ef728a9ef57c1cc5231c8ac97c0c4a21545eff12884f17bec98e1698e117bdc60e7bb5ef3287896a2798a495e0def25e0858a5c05ef316b85965b85eef08d829d290ca1e227898229341332608a4104ac12a04c89dd7bac2f20c75ee70208161) (packedGroup 6 0x43a90593bed1563be50bb45e90b940cd17a40c4f7b45e8f79433d17a446507b45190793c8d1463c85067459906542bd1664584fe34598fe141ad18641a41d346181d141cd18641c501346690ad3ffd19a3ff4f0b4048f09432d01244c50c74049111410d012410478343487811b9d0d21b9500f44b900d3fed12e3fe4a9345d8a913bcd1763bc50c345d91292a4d0f22a450bf43f8a9142ed0f62a449b343389b142dd0c626c50b343289b142bd0be26c506b43089b124cd0ba24c506742c8931418d0b624c504742b89311e0d0661e04f2b41887813c2d06a1e046e741186e5074cf2a074400f3c2800d3becefa003634f370a2098d2cb2e0d4c2f60d4634708d829f28a829d8d0c982291ca1e2914ec72898ec57becdca7be607728da07512dc30e12d605f28da05d3f3c06a3f3601b0bea0197f4c3067f450570c29055621cb1a6215f930c39f917d1ca327d15f2f0c39f2d333c30a333433f0c0833d1b2c6a21b246d71a886d5354c8f235441e723d81e50dac3060da436f0c1836d299ca2e2994a6328b8a61297ca2e2974a5b28b8a590d9c3060d943630c183610d7c3060d747971aa87951b3c6a21b346d31a886d120fca3220f4a6b28b8a691bec6a61be440f0c2840d210ca32210483b28c8839211ca32211484b28c88493bbca363bb4edf28d8edd3b9ca363b944bf0c384bd130c30e13044bb0c384b90b4ca3a0b442cb28e82c90b3ca3a0b34ee328d8ee13baca363ba5fe32649fe18cfce52867633b18ca1dd83acdee83a4fab0c18fa97ccc9927cc5f1328e9f111b0c6c21fc63373988e5e32aa06e8458e210b5ca3a0b561431bb896104cc2322608a1e09ba14204c63331e187f98cbc99a2f18e1d8cad15a384632701c80fd81dcdf681d6323394a0318c7ca321ba8961762c4ea13b9d898c6d0023d8631709185758c4c59e08ca08d7f8ca2e28388ba29750377f890358c3ca0a0a262f735fa2f541fd0ea41f616f428918d827ca2e85b471f1b887c21c7a09e41c630b2c18bdd8c1cde23898e2e364a06d8c0e0a21c660cb287a0c98bfe1c238561db2638a0a87662fb04d827d8bdca0a8944a4b2878a4981cce4681c620708aa2058bcc26e80b8e198bbc7868baca0e22987ed15ccdc238e8a0a35b857239e62e728a822a0a762e327f91818b7c98a03c9f258b6ce5a3958ac98b5c9c22768ead414d166414490723881fe0a29f5a2415eef7bb8e218b4c0f2170a2c916ac5aa7974f373cd9166407865d8b3e2661964f5b40a8f598b2c9fe07fa127849825d8b1ca1286c62c33658da684061d32898e4e87451974668a264658ebd8afca2e8174fd74558fd58aee05a38662b73d3a13e09762b346691968a862af0559afd8aacdea8a9cd9e38962a33938a261878dda3af629f27ca0f3393862283c891a2459f1d8a6ce4e187a1858a5cd9e3886293168a28f3728e1980cca3a18ea0318a2c8e22416287055828d8a0c1562229c1589fe23619a627b07e89fe35da08d89dca2e0b78a6189cc9fe89bc1fe82361cf28aa1cd89ac92e38662673d29019898c6e21c861f7281a1f581ec9fe81e625f164847a199625b0c08521895ce2e2d28961894c20681e624f3788e25892c2060a24f0700390d23c1624727ca15328aa151890cafa2b2623f08a82657bbcd0a3a85137039826d189ca2a1899eed428d0ea4284f2740a8f25420d19a420427344d8d01097c272246825d44de0de44d623b268828988dc26688ce13e407622f23889720818d7627f890988ac15621781bd450d1464506227251895e38962232858c663a7621f2858e9d867ca363788ee1312cea23128e257cac9768674c5b77183c27ca4c4b3168c4a84e50e743990ea4088669881ce46370a205460c1fe0a245733848572460621b181822a814c65e814a0ad885e0b2406621328281fa883e16a8488265882ce4e881c6227c7ca267c75f5728181563cd9f560a162038708e11831ca2683161db23881fe87661ff35ba07187ecb7a1c8495b256895615d61f7055828587ccd563a861ef1e189dd863ca1e27b8e3a863509727e909587ac20627f8d7681e4573461915d15bc56e2578571879cf5643a918d425ce3a37088e225c8d6a42561e33918d6e39e617785d8e0d7c7df1e0a761df37ea1a728da1a5876cd6a24261d7282898e35aa111874cdc2182a0c5873c29e8148665872c82e06261c72898dc21828e4e1208ebe813e04e19850972429096428918643a915e467918e3838eba3368e71870cb964576073287897e27ba07186fc5523fbc5da3fb900346190013fad19a3fa61bb4578e11456e0de45650ab46690aa24c61b737b8df62b261b328b88c62648a59409d02a40961af469908b451908986ac1fe35aa08d869ce523b861a303a826d867c1fe09960cf28a86268335f03372858e7c0619b17b868d865c97e27c8a49864ca1e3728e4e187a18f3afa0e2292618b180865d861c4a21766183261a17f2de8e1985ecb4e2f76177249872185ccdea389616f)) (q (packedGroup 6 0x429818e3d6a0da40a654b2848996955639382c8e79864c22a7d7a1da86481928e44f0b9528f45003c15605386b6410800d046c69683789fe2388e4e0a190123ae806204687a63c265df04e80493cad0fa3ca4f0b3238c863c265db2be8ea1975def2974d0da973cf4a8b865cb2be8e21971cb6a11c8d05970c6368cf65bf44080de00365b307fa5b196ecc361f265b735aa07196cc5a686e65af07fa5a196ad0da3d2a30d969cf4a0a265a38c3a59f7d3a0c9966c1fe27f861a45d659790a8821964c58a823658f26e8a59962c5ee367868295ee57a3a86587162826544dc5ce44d658342b9ef995fc58a12882661548fea3cb657b3498e2195dc07e1b665731aa89dd95bc4961a0656b1ab87f1959d0ee3c981c1958c9e6291655f32c8839956cf5e7bc65573948de28cf8ede19ca24e38b8eaa954cd9a3638b4294b654f35fa10d952c18e92065472d0a12d950c0ea2dea02d94fcee23baa24e38b8e62397a53b2d08afe2b265372c28db194ccb0a94bcc062b2652b2f48e2d949c2960b8652305c81b9947c17240a651b437a13e4358fea08c826609b81ea03685260ff849e0d08555945c63284b8ee1944c3a278741330398131943d0423e2650b03989ee04c650732e8cb62b264ef3b78ee232085fe93b8821940d05a46364ff1ac9ecd93ec206731636b08da36993dc90242787cd7d4df521f264f341f91a9870e1c238364ef4238f720a864eb41991a1939cf460639082922e48a40a622b88a8ce21f264e32c586c9402c5da402919145ccf7245c64df84a8a49936c58e38464d71ba88398ddcf4a82ca375934c9ae1f264cf84aa341932c76e40464c702286cd930c08a2c586d592fc1720a864bb1b8a09992dcbca38b64b32f28e218e2e38a24264af1b58b0e1fe64ab032836d911e4463ab64a72578e2d6cbc8aa6cb4f972a48f95928cbf6404649f3788e2d926ce52925cde23b74f0b3c2800d2efcbbe2b263ab41490ae8ea4b1f2c786d9924c51e7df8531923d08a438648b24a8819921c84e2916483186a34591fcc8e208892a40a647b02f83f191dcf4a0a16473255884991bc2321699f2991ac63a0b364672d08cc5880e2022426463188a2e5917e16e39c50632898232376906246a8eb9916c81686b8eb9915c22a05c82620a6e13e0a6645325782cd8efc8b28ef61671b881728598299856e15a242616741487211c9c7261c888fe859644f27e820235f8909912c24637e863a15d644727587fd910c14a1ff643f1f2907a3d4643b02d810190dce3a906cdc29066433040802a082642f3558e2590ad08a3da64278b689dd908ce3a3ae641f16f826624b8e11906cc8e3ae641705981b9904c07e01c87f5903c9d61fea40b1fb808a1b5640788ba403822825d37ccdf212c8d518ffc9ae3ae46270638625834e0d2098478f1e38ca620e63fb467a0b2865457326385be15c63f72fc8ad22e2a3f330f90ce44263ef38ea3eb3708eb980be3b680ba28d8f9c07604063e300d82098f7cafe7c3a3db2ab8da9828c72682889010a6cf660a663d78eda02e7be63d33bc8f7533fcc2a33f63cf393a3cb3708ebd8f1c6ae1fd63c37da88321e5628f169a28d8efc6ea20f63bb08c858a09b63b708c85a609b63b3370a18d8ebc07e1b363ab35aa1772dea1758e9cce61c863a32658a697d8c24a7d863938e490918e7c9962965f5f28281fe7d7a1d98e6c22a40a63972798d6a7bc9f677d989013a2ce8a277639306390298e3e0e2292638b2e590da29247bf1aca28a1ef909f41e909d8e1d0da291630327d86b28c0a28987ec6e287e638308e80498dfcdc28dece3a3af637788e8e798dccc3633f60132668bd2804875d8dbcb6a38a4dbb1e1883936bcdba2a78dad86ec97635a89fa242a08e2e5892e86e636b393861a7c763672919f6624241e708e81e58d8cb5a0db635f3df9ee98d6cf0642f635737e8ee18d4cb021b4626b3368815894e13e42b898e89a9f29865ca0a843619326381fe876a15b82282617edc3567ed61472de8725844e05a293609b1db8815820c502810c3ce15e603b27ca341804c95638a5ff32f487597e5cb021b25f871ba875104cc59e04c5f6308f80497d4d08241b5b532e6a0810a6ca220a6519b27fa251461ca0a80e517b287a14545dca2a810516727fa1113bdc4d23bd426b2628269200c306200427b28e8279458c8e27d851572879f51451c9e6826513325fa19144bca0a85a512b287a1590c7caf60c7511b282a049444ca1e86550ff2b49ff143dc2f680450f30e29b5143ac39a7e150d30bc9f950a8ca2a0a843470bd8345293ca1e29344ab0bf84a90d3c2f60d3434b0bd8349102c2fa10246b71a586b51aec6961ae431b0bc83190c9c2f20c9481b2888819242c8e2242490323889013afca263af502b28a82990a9ca2a0a94ec32898ec13aeca263ae4ecb2898ec9208ca2220848172888815207ca2220743230bc83210c5c2f20c5500b40a900942cd0ea42c506343a90613d5d0ea3d5505b) (packedGroup 6 0x37d85f239485ba3aa8aa63a3a33e31aa02a3e3984676f8eaa77f9e0a1539d660e092124859f05611c5f21759e8d3a3c3060da80327c14aa7122868116ec5ba12785f28698df637b89562508e523b9a33e2848a162a98e8e0ca83360ce86da715a102941a2fe23587526119ea5715c5ba3a3832a17ca1a637da33e8ce80320da868212484128bf9dfe76a9dda795853e7155dab1759dbe77d854e715c3964854f8f10e86813a3c5ba12785f23e38e8e1484f8f17c849e16ea1a63948ee63a88da63e3a77e306846a020851d3e3c5f23948ee63e3939711792e711b92df306a6e94b4d2d24b7936a22193554b7c89221e93854b4d3be4d888664e552bb4c0a4824784f8f16e85f23a88da61278aa63948ee6869848a1248f8e11a8c1a333803e86d4f8f8cea1a637d83628cf85f28bf85ba3a88da628586da28484c637b89562508e523b9841a058803e049a50623587523e3520f25aa3653e3d8462359e727b49e0e76a9dea71583ae3e34aa7285803a00783020c2a25a3a3887f058846916ec5f28698dee36fa33e8ce887e2788a1216e8aa636c8ea231a8682122a7ae4b992ba4b4920e16892dd9ebc302127a68116ec5ba17c9e8d16ec5f216e9e871759e0577fde861759dfd519cf2643b45bb17c868217c887e2858a1226e8e523b9a1a637d8dee255895e250a33e122841e1248cce7dda2fe3a88026005803e04e8d5636c8b1609e883e21388de1d780da8cfa1a68ce847221f8a1628489e236f94661288a12278a33e16e97ba760896a4665467571a7ae78e946a51985a24ff67af9208f6a3c895d29eac15607145a3168a2b99e9c8a629667a32de9ea98bfe5da2f645bb540960258285ba2df8d76081a2fd21fc5f28cf887d989e6263d8679f1289e3d9e6c61a50767971759df99e4df4e0a363873d2a3859e3c5d673e678b1329ced9e1c39a75562bb25f8b7e8ae8a499e0e59e85a5e3b51b84a25215d835d384a25f15d7b16985be5715c7b75e9e3a76084ea71e5e3b13984e27295d7b78e9ca213b9d799dfc01e008a1b592acb5a92a677b25f8a499ddc81e9dcc99e291676f27a8a459dac17a05d80499d9c08a9d8c126058675f04b81619d6c8ce9d5cd3e20b8d319d4cab22af8cc585fca9a331611325f8892844a17d155c2f60bf85559d3c9ee291674b3da908a3d98a2a05c86e241989aa20667473d88156281a475950c98e950674326b881593cc76e32387ca93c8eb99cfdf063aa673b848a30d9cdc4ba353cd4e3528ee19ccc012058672f1e480499cae1b63ba65bb04981851dcc88e96e40a726a876e1dc90aa42f80a61b9672778b81aa70567232e290c63e2655b1fb89d68886347956a345816defa816a0c90b4c1660b4671f8a894e59c6cdda863631b8c685d90b3c27608e82cd8e2c9e68e2671794386b5079c276079608f07ea08d9c4ca169c3cc7a3aa670b25a9155003c1520034fe788b82063f9670708ca6399c0c82e23566ff04ba6fb01c81619bdc1fa73166f3117a6ef11ba6eb04b840d9b9cc6a3aa66a725ca1e994de22e5a86383080a6a589ac9d63b9608f27fa08d21fe1a63948dee3a9a5363aa4243090a3811efc87e1dba26a1ef66e39b4973d9b7d7ce35f96e17c0e29a400919e8a84fef128861a3fb9f019b6cdae73964539148a6283ec942251a0f9914c9c226f8636914a6d718d8ee19b4c1fa71d66cf263a13e8ed6663283a6618bfc9728bf89099b2c1fe71d66c72de9d4589bc9fe08ca26d9b0cc2a39f66bf31a8ea19aecc369adce4639f66b326488c629a66af26380ea8ed659703687557c0c2367c06593080a5910a9e5960a964f727d86b293d5f031869f019aad0b246366a727ea08d82ae0aa24266a325da2f5415c45a415846d3f9cfe67bf57d33728dc25f4669f18786225086457583861a510611f08aa11e8b9409302486d91d1c0ea91547331d18732258669b2d28b46258669726098ad9a4cb1a36c668f41c87c99a2c9f61f2909e24265db2bfa5d99a1c2fa0c766837ad9e4e1369d9d99fc9e6227a61b9868a4599eca3a28d864d99dc23209966731aca28985be16e812666f384a05a291659327ea59199ac8b62996667122846d3fdcff646b4fe74288fe5998c8c2299665f2648a61996d15a8a866575b88d6a5b9632b372a32a8a86653282828d993dbaa6c081aa70a664b227a341991c93e296664395d875198fc58a884663b07e917998dd12630f663330fa62f7e3840998acfa6102658707ea585903e2c628488c2319a40e8355b2f3199b2d989cf4a0a366238768e3a35aa0a9987cdea839661b46590d5985cf564016613173a60f039825d087ca1631987ed084c21e0068211982c9fe981e0627bc66037caa5ce3cc5157222815645565ff2668bc61d4659308c8d7e96463373788ee28cd8ee9317c6be31787ed97ecb4e0db65f7865a0b23d865f3005810197bcdc2882c22a88265eb265a171836c22a25d81fe27fa0d9979c19634065e31dba5574048f45836e15a2429092))) (q (q (packedGroup 6 0x2c6833da50c6225ac693f2c28da9a4ec5a637290ae3fc9efa154a937355849e14969331bd8849a4bce523aa66ef1178e5a9bb647b91e8401a4ac0ea5e669277d2a10da48cdae72e691f1248681a46c6321a04c4f3138ac991ee47a040691718c8685905c0da90564db372a4d97d9c0be041487b21e86b27d98a45a44c84221286ea237690f35a8d6e5ce690b02f836da41c302147690335d8909885e21619868ff004801605f68fb26488ae82d68f71db817240aa42a20668f33558531873c60687368ef39fa4d3268a4d139dcd6e30d8e75a3ac98e1728e198bcc98e8bc68e72e78bb684b5e8b3728dc25e257075c18d6e35a96f95c1d70635d9819792c32a0fb5e037a29e021759e49a38c6a623b8961a37de6a79e87ba6fe68db0c3830615e68d725388f212f8579a34c7621d58b021b668cf02d807204168cb23889f641a51cf14c851e35184c1472d1ca473804947cd1f247d8049825c60a82568c73708e4e323a459825cdc227d8d6a82568c326488ae297667327da6719c8c3a69c845a337285a18e0cd7e8e066bb280a6b98a1ca068a1658708ca58544dc98e44d63d7263a3d580bc98e80b4aa717a8aa5483c9e64835d9b13a9d999a5c98e9a5639725aa3958a3c98e8a363b7263a3b5074c8ea07447831a787811b9c69a1b968bf17ba8a1484cb4248467a7283a7a515ac0d215a646b265a24d913c24691a431f25da44d0bcc2f20c750972899095914c2da91468bb284a39da2dce4e182a3c9a2cc49e178840611984f611861ab282a1a9952e54a81f68af323a7423b0672f1769006400a066467a8858f0cf6e0a84ee721188421bda72d37bcdf637ba12e8408ee504fc9de04fa3c11cbc0c21cb86f9a2ac5321478d4636a48173938815a29d2521809245a28cd9e3a8689f26089764e660ab35fa0a9a26d19e82c8e7193cc85a93c62eb1a886aa8ba5ee335a9ee1a25c5ea1a36893265a88f2838a61a22ce662775c8b71e9cba1329c89a1bccc22125b4b32392b5485c9ea48545bb16e93bd43cdb4aa1b90f275783a26d868871888ebe24b829da20c4962f283fda1fc62292f687b22a821f1a886aa08768771a886aa2858c661ff655f1aa86a6957687331a85f63a8686f6d29b7275c837e77165ff1a886a697f6793279a792958686b80e9f4e85a6867091857da18c32a1228401811c20627fa0458b3e2ce8b8685f18c84c1a16c48a0cf653f4e493761ac93b98c0c32a1484c0b8d98c7e3028edd1efc6e2281898a1ac81fe8a2a30242490821ef645f27ea45e2426373223a3717e1c8b27e14bbf2e98bbd459c9764594e832658de294f4e7739d89a23a06857832a0e28a8665b263a65a8a3556755c956635a9575a14d2a64ab8ac9309cc262b250eb0bd90e9a13c0be03f68271948a3628e864aa099a9d9ece0069ec684b2d38361a10c3daa1068471d281050dacb4e0da5f9f2b99f9da10cb4e02f8369a0fcbfa102683b414a2618bcc22a8bc68372d68361a0cd43e05c9681a0bd42605c9621a0acbf230f682728d8a3a181860a512682302f8365a07c0be0d7681b02fa8172d383659fce7f26a2636b376a369a04dffe9f7680f19285759f4c0a29f4680b3e9a8072fea48da00c3d29ffc0be9fecb5a0d967f715083499fcc5ea670ca2e28e82ea670411f04784090d4c0a20d467ef1f8a7019facbfe10267232b78ce62caa7220c667e7339a7e32ca8b899f7c0aa9f467db54a86224fe67d702a834d9f4cb360d367cf3158ac99f2c0aa2cb834d9f1c13a33367c338b8e262e6a115958c96a95867bf05c95119eed0c63e867b72d69fd19ecc05e0c55d9b1389d999ebc99a04267870149ee99dfcaea99ba74f7e68c3d9bacb2a2b7a72299b61333018b5a343a13199bc05e7ba65231ce9fa993dca6e29f8c3d923c116102537b4df937a012456b2578ede3b88b5a15a836d909c0729d863673018c7d896dc7673b84e274761b732b86f220e6003285a425791c7422c0807e1b55e0f217a52177fc90a7d6a1f577dc96e93d5dcf2be8b0a3875dbf25ea74d75fc91224a9b5b2918f5e0a7481721b8c8e6d68eba2458926291a48e2055b5b46991aa422a12a2058912291487f27ca0ee29246d301f8b021d086d1153e1a637b85f26d6887e011854e8ce84c27935b5b17ca1a637d8e523b9a33e6d69d7e8bf8d1a1a05b5b6d69d7f0c28302007803a17c848a117845a31e81616d6c5f2153830e0c0920275f9b5a0c1830e0e09dcd6d6c30e7915b4f2c38b163a85b4b6d383a60e383be6d25b4f6d383b20e09b596d3e7866d35d67800816121fc5f28698df637b887e7c18ea236985f2153a33a7595dab01d8109759e736793588714c81da130487f15385f28698dee3948ee68cfa33a86d8c063068eaa3a88a166219e4e1308036006887d621d8867935c5700580360835847004802a083521725f888699b5213342a02904dc2ae04d817d3a3c332369852116ed3c22de9361153c5f239485ba3aa854e1078681153e33a8698dee) (packedGroup 6 0x281815640a908e3d88f6a41c8f2288a6b3b1c486b5992c60e08d8f6d439c482439a649a9cc1fe8474f5f9208f5ea9c6a9b27c9131a26c9ee25f8dc28dfa61aa2691a233aaa99aacc1fe45d6953841aab12e8cbba2e8a12d9dcc9ee8d0642bace90d690a667316ba219308c97ea5449a725ba671051cc22051411b2898119029c9a60294727262872577fc9fe77f63ab25ba3a9907c98e907674b21aa74998fc23298f60a325ba0a1945cdfa945615b25da1591c7c8521c747bf21687bd616c89e225985991ce4723ba5d7f188817221ca87e75fa771ad9c9263b2692727ba926a996b631418d4636d6887837818e393a885a5ec6165a8642b05c8872ad88a4e26789120a8a42aa5e68ef04ea8ed423c172423881d9ddcee217f817221ca77624689120a96b6321ca342ace90d58e4e39240651974659015ad7cb1a36d6987119a9861166b5b3798e2dad5c0222b2557f03a957dad4cba238b6b4f1aa86a21ff5c4338e8e7d6eddbb606a9c41a2bea8a3604ec73b18926a2b69331e1a931ad2c9ee27998c509bc0e609b6b472278131820cdea1488e223898b06251899a15ea08285e64cf93391a909bc59e09b6b432c587edacfc03200f86a605f883dacec18e92f690325fa901851c6b28516b370ca9529accc9ee8786b2f227969595cc8ee95c61cf08a85ca8736b2b2278a4dac9cb563316b232a88ac636c6b1f31988be1fb69070c3a905ac6c78621064db35da4d9a40c9e6a406b1723d88f21306b132f3875187bca3287b69afa6b90dd91fc17291f62bb173a2b9ac3c0daa18617703aa17533fcc8233f51033569101ac2cd6a3836b071e188a29356b0303a81c19dccf6a063908a435a77220667773b78ee232085fe9dd82a1abfc87227a8a46435a48b06390829226afb37e86323ba648b1db817292267773da818e42290d69dd61c387089091bcc6f22586af79a68bd983ae0ea84062932dfa2918b0ce52aaca2c23b76af307f8909abbc14a0a0627b08a85be89e6aeb00780420826ae717da9a51e9c7a6a324def37b8ee1ab8cb0e1b6553316f85ce54c6adf0238219ab6c662405a0dea2d6ad77f2834d7c3e076a839f0e3a748932248a4dab4c93e20f6acf0ffa0820fb64df4328fa1408e4de4086acb6d19cee0df9cf1160c30e0c18581ab1d01a3d2a239ab0e05e250a1a5aafc1fa8476abb0e2a7d1aaddb4e1b66ab3394a221aabc9be3b86aab39189fa8e46aa70528291aa8c082083508f4238f7240a61e78798e7daa7c61a8546a9b42b8e0d7c9c22a7c9902982ac9fa82a615327ba151aa5c662899828daa4d672595aa8f05586b245864af92b87f1aa2ca924526a871929d2daa0c60621f60af05c9689072c1ca073a0ada9fcade0c96a7b7549d463829d1da9dc48219868ef032817d3dbcf6e0a74f133c48cb222d89ba26f883a2558edd92ecc362828156223828e3d48f5a41e9192a3b631b214a4b982be31a82b6a7325faa65a9be3c25b56217391a21639e63c312081728f06a6b2298a5da99c9ee2924eb312a8eb21026a63194aa5f17e9d29a96e1e60a364e705c876e939828da95ca0605584820a3aa53899866990fc15690fa285a64cb7aa646a471acaa45a93cf264296a4b0ca852da91c97227d8901a90d6a632c967da8fdbf26dd8192711614337fa141a8ecb0e1b26a373698d962b26a3316ca1d1a8bc99222b8a59a8ac48219a47c321787c1a78cb7a8a3690f35a95d95d7e9e2a43975da89c9921ba88ae1d556cf16f85a65b3664322b86ea264a642a3e6a2312096b9a87d01e1994f1332c88b699a8f1229668f728aa8f5a86c91e41a6a1737e8edda3dc76e05c885ea3d902a247906a3d860ab080a0a9a84cdca1668e11a83cafa2f56a0b1dba8c9a81c5322c2a8a9a80cd6a39e69ff372898e405901e3fa90ae84f85527be84de09969fb394a6e5a7dc40611669f31db9082404891e82669ef1038461a7ac086a5169e7172a219402d00a84369e3a438d7662f69df2a88ab22f6688b2b18abe1aaa889a76caa22ac8bd5a1bcab21a98abe1aaa86d880c97288069d7049a9d302d817da73c48a1a369cb1ce87361008b1f0258b1da71c6ce1b29faa01f8b0210069c33438edda6fc0ea6d169bb41990b55b9c5be16996e5a6dc08e0cf62f3039a2f1a6cc74a2f969af07aa939179c2fa0bf85e5a6ac1eaa69c32a14c58876218521a68c12605f699f07684bd0d7c35e0d880d22d84147051840d1f3c3020c284591f1c7c626787cd45cdefa45ca481a66c4020fb8b4e7c3699717385a6553602f0398b7e80b69932df957da63c6225a8698b0caa6658d4c7368d469872c4833da60cc0e103697f250894615d697b05c8819a5dc0b603f689b38ea8998d5c6328d569732a68aba36a696f1739d1da5ac55e130423f15b857e08f84bda42c3f2a428401a59c08a1b6693fa55a93da58c22a947695f1739519a56cdfa3ba689ba26a37d24ec93a27769572a78aba31f695325c8986618694f215a76da52cc2a1196947)) (q (packedGroup 6 0x27faab1b43ca06939610b180a1098dbc0ea8db621308aa211b42c91686f6d07134abf1763dd8e06263531f7a3511d9c9de39487652e4ccea38287160f08b917e2cb2e7e267bb7f290e97e2cb8a9ee9f89b40d0c23276cff14f8349b3ec5361306c832cb80aab20617b0f5a179b3dcb2eb205cf773d9d11b3cc6fe0406cef4438fada94ea520a0466703a85ca2268b7a199901e414a13e246c91a86869ff08ca9fd86ec1fe86e481f3dc91ae3da908a05c8c8e2076ceb26488ae963a4d50a8cf620a86ce7182887db38c99a37aa529943e50e0bc65bf0328185038c0e296f6cdf27f81fe181917506ec0ea21a81b9090c2422584b673768ff2419ab721b783422d94d83378a24e394a49a3638e2e3aa8c062ef4a8f1b8886a20841d31a58aee1ad902e40e914e3608a8e35081d23bc6cdb166a189b35cce233b9ac9b34ce5637c6ccf07fa289967e59e0a2409f027822e0986ccb172a0edabcc9feabc648b19aa47388c825d8adc1fa8ad828189ae26a91c5e0f055a48a3c79e0db31c072040acc30098161b2fc9fe07f8285b2ec2da8af6cb728181561f0655728989fe238a2e2393a555b2cc6160a38f46063a0deb2bc29e24ba379b2ac1ea87d6bafaeba341b29c5fe19864e7055885e9396ca39228f45a87e13ea876c9f2c08e1db11ca962d0ac45911ca1631ea445b26c99a1d86c971f7a765b24c82e3326af72c1aaf5146cb1a1466c8f378aaae7de6c8b0c3830615b6b3b2b6ab39afacb362ffabe9b21dfca3e99f8a29f90f5b20c34e9ee8b85b1fc1727c96c7b2be8c7d900c5c207f80f29006c7735d85be88060ef83ba0c9b1cc19209865c717ba8be388868e30aa5c55d7d8de5d76c6f23c84bd622cd7e6225bcf637946d5d7d75e51c58df63794f635f94dd637cd6e35d94e1605dbce0649b295d7cd6a51857075c1983a6058d7e5c0575b5d798de5d68d7e62e6b272589f6aac96c6b1858e3a831892e81462f32df85ce8bc636f1b88a2226288e207f89fe85682623558f2e3ce90aa2fa8dbe8dba26183de74a2daa0f5b19c72a1b5601f2f78bda37aa01d1e0c28687d814e1e06c631679e5db17de5e767837a7776c5b18b84c1796c66e19d9d29762dcae7629e59892ca3618c8dfa25889ce3b860a322086b282842a71b8886a05c82a57ffc9fe892435301483527ff9ee999bcaea99b6107284a105b15ca0a055aa5a7106c53420a0de82689263ae6c4f37a8575b12c9828636a6b283aa69b11cdb638a6c43169a181a7de652177814aa7d676f2658a1217ba8be367ac222d15f4b7d2a76d968c1fa9685de317ca91d6a6da9a0d79de1b0fce461766c3b161865daa2cc6aa2863b325fa3b13f7c5aeaa28d8538ce19607a849e3558529072ce46181a0864618a0a9cba88607284deafc8d4245f8fde7108e322b88d85841e106a2e69fb17da9f9b0dce3a8306b1b229ab19b0cc4661438461a70c0d60d961073948de2a70a1063a76c2f81b8e5e9256c2b0ca8406118502327b8982408abdd402ce464024b473a98e223898b468b6426708c85a609960c3165a0c1ad0cdc2172a0c5903c8c23198a123aa8ea290389d6ad06c27172a1d1883c1fa16ba20db08cda29726b03056815e0124857215a76eac090d5b07c4863f18efe9f75fef7fb90f5b06cde23ba6c172d39fd1309c8ee23c89ca2738c25b04dc6a74984ea746557f039957db03cb021b5411f2fe811db02c7ae1c286b5748c7361b25cf774885d673d6c074328c9daf5cc6e1fd602b349a029a04c742af54323a048321b00c0260058105affc19a6f36bfb009801603f6bf7338a829733ccdea0a4067019806e7336bf335084a9afbcaf213b80660c84fa33e88fbaafac34e0018409af9e766909875574bdd2a74b866e7436be327682d5af7c5968626bdb185917599dc59699d6bd72c08be1af4c99229661a3262a1a1af3c6361536bcb41a919e3b26bc702da5b909dc2760b2640390089a59e3dd2e9e39d1572adcaa13884d678f5cab72f84ca72a6bc37679cc61359e4daefdb8e1c49e99aeec02a00d8185aede4aa2d6818a9d48cca331a0322a6a12da61c016a616bb3075827dae1cc8eae1698704ea985aebd46606f6bab463a12a9586ba701eaba32c1833d3a6c8f60864e8b3a68e89a6dcd4612e638728081568e1a651146c51aa6d50332b690ea1ad90323e46b9f04e840dae6d0a6ae5cf5a0a06b9302d810224ac016061491b246892a1c86b8f03b88826e74253262892a09487219fdc3869fd585b21c9859ad5c302ad5a859465ce3a1858f6e198892e4656b8b25f8a4dae1d082837881dae0c61638eab7f3b09f1a8b94e1326385ca3846b7b18b8685addccb29265d8f20e88421bd817d042c0be0f2810975bdd6e763838e7565c7f71f84de764611b394a119adccdda1566b6f07e9175a28c5f6a286b6b27a888a8d06b0328889ea93263ff7399e821389db988ac8f236d491f225ab01203c91e20390693bbcdfa3bb481f208881e249a3fd41cc76e2178172) (packedGroup 6 0x81f969d41fc63631287c6456862e17f88e257e907e3769682929a57f59496c2264acb9929ce4e2899f7a81fa3a2278965659c88ae5a28c8e1dbabc95a0d6b681f96b957ec8e218d8c4a1f1915a3938a2627e95fa59396b659aa3a222b96821dba3134049b273d1a28557ec63631287c6456862e17f9b2657e963e59ba3a222b8ff6332965e5748c8e17a9eb16c9c7c618b85fe3938a269ae917e83790128a88ec21db95f6320acea57f515b28f96a25af965a5b1ad9a59d88e28e88e4627e888e30d88ae055968e288876e404ad691f1c6366c987c645696c67de8a0e851e0a259d515b18b86361f19616312a5425af507f584a07e58347c76c98c4a18b85fe929960a226a146584915a5839f7a28395fa9ae8c361ac8156463907e1f1515b8df8dc2456a311851c89a25b86fe81f8a125838a668f38b7a03a91a242b9052851a26257e88a6a7864a78a88232468a13eb609b258ecc5eea73631325b8b7aac25b27312862e18d969658096a2376a2a246791a23d290aeb10969a7de8a0e8a196616bcdee611656430659af143cc1269cca5b924ac01224a4c4b31282da998a6b218b863643ca07eb2e8a1299a89665909602b679699590db2659495f6596964258fa46e2898e4e1dba8ca3cc5b2707faa8e57ead9e59b50f331282da998a6b218b90f26c9965259b969a828c98a1ac815607f91616c9c98e6c9969e07faa916c9e1d6b67960143ccc4a0b6a6629ac862e18d9f7a265a3a227088b6929a312355a3b248390f22da8d2aa259b2695f8976828919a573657f58096a27c095d96c9d67657e9f0257450f331282da9ac9f7a27089968e888b6929a3b248389b618b8a3a0d7a31238b895e37782caaeeac5a6c984921a390f2144ab5d6c9db2654063b3265ad4e0b69f7a270862eb5c8bca12583fe257836e03282c98c4cc4a0b69f7a270a6b2265a3a222da4a692c9b46483c0e603a9509312c62e18d85fe8ec867219d82be48396065acad9687c96aa31296ae5a4823207f89768c3a07a3d38d5684fa4b209b9519312d28649fa8be3678c6692c8c4a3889666546899a348964a043ab8d87cc5a68f39e1e71291a2067a6cd483e3b219c862e18d85fe48389f287c961695f960d87ce8565b1917a98e612b8de9e2671491aa069a12a9dc520f0af867619c862e4839e2671481a6065a792580520f18d867219d920ea1589825a896ca07fa30e81e8f4e355a13e92cad2254a520f483a63a5a8a8be07fa70a3199675483df0227c920e07f95daa2f8d9e319a4b2598ad1a545520f7c089f226091568c48c6687c920d8c4df02aa295d1483e0d63198e5aa2f8ea2576923a48f920e8c4a06a21394fe2e98d3d8fee37e35aa3f995fce4e95f677b1639e5d95fe3ca838a7798ece9ae18b863617f9d2a8ec85eeb65a57e98e961595fe57e5839d7a7476d97581ad965ac63b318b86368ec9606b6796a98ecc5feb68a856584a3b25836da3585ad9e5b1657fb67a57e07e95e595fc2322608ddab67a57e5796d9f1699d1da6beda274a862e18da9ad9c6e71a96895c5a6bc5eaa6bad9db69c5f257a6da3796a89618b960657786367c096b1a78d5fea7896419c6c9829c6a639a6be85698ec23257b858a98e517b08c85a6832a9ae45e6d9f5718982580821207e919a7198d5616da4b25406d9b5b196b281f96c9b65df025776d931679d1db63c39e77265fb0fba5fa1006d8b323ac513fdcdda3fda2a18c6d08a8c65df70559df59d0e2328685f0f3949f0d79fc9968aa516f0849cbd45acc8e79f4f3f1b88866323a7428fa491b03a8b7a226a18245a916e2fa8f3e2466c7707e89feb1d6cd30de9e19365cd96b34615f8a1a15ea2d68afabcacce2bba8adb61c5ce6df6d8307fa161b5fc5eeade6d7b37aad7192dcdea92d60ff393a04d3fdcff608c84a283f644330aa441b5ddf4eada6d73265a4b53b1e0de4208c8e21d8ec5b5bc6520b75e0f2179e0da86ce3a370885a1dba436323aa1a9166d6b41b87c9b59cc8eb58a3e99aae6aa9ae6d63a31aa1ba86919d92fc60aab6481f207a4bdb15cc36b15604f8138ec186ec5ca86e509707f909541cc22a41c64a7043ab922f2a4a60b26d5f9d2a51db28eca287d657726588c62f1a0e6388895695d6163262a161b26c63aa56429b05c822a0a6a1a1859c98a03aa165a9cc5caa9c49332388931989ca06055a6267bd65771d4ac9a2c5a575b56c59689b6a4f07f80ea269aa4e9ea6d5780f829d7d3df4e8a16d531d288dd6cbca166cb6d4f3798b9a38b6d4b84882619c1c58a9c16d4712f857590cc07690c4fe735d858e3f96d43165ad3f08ca601acec056ace6d3b00c8046093a8e1b4dc63215f6a1f08c8596a87a1a1b4ccde22668ba238b6d2f77483a67706547378ac1a9518ee1b4adfc20b56d272d5a069a9cc976a9c6d23260ad1f08c826d95cca0aadb64d700f804609fa5718a6c8b293550078a690063d59ffdb46c88a04c6903080a901828c9f68286d17039a125b44c0e67c96ab3)))) (q (q (q (packedGroup 6 0x4da531f284899689d41cb85481ca49951b3265a09d3acce4e3238ec1072ceb20a58606044a6723dc91ae886acde891859607293ba4e68e4e28b8996936a4a6b4e41cb8868596b378e0207293b93acd1b271c931e4ee8e4e838939a260ace683289f216b90da3d2828a0a381ee435a0de3ff860a83085da1778ec23af81162ff8dce3ac531f380869225da2e207f8f4e3d2a13e436a676832931e393a4f14c7d3d64c782467e664f3288a2e23d189fe23890121de8f4a4068f4e426a0de3ff89761828ec21798ebe1978c96373a21146cdc72380869246c91fa393860a478897627f91668b8a5563d18f4e3d2877a3ffa0de426901a1768ec21978d42325a21316ba8ad71cdc7249d60e326592424eea0c24c05c7300880460838e4627e89762388ac62af8e6a3998a228b881fe2418f463d38f523d28f5a3ffa0de404a13e3c890da464876e99da0ca39f8c2a884a4da71c93d6838860a3b0917a1778c8e204899a7e781ba4d85c73391a4da28e8e6a1a886aa23b899645e92fa4c78a0e1fb860a3b0a88a2308c8271c64db36f8dea4c7860a3af5c7326595fa45e82aa582931e3239c71884d1da479a826283a4d5854e212854a4da436a0ca479a1f247864db3d2a2e24786153181a672854a4dab37a2464e664db3788a36265ad3ab37a4a74eca2aa4b361530448f6282ca1528ece46a355a195854c60685481123d88f4a8b89399884d276884a3b2929a2e207f89fe3d2a0e2436863a7bca33e4f464a788492768fec9768b88f4a436aa664a163b3b5092758dfc596980621349da1f3459a19b355a469859cd8698a914984ae33e0aea07d838e59e4c360ab263acda88ca6757e6cdea57e5d9325da0a9722c8c208757d32308a0e31b87ed5a0e452593ce5293555ff17aa989135dc7a72284ce1359d9157eca2e265a8e157dc62e091ac4d519c3e6ae952ab0118ac6130802217b8d9e0838525495c43a866524337a917b28e8246a38515b9d1829d271c9ce271896144ccbf22ba8c3a7e6a785432d46624750bb26385be884507f2838a593fdc22a8594c4f3188c4d3b1ca122964c4b4328fb91f1c99638746e72c6ab61054c6821a382bea74413318b863617f8c4a1b982da19c86760af813258196b208c9f028a8a1f246791a23d2a13e054a65278981d30659c51054cb963d2969227f81feb2f897687da28a242a162098815205380df03781d104cca1e3fd81325829616584889e39389f2260ab2a1f1a86a98690d6436960e57189228378ec6a2f8c7a41a8ec257f876a320a91104ce8565af96ca227a63a80e90da3d289f204c917aacd96c6a288c7a3679676b2a85313fdce4627b8ff641f96be227a71a832813243590daacd8ffe3d2a9f541fcdda84a4ff7582907e5854b6727babaa95346e72d986e618b863617f90ba58196b27968dda3918a0a8de8ff646795de3d2900282ca6521778e7e052840630a85ea11950bb2d98c4a18b863617f89ee39190ba58596be227a34243590da3ff8f4a82cac3e861a30e865849e57b81ea35585ea14950bb18b8c4a42ea85658250bb2d985fe18b907f2278e4627b8a1e8d090d64368ffe8378ec63d2a0b2b0f85e68a8a37a3b0a6528a1a19639f8d4249089223758c860538ae23ca90693a3cb661b98c4a18b863617f8e8e41f8e4642ea1fe74a85ea57b50bb39189ee25f8dc2a26a61a35aab2d41fc5fe58196b23fd95de401c5ea74a4e8f1b98636312862e5a9960aaa696bd2d9c6e6312862e18d8b665a9960a5af96965ae8e8e5ad9006578a8be31e966a07fa7093a3c9e644c96bd2d9c6e618b86362d996165ac96a25b2889e25a8e8e5b1a56243790ae8a4952a18b863658586e65ac96a225aa56243790ae936a3b257b4e8f18d86e65ac889e18b961617fa56243590da4388ffe3d2914242e95ee3a3a1852d9c62e17f8b663e7961241f969d42ecd9e971507f3938dda25aa67d3e7c5f274a4e8f081a2392d9c6e679696ae17c868d1f1e3ce8388a411b9cc4a18b863617f87c641f8b663a389928af915a5b297d259c92aa4a896ba584969e8f391a242b89728a488e23fc919e3938a2608c85a67bea28eadc906635c8d5e2db80b20d38f923e790ba1b9877aa32515b41f8c4a18d85fe45696be8fe9695456ce462d9907e18b863645696165a8967627e8d6a30d8e729609189456d07e2d985fe8df919e82ca3fa9ae96613a3cb6641f87c6312863617f964e596963e8f3919e82c8e8e9ae96553a3c5fe1f18636596907e312964e8f391a242b862e57dacba2598ff68a495ce8ec95092d9d07e1f18c4a18b863617f8a0e7f8964e57d965a495925a3768a268f391a242b8ff24569656b2e89422598a6608c85a63fda28e7bea29259188a615495ce2da8d5654288e2332849e17b8b663a98e8e8b6515b17f87c618d9fe2596907e8fe964541fc7c641f8a0e7f89f7a594507f1f18c4a18b86364568e4e41f95fa5a69f7a8e89696580964659889e222b8dda30d815693c967957ee57e) (packedGroup 6 0x9d484be95b84fe92c482337892662ac80320d98872b4d92ae482a50a491481700880322038102085926642388723788ab22a889462058e2e2088bde3459b9e46ec0ea039921d208c21637888162518e2e2af8ab22f28cc5203c2163788a36266a8e220388170118032abe8eea18d824d203c216378a0e69d442a7266a5290a8c2163788a3603781ca499a33e92685fe32082a24cfa33a970930e479ad3a08c899a0a993610a8c2169268c823948de228d81ca49980222ac80320a892528cea5c29d4836eb4e899a040a88227a8022011803e00ca776472ad1a46e42a3499887292682a24cb933a95890da3d2acbe9d4814aa1d42a397092623948a36285a4d5085d26603792fa20388722608a4e435a0de8a8a886471821620582a2008804647c8a3a2088d9e17baa8a4aa820e88985324b88e2237a862e0f3857d208c02201180324c6924226693b2083810220881fe6c851f347d91da474cc7aa2f51c7203926621c8d2327ba3424368f4a243e30e07f9275205c80e0728982499887203792fa4ce89e69589d7e43591d2837a2a247c92f10a8c1ca494880e49980de4be89ea1db881621c8e4e28882a28d090daa3293a50a8d266203879a03792fa39382a2233898221c9abe21542a3085926603792fa203aa8a0a88abe1a880221a98ab200c899a2f1875e03f84963348d310a8c76e1e6887239385ea9fc84921a3868217f82a22438d5647191f6348ac4a36fa0e5471c8ee0ac8a1aa224d2327a91e2475898221e490f30a89ea008803292c8e2203f8d226e7ab6a9c990da052a68d208c0ea4dc480f03792664be876620381ca03782162438822490930d243d33e008804600c899a4e6820e040936207f80ea17a9b19208c0de08581ca4cf92664be8ac6011853618784c204c85ea14d8ab200c9e42795853e0db9dd9203c0de499802200f803206091e605ca87e203930e13593be987810293c9361135c1723938821085d26607280de4be84d6085482321d8821135c76613588720118ac612fa0f224392da4b091c657d92bd4b6cb664c944d74b6912e3d3909a0c79399085c0462b184be49980de4be80222a892ee4b6939a25d82020859f0281e930e3558dea135a226388a0420cf52ef49980de21c93424bb8766a1a5343499887203781ca1d99342a1a92c14d0c8721a893268d090da2e58f4a2609342b2faaf207fa1f60528d564b185f2911534321ca8694c9e86a4b352fb4f5887227ca03a4368f4a0a281fe4ee52e323b86a62ac8aa2889a01e388521b16284a272844d71359c7a13484da71f51f3490899a4c988624ce89e624cc1fe818a561203cdda08a86223938a229188f623dc91ae3b2880ea2789324e650b76d292e1243e4ce8a842a327a876e28881720a8aafe2439069423c0de4a1476727c89fe4e6426f0ed839277240df49d926603781ca09b87661db879a00880460838a2e288803e23889f642382da05881fe217815687d9bc63d18a524048e36935508f1d989f62389266037876e2658a22008804600f80328af908e47c8e468c4508f49981ca037826e1d98022011820e265a2be914a4a627d88e21db879a2888abe2a881fe26c90b63d6909a269908e31f81fe27d8976b3382921ee9cdd423df9a8c393711d9d26607280de09b8766478937e0b6a8911d9d26603781ca09b8022011820e28b86aa23b803e2ac80324238a0e46c9f327de81020b6827e93591ea47581fe4de8e5203a876647e8c8e6c7508f25d899647682dab2e924207f938e4bea63e4b185ea71a426f26591d249092f24ce908e4cb897608c81fe1a893424d4a30e4598f4e355a13e858826209b9326036a012486534346c934221d8996a2e88ba8db9325423d33a23881fe27f899649092f20118ac613080220838a2200f879a1db8162217815687d9bc23d184a240492c290f8e4630aa8a24d440df0729266037908e284829628ba4d638d8a061df5c7327d877d423d2521db8a2e722822a0a5899628b8de271cad3a26faafa2968c82213908d722c03e011829609f88ee929a88a278877d71cc99628b8de28d5ad391efd3ba4f887be4dd477f08aa8f5037c2960729266008803e00c80de05c81821df937a7cc810295f537b46c8a0e2658a2e23b804600f827ea228de2b4ea752abe477f008804600f80324e3822a9478f624de8a0a07fa5a5037ca1239a829628b8e024998a22008804600f803271c937a08a88e225da51e9358f623d98e3627fa0da07f8f4a2e5a13e85a906ab338746098877e01580dd71cdc8a7cc822a9478f6684fa4da71cad824e964dba2e884e2848a2e936657f4c9a4f303a9b0d936c22a9478f6684f81720a5a4d638d8e5220893bab609375208cf7246b8f6a4228c8e188ab6620864a73938e464fd4eb328387fd204c60a3ac41bb20481b98dfe37e582612b378a12a57e52f74d7ad424bd621b9298232165a219929d30282892f9886c022011803e00ca6024dea1538a1a0e3848a1a17e6c8c697f5c7346c9f32)) (q (packedGroup 6 0x32f93e207f8dc297b9ce2b1d91ea42d82dab5f8e8e582861e73242a387593a5060d26605a81820858abe2ac82a232f93ba3708c8e8829d4e0b691e10a8c2a205a818222f93b10a8d26606086a21aa8e6a28282a216e8f623d2a0b2208a6529ae8c2a0528eb24df45bb05aa452478a96249942a33918a0a28893ba90daa1a467937e2838879060e1d60088046083821605a82a207f926600f803216ea45247d818205c9c2516ed2662af8ab232f93f63239ce10a8c022011820e085816a03792662af8ab222f8cbe0a886922649f32b2e85ba4764693a7681fe7369ce22de8c8e4dd42a322f89fe1db885a0a886921ef48bf2848a2e5a046932848a2e264acba935869238d9c7121eca0a1a886aa3d2a0b20a3a44239f42a32888e4eb59421708582a24a1482382c8f4a0a281fe9ad93b1205c5ea69f469359391f9171ebce59342a349989f225f887229190da2e582a24aba1da34893b10a8c9f2499887225f8a464368b9605a80de0a8ab2217ca6bd0a8c2a2355a8710a8c97eabc9275085c2a20088032040821600f8162171816a1a488160b691bd205c02200c8102011820e205a0a64d7481707f81566ef469347693560b6a9bd171ca2e49982960a88216171a4d62788a129398815171ce361a48e5217188174e3a1d64df469316e85c771c935e03a9e0d16ee5ee4e4416b16e816a49485c61a488161a488220a89399208c5ca980a1d608c931a8b1930d205d11243690ee3d29026b36a2e24c046931a491124368f4a8b892751a4c6920a8939ab37a1d620891e50a8c6a200886a600c82a11a4c6a200886a600c82a2b0993d50a8c9920a888c620545c716e816a49485c61a4887a20493bd21ec9922048862b37ac2647a93e237e9179218d60a08ca37d204c5ca8b8a266a8a469317185ba05a925203792660088abe00f8aa24e9939a120887692f93ba204937e28181561a4aa964ec85fe180a1de4c0481326486a21aa86a628388ba1fc87521d587eea7783ea1159e211a4ca0a39a879a0558c3623a816231f9929171d27616ea5d244445bb05a80de49993aa16e93c227985c64f6886e24c45c74ea86a221ca79205281564e288beaf545bb05a8992037926649493aa25d85ba8b193da8b881feb378f463d391ee837a13e99d931245e8dfa20493f116ec0de05a92664ea93ee27e8e462388a221a886aa8b88f463d69012464876e4e28a0e22ea6c21fb436f282a30e3d69192843416b171816a0db92d2232869230880dea7686a216e936a4ef93a64e189e61ac887a7af8e0a79945bb171816a0db92d22328692037a9da49686a22de9ebe49886b249d436f171816a16e8a161a886aa236836d1a4c0de4a745bb17180de05aa9da499869221885ba4f091b64dbab4a4fb93aa21b9dbe3918b6643692ea3d2a0b28438e7e35e8d6230b88e62e08b7233692322a4832a3dd831a9d49db5239c6a27b288fe8c345bb2b18aa217180de05a8daaa7688e616e93d27b89399239c5c649980de05a8862a76886e23993722de88da7b448e749980de05a85c6218886e30889ee29190da82ca10e35a9275218d36a4f693be4f793a6218a56235aaaaa43645c7037816a49488e61714a4f1729e5d239ca4e239929e3248b7a4dca1ba4d74c931728c924eca2e28948f4d324e1ba49d4a4f239929e28ba9da2848e52935a03217292f62de9e7523ace46288876e9aa48e74da93da4e989fe07f8819171c16a4a480de4a7925205a80dea76926687193762198b7a7b49eaa23484822839e32110843ead3416b49480de4998a4e423816a008803e085816217188e6281876e28881568a18f463d491c641e93b21acacb5239c21628b8a12394a4d68c8a219171c216498416b008803e0858162472816a2399392393860aa2daa32874aada46792c617184724009222b0a85dd239c2168a18f463d4a0de41ea8b694facb5206c5ca03aa12505ac02200f81621b88a221a8869200c91b64e293f21db885228181568a18e4e3d19082404a9f220688e623a992a6488c96324810205a8ae603898e5472c21630a91ca21391d64e2876e47cca0690f51d708592621db802200f82160588a2231a8a0685793f6055a2864718f45472cc2a0858c6a92991ca008803e05891d64e251cb929802200f816247291d7281876e288886a8a181563d1992640451cb59d938ea2d8a0a8249c41423ca4e49480de49986a21aa936e4239376a2d919e3d2a2865f49355423ca22008803e0859356058876e281a286055a4e63d191d6471908e4dc51c73919932404508f8c892f5293d25a4999286293897a7d3a94d293d26249980de4a1886227c897a29390da3d2828e052a8764a792ae96d9275208e3224f4481703f8755203c98e173ad110dbcc7a1fb42a31a886a626488c6ac442171a886aa5f441cb18ea032091abe1037c1ca49480de08582a2423880e2058822378802200c810249988722af8ab2471836ea2088da3318eea7a9867275051c73788ac60118632abe8576) (packedGroup 6 0x48c897238392622da81be990925906fcd6aa91413703781be24792622298a0e29980de06f891e49888a61a886aa28387f21a9883a48c9f3a1d98a3200888ee2ac8032475813691482b627792f63b3845611195fa7ccaa0e4968102aef9e31247c9f633f891e1d981be37895fa46f925a31f927546fc0de1a886aa00f9f36a8982b6a744c7f4a489f64ab8c362a88abe1e68c7e1a8a4fd27dc76606f80de4828de2a2ea12a8cf95fa22b91be49d85fe088925a27d896e0a786b23d88b968668901482c1be4a48ab22a8929e49d923e3b18992482523f4a7927606f92920378ab22a888ae482d25a2f58b7a1ac86a27b2491f1d981be4a480de1a8802200c891e81f8a124a7a8c27c3925a49d8b7a1ac810203a9b99247c91e33fd29e4a492ae30d8aa22af879a31f81be037802200f8ab24c388ae058925a2f581562de9c19247d2924ab8c362a88abe1e68c7e06f80de1a8802200fa3a249d88ae058925a05586b2702490f2de9b3d1d9c0de06f86a61aa8abe2ac8cc220e88ae4968032008810203a80de2299262008803e0a8c1628ab41bf49482a22ac8abe4a4928606f925a22490da3d2890e05987663309286496889243b8f26437a13e41490da2e5889e008804600c891e04080ea49d820e07f92aa6c78ce61c947674a4928649481be49688924368f4a1d982a1243d2661d9ebce24392ad0a8cab22a892924a1925206f925a22490e245090de435818e22780de1aa86a600f803246f817e2129266320931a1d982a24a78bd62de8d024a78b7a4ab8ac62a8927636a8d6a8ea819e71642a34c692ae378a48239192460a88632aab47674a18892435818e4c693024ab41bf4a192524a480de00f803206f817e4999f3e498ab6a435818e4c6876506fd2924a1889e06fa0391d9d2ae30d930106fd29206f847e48284724a186a21a98ab2437a13e1d9929e2668bd2490875e491a90a03689820caa3ba48f47674368b96494929206f847e4829286008804649da90248f85ea0ca820ea3c92a906fd2864a4889e03786a21a981be4a7899a33f81661d992faaeb90ee0558f2649881c2228a59533fd286494929203792667cf9262ada90d6438818e450931a4c492ad06fd2524a1929222780de1a8ab8a43590ee438818e3c991424c9931a4ab931205981be052815649888a2ac18cfe1fd53270378abe2ac8cc2499ab060599f0a498531baf3a33a46fa482491531303786aa1a9884a7cf8c828dc9261494d2864a4889e4c4929e4c6a03a26692f649492921a886a600f803243b90263c99326059817e07092420369246a29875e8978bd248253274389142266929203786aa1a9884a4998c823408b6a927531b4c4929e4a192524bd92922ac8aa22af8ac6496889243b90263c992768fea8524c69266b29a33d4c6c16624753134a49286227ab8a43b90264bd925217286694c3d29203786a61aa883a2a8a366498802200f8162223815670453034a1889e27b92fa436a0b24a189ee9ad52fb8d092850a8c6aa03786a620f8c364989f3e229925a4a182a222452f749484824a452f3049882e96f52ef347a7014bac9feadb503301590314b8c126a6152db0c1abb54b4c88a8e152cf489a2c13cfc06e3cf48bf25a88bd099c98e09952c72829c411d1c98a1d152c325daccd4afd226a5452bb2b9ac09479caea7fe517b23d91e52bdcaf645e47c737887c54aac976abc410b01e8109475c6aa4755267a1b80dd48de55e03752338ba80dd489e87a03740a71a780a5488c98685d521f08ca939003c69600351fb21da47d47dc97287051f3288a9f147bc58ea7f51eba72a9c5479c952a3551db285ab1d475eb3e03751cb27ea54d224c97a22451c7172953146dca129b9517b01b86b942dceba86b8a8d423e5f6920508727c9b5926bca0647c89ae879a2853cfcaf69c582f13bec64204c864d3accaea7ba41e313f81e27e44c5b234a88e23643bf3ac83be31683ba0ed9b610efceb26d79dc20ef9dd13acceb23be838a0e39b793beceb26da839a7864eb30e183960e49b713a3ceb23a39d6e0e1839675c4eb33acad2e0e783ae7714eb37569d560ee9d5d3a3c3760e0acd1348cd6e6224cbf74e87ba74c4c972baa785324c4867ee8349308d4aa5278d6a5294b83128861a08d858aadba11e268ad092dcc32a9244b6707b8ef9291ca0e27749e728489330b78a6523ac5a689c48e742191a23cf48cb372823242a48bf07fa38921ec87620747bf17f829d16ecb82898421744b92cd05ac1fe99d40df037816a4a7418304c8aa505ad26605a818225f89f216e886e29190d6436818e8378f4a1a482161ef882327c91811efd3baaf3a33a4ae421706089f2499816a085897e16e886e29190da82c8f4a0378ab22a88822391ab328658d6a39f92ce30a85ea994814aa628bda1ef8b7e7aa482327c91824ec47bf48da5b648945c728d85c51a4ce4e90645bb08592910a8c87a43641834a18216060816a49980222af80462ac82a24f788be4e9820e))) (q (q (packedGroup 6 0x1f8761002c00a69143134c48f75073c00a04581ce0c4832613d9a3e67c9a262ffa7ea2cd83863eb9fee3bf994a9fd9a2e66786720af82dd0c9c00a68a83120738506045840667e9a7669e9a4a0e1836a0ad9a72641850e7919a6d0c4c1ce00284c60c4811668f99f2672a7ea0dda7b10c4c11613188f223d832667999ce671a7ea0e18b363eb8efe0c4432701783263dd8ef614f83150c9c11623c88f67f28fa69fa9a62681839e9238a7e0c4ecfa0d241cf002811613181ce65f9976663997a13da7ea0d59969073c00a0c4811613181ce0c985d613f9ae2699851267a45d70459a7669299d2144e7ea0d5e0063bd432714184f669e41cf00283120c1840623c88ee0c981ce13d9a722d38b061438c262b29a6e3158b1d073c00a0c9805a04584c60d5a7ea3eb8f7e14481ce67345131318ef667b44ab23c88f6a5a43570c1811623c88ee69899e66b28ef62d38f763e9840a2fb8bfa2b28afa6b54327016831204584c60da84f66b98ad69fa8fae3df910e0c98356673436b2b59a76692a7eab3b83550c4c11610184c668f9a2a9fa8fae3df910e6898ef66728512690836a68d8b2a2b583110dac3062d38b064c643572ca83130ee8e0a7f941cf2bc8325002d996002805e04582fa13181ce0c483569fa8fae3ed8f7e3f583160c983720e9837629d8a7a12a8f0614d809a67d836a696453f0dd99f50d5c3121759a4e0c49a620659a4a668853e6534313073800a0178312175849e04582fa13188f223b894e24d8ef6147852a3dd9fca3e98f429fa83560c1a83e1028bee2a28a863bc84aa02685368d89ad62c28e9236a8aca2d38e2d200c8f223ba53114fc6720af89b624d891e0ba4357127894e254857a045840a29f932667f999a065853e651400b67b849e101847205288f223b8302200800a0d5852669d8b1a2d68aca30184650d5c1960d5463f0f2a8210d5c51269a880200285d6045835618f998e6b881ce2c48536b418fda3eca83e1139ad518fe7b60f281aa644435714485d6127811664e995a655995e0738b5a18f8536b418fda3ec8f9aa0f840a0d58bee4c34f9b64ea82209598ed2c4cb1218f9a7692a99512c4d95692a9a9118fd96292a99ae14fc67218f400b69a88021319a0e0e1853e2c48fd23e68fdaafc800a07383466628f927eba8053e6cf9a3ec932629fa48d3f4cb12101847205284c63f485121194fd314f99926b681cea018fae3f58efe12a8a824c94b1314f830212784c623c88ee2c4933a4cf8c062b28b264c98f923f49fae9238a8612a81ce65f8512664533f69d85126b8533b355844e149480369a81169fa8fae3bf8802683838614f932f2cd83494c9c386b3f531b1138c25200c1169fa8fb6320832a0ce83364c68b4e6a0851211385f64c981169fa8fba4498fb63eb8bfe2009ace6b18b1e2b88ce2809532724d894e38a8c8211c83ba3399aea34c95b14c6c30204584060be88f223b8aca3098c56113aae265f9a6e01681ce1a58f060268365200c1160be84c66619a726a9805a07385126b38d423f586962bb8f0643e8b26200530f23c88ee0c18b5a0d98aca0cc852a2c299e13bdc05e0e78315143c50e11c930e06a990e1ee814a6848116119ac3213d98f23bd98fd4c4cfa6a0f4ef723f8ef54c3c50e11381aa6415303065993d143da820f986ae05289ca26d843214384f611385ea1ff93024c39a2668e997667c9a161ee88fe0e195854c3c94e254930215e814a26d86ae27287fe0f9930e23f997a65c998a1ee996e0e1853e552530f05289b61ab89ca1ff83e668481164c395865fb8ef665c998a11e9f9d4c3c3e625389521ee9a1a697930215e9a020e1853e55353030f9a8193bdcaee3f3902e3bd8fa6a0f9a5d4bec8f225389362c685124bdce2e36c52b723d820d4abc8f6ab7529f2b783822cb8b894a4c79a9be52871bf810d498cb4249850331c4903149dc1fe5ce526323c88ee2bea52d496cd12494cc0633152470f4a81902ac0aa0d1523f23daaa1482d97e095990524ec93624e51d72cda7de9378c9d46fc5c254e51972a58a9a3304897225889e613403f00c803e05f4e730af86760b74cff03a9f251ecc7b27039ec61ed9ecd1ecccfe7b687b27084cff1eb87ba7054c7f2209b952afd74251891965d14ab37629d9a72084e67304aa35f886b260649f727982e900dc02a00d817d247e1ca29646cb2838a128d942b72ffa7d27ec84090a8c1da083421f1b2a4e2b2741bf941a49904dc13603781be22c925a22a9262008803e00c810203a82a106fc1be4a1813648d92b603786a61aa883a32080222af8ac600f8ab22a8a0ca435a0de0ad925a97f929e8fba8520879262058a2810adc1be4a1802200c86fe22580ea0409b9d06fc13606f91b249880de22d927697f82b51d9c1feaf641bf037813606f927622d821e498a2c60add25a1ac86a22209ec506fc0de04d8f124ad929e37086a61aa88b620e8c822a892ae38ea3ee46791a22e5a0b242b927635a89fa39c8c2a) (packedGroup 6 0x2e8979aa4a87252e3c1fa3208e5238d8b8e2fb9f3222b8c2662794e2b28988d309c9fe25da1ea7ff98aa62591f23d14bef61ba6a66204b8f2628b8e538a1ea53d4b8f07e822a8588f323d29ffe5a7410b08481fa29689922658dae72d9cd216f858a13998825f39c8603a823e0429b9d25fcb0e39489be213897e2e38bee296899221d886a61f4b1336b8b112fbce5221d98d12e3c97e2c38e525ab884e07781fa0118e5226f8a5a265821236b893e25989922c4884e07e8e52275a4522e3883e0598bee53c889a52e4bef08a902a3d88f663d2a13e0a081ae0984b8f629889a617497f3948cb25a2886a25f4b1317e9706730497f2138b0e07780462c4885e25f4b132e3884e39489be914a1b28e78b12620a27a61b497f48d8e5e39489d626f93ca624897e61d4b8f39489be5f8a1b260a4b1339489be53aa1b221a94b92c3c1de2a1c9f29e0497f317a10121fd0ca21f48ef006810521fc9f244a482b2608596180887d077ce5257a4047394804607795e9144c59a25f887d077c1de01195c6011851240895dd144ce5219485fa293851226f8996296884e0778046394865217e882a3358a867cc8b0e23b9e8d2c3c5fe5718356a8795cd2a1d5d226bcc3626b48ef18095c520ac9be077804657891b286c95c657495ce165823285445130778e5219485fa5e09e5d077c512077804657945d7577a5b657645130778046394865217e8daea439eb5077c51201185d614485feb068dfa39889da27389be28da44e09182d623b8996296896220a81dd23bc6520bb45d7181941d144ce5219485fa7a38512194863a0b7435712095e1077cb567f0a1b23314047394865217e85d614483563788e5e39889ce28d8b0e0c384ba7cb80460779e8e18e82e623b8a86265a69a2b24b0f394865217e821229f4af3378899691a8a8b2bf8e2d2a1cde20b988ee2bfa46929fde4e7978a7b1339cc5254e30e985ac3d175c6521758e52a9745d71758dfa17f8652b5b8246160835615d9f2e0118e820bb43570d58e5219485fa36b89527ad46fb2d586f929dcdae7ad495335f8d6e5a6491f35b8d7e5ee45d7394865217e835639784ba17fa10a282a16a3d69192472960116ae392a8a435716a8356394865217e944618185d63949446181891e7958586a569611247ce52511860604d92a63978e623b4891e5b08bbe38b85ae07e8966847491f16c9e5d23bce2e26582e5175ced67a345ab394865217e8e5216a95250d5c356394865217e85d618e89da09182d63978e62ae785ae07e8656a679cad195de8679345d70d5863a394865217e85ae795435739485d61618e5e12e865217e8355175ce525844513394aa61143cffe40544f723dac6d12ac8a61e1a40a8cc442b185acad0e9cce24b143571289e350c5c21293e41cf253895215d405b18496bd002da820029a1210a850e0d584c607384aa01684f60c58f8a4499ade144acd62ba84721319ad26b9a7222fc83a61bfa77e6ab879aa71450f13181ce12a805a13d83163e290c644983560029a1210a85ea14385136b99ade2ba8ce22fc83a630f9aae1e687b62c09d226b0450f273894e3b7847234c9ad26b99ade2b78b2a33990fe2fc8c3e7f9956e566a09656e44f767b84ab0029a121089a81073c1ce0dd838667381ce0e1800a1759a11073c1ce68343a73388bf21ee8c3d073c3720d5800a68484f614483a6b058b4e12a81ce0e783a26409a5e1438196656450f79184c62ba90d23388bf23e2912630f87ba69441cf0dcac1607344ab0c288f223b84a90e9c512143839e0e99a59143c50e6774513144863e0029a12195842264146570029a120ed85d71089a4914fc9ca26d8b1e7e987361fe45130029a121088b4e69c800a68484220ee9a4913dc4f62d399860ee997913dc4f618f98f20ed997913dc37265a83a6661ac16065993912acc0e890436b0e3a7c90d5c00a684a7c606599610c9cb5a0d9802633341cf0659941017c8f223ba539002da820179a6a0c9800a073814a13184f6016835612a84fe13d830e1018472131894e24d846217d8d0e4988e2a0fc8e8e56c836a6b444ab23c88f6253895217f857e13043570d5865667b8ef60e79fcd0d5c4aa0d5819614f405f69a832600281ce6a08512017453f84c84aa655451313d99ee24d84fe253830e4988e2a13d811611c84c623c88f63bd839e3dd9fca3e9840a29f84c214d834a17a85f612085120fc95666824513274895284c84aa0b582de4c0405f131800a69a9a8213d805d0d5c1166759a8e0c48ef5017c05e67b432700284c66a084f60c999ee69a805f3bd8f763e9a8066b7405b017805a65a43270029a8213f84f60c381ce05284c627288f223b89b63019262665805a06c9ab26769a566ae83560e9aa7e3828f863e2903e43181aa64285126a88b0e0c9807e2b2a4ae2c986fe2e345130558fcd0c9c94a24d8325143c3ba673436b23c88f667a9a96a9f84aa3dd84c26829fca14d8b2e0d243572b78ad667a4327ab8aa3a)) (q (packedGroup 6 0x39f97220528d5630a8a8a2668ba23874a8b1ff9fa6118ab9e31745d724785d601149af5d3a1d65cd44f3011a45213c810a282974a83290da3d292760a2491f247941e17f8fd5247c91e005804626b810a579a1d657649af2e382e21a2491f25789ae2a282e224795e675e9e612a2cbee01149af14e895f9e695c514ec65679840170118e5e005867a19b8416122895e12ea78d005c04600585fe19d847214e465753f859e571453b74b8045005c0463978656005841e14e895f3978dfa08faafa2d6836600a824ab5140170059d2921fca0aa96a195077cb2e7fb401719581de39782e20058436247887e2578ab2a67a681257ce5236b487f7ab82e2247810a052a6523d3909a13c887d247c9962a2487f2828e5227589be3bd887e36b8c362479f322f9897e2578a561fb86ae4b0495f48c8e5e39889be29687de2c8a72a2b28b5ab17401707782e219584f20428e6239489d626f895e2958a8a26b8ef621f9eae30d891e1ff9f327f1846a103802600586d62a58366b174a8b28d8de23a08b8eb4e49af084895e2138dae2ac9fc61ff9eb634889ae5d6497f043897d257ca5a1fe89662658992043895e8bd897f55f9b8d257c87e2478c362239ea1247d726875972121fd75a2a24657122804514ec4ba19541df011891e0778dfa2c3ac9a0919f2e25fad3600a8cba1228365077c212011a45218d84f20428e5e12e853a39784ba91486363988e5227689d626fac1a077a24e8898e2226682d62d08166ae78cc620b8fda780895e11ca6823d7974a21f97153f6cb422be848a2f74f5f27589be30a8c361228bde2c087ee57441df12e8d560778db62c582d62a58b0a2c6ab9e3319e0220b87eeaf08a8a30d91665c84a8b4599739257cb06ad5453b1228539195c6567a3453b14e95e6793a5a2760453b2579e8e7979e4e14e85ce54b495f16f9e5d247c04619e8416011863639782ce12fa78d077c95e36b81de36d44f33f68f5e01184f22a2891e914810a44b8f4e426831e5aaa7065ee4fdb3d7804613c8a8a914810a38da1fe9a9898e98f97b53d7c04613c891e175e4521758109309ce5e398a1029ca491f01184f2914810a2a2891e309912e3d3909a0c792fe9c1927d309c046124804613c8636b068e5e32c80de840a06e2478caa2a2a4520428a0a309912e3d3909a0c78fce553a7065654c2792c8b1aa42491f378804613c8636b068e5e32c80de48ea10281b8a8a32a8492309a8368398e220438d560ef916654d44f339784f212e810a084891e3d78e0a07e921a3f4e6a25204e0b07e8b8238296013d7cf5e3f48fd7aac95d93f4c61a5714f5f2758daa39791c2518a06e3888c573559165247ce5226f8dae2478c56513946251b85a635a81fe72e4c5731596e2966973d315e1d65b68f5e92097363d9a1b284fa6ae5c4491f39784ba39486c607e90ba2e097ba24791651b1cdae63781fa7299cba16f9e3913cc04618cac8a011aafa32a89d636a863237e8e5e394a10213c8946092872636b86c63154ef754d93fe86495391b1c046abe8e5e8408496a398c620cb8d3e2c8840247a86c61ce8101315c36608f44f32758daa3f484f23f58c5604289be86c90ba3bd96a93f5cfd204289be315a1b2175c5d65794c57011863237e8e5eb518dfa0118632397823eabea10232a802a006836631584960cba47913cc4f25074fd3011aafa3978caa18c8dfa394a61eb13a06e7cb823e388802a00686e60d9849691e44f3011810a510863237e8d6e07e85be44b8f4e3f8a15613c4fcf07e85b6b454fb776584ce7614f9b2219f4a9ae4ef73e696993b4cce284d4a773d19ffd011c0463bd8a763b4a1f25be4f9b25aa2f53bdc0463bd8f0658a4f430d6857d3c1e5a20424ef729d810a44b8f5a464a3b13bcc1fa162912e3d38fe23bca4693b4ced2042804696896293bccd567bf4ed301195c93b3c0168f84a7739485fa011970629d4e0b35fa0d936ac6a6037803e32c8849317e2260b54c57a398365309c32ea424bef12286892e3ce5e394a5ea2bc8db52c3c63237ea3152a2eafa32c897f18c8dfa27682468c582d6aee9f2d080c5be0808d7672e47272a2a171077c9462a2a225042cb0e394897e5ab8b8e042872607781fa2fbac1a19c82127314befabe81fa3948e36309898e16f8c56317822a88f8f2e063902a059a26a9478bed317ce525228fe65384c5739485fe8479445309c1fa53d8b825f34b8f042aafa1c981de39489be7de8a620848dae25089663ba85fe2e385be16297cd2e3c1fa84798de72e472701187260778a869148b8d2fbd8aa5ec8fee5344b8f39496ad042c10a3948b0e5ab4b1328191f23d1a16925fc0461c9ce5258d410b084897e07781fa3b38ed60118e5e39489be04287267de8a622c4a0fa2e3472726f8e5239781de3b58ece25f810a08481fa01187264d393523a08b111c9ca563b38ed6394a4522e387264ec93ae3a047279148e5228d89767ff91663d38d56414a13e97a87c6961ad3a4c58b6a) (packedGroup 5 0x2c09e5a1ec8436049808a1268b8e111843e1b58cc63308a323b58eda1ca88221f988f23a6a22a2b28ab248e47e72c0ac651b5c6567968d1a1b589d20b0883232d86491b5ce721958b021ec87e63058c1224e8a5e3469e5a12681262ae8ac210f844602284361ab8136058889623d804a08386d621b8bd236c8ab23a895de57995da8e595e9225e1ee20c47e71f9a76521bcd1a049849a2e3844610f872a332817a192472b9fc808a3b58eda208ac0e2f4872a4ad8b71164d51a5819692164ad3d1ecde5a3468e7212683ea1ec48332c08cca7dc818a28d82c61ca892a1b547b37509b4606b9bd91b1d3fa8369515199cb8e25846571b1866634688322d08d1a2258cc21ec8ba2199886e20d8e72059843e2c38132122891e18c80362a78afe2eea85e89398869a08966573941e1958cfd2e3c0c67fa48971ec8ba2199886e20d8d1a2d08e722a688962478b0f12683720fa9d422228b0d247c132122a9d61d58bdd225c6c61998d1a20cc7f62e38e7224747b32e8886e20d8d1a2d08b060f887b11b1c43a2d08d1a2be8ba221b88361b187b31268bde04c8756a3fa9751b1cd1a2e8866621b883239c83720fa84461ec86c62c39d411ecdff21ec88967504ba339c9d422e881321998faa3468e722e38bd61fd8436a75848aab284f12f5cba22d0848a80a4ba31998d1a39c849a0dc83e20fa9d422e3879a2c3491f175891d2e3c89e22296692c3db4674d9cee1c28f3d225c88a225491f59a889e750466779686651ecca161fc46c71e687b2301ac79199cd1a12683ea21b88062d08b6a3208e7211c85fe247866630a8c062be8cc21b1aa4233e913a2e59d42226888e59296667fc8c7a5aa96ae8769691199c7f61ec966659a961e8e8aa2659b866658f4a8b2239d4121bcd1a2d08e723318a9a1b1886e5a9967e21d9d411d5c99a1d5486f2d08d1a4968e7224787f61ec966a597886e750491f39c843e74a48233aa8a1605846c78e88a6a2648bd5175ccbe6f544f3227951d085e54252c410b25da695005c01648e8016aba81fa0c0830e72a9c8d005c10a3c18015042c01604282163828a0a42ea16a3d3909a0c796922e39699085c04608582120058e5207e84f29148b8e637a6d913cc016042a6a25a44217005810a0858e5e12e8212011810a394a4521b18ef23f44217581a5925a44017011891e91495de01185d6378891e13c8636005810a2828e6227689d638d89be260a0ca3e690da3d2a0b220882160a3a10e))))) (packedGroup 0 0x6573468b4204d8656))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(2,14524141822477),(3,1803977871950617094),(5,66975412),(13,41494159),(15,51199119),(17,34291417268),(22,8953338234437175),(23,8636626584839842),(25,26345490949),(36,30655220373),(39,19253269896711),(41,261916201989457224854777549564937),(42,20210784423439),(55,105667),(56,539329297474671390233609),(66,65126489),(67,52514953),(68,75006495),(70,511956506921343010147788661766),(71,40025478671),(74,8811378329066123),(76,50691743),(77,195),(79,2310156276534588028047),(81,104107),(84,6803526734648457),(90,19253286961719),(96,25951556255),(98,54082703),(99,211743),(110,9577787692978700),(111,2356526289790286267554),(114,34273574542),(115,28369841842),(116,25270182413),(119,3736764768341519),(120,32932980379),(121,23932512403),(128,16787448310325),(132,92309),(133,3608447162931768862),(135,8777842686005445),(143,8672011196655782),(144,595841864647958121852769412),(148,11547631627301399),(151,37595654152),(153,37612711444),(154,6795092920142669832),(155,12116923011593),(156,13483394602147888),(157,11016496293518),(158,1792762621681473227908),(166,10622365727),(167,38402539030),(168,47000196),(169,33484804777),(173,3908425618297865),(178,11016497343630),(179,25543392915),(180,13078217174031),(181,13078081645710),(188,39209685029),(196,39354390026),(197,25280162357),(198,20079522631717),(199,45666839093),(200,1025597568283200200196),(201,32122949799),(207,15692244011652),(209,20210784423430),(210,20217230544935),(211,20217226874374),(212,1840990801406741001),(213,16516850673713),(215,7825802244214951),(216,30917873831),(217,30914203270),(218,20217631886863),(219,32827412),(233,13378805574196785),(239,15966584508457),(258,40024692234),(259,61429386),(266,13460100986733087),(298,4259435576538536648),(301,24474904213),(302,32528492723),(303,32527967890),(304,32528492178),(309,19739565137439),(316,16515248464424),(317,55404723),(322,64317077),(323,164667),(324,8328092875831),(326,32927468181),(334,6697561844907060),(335,8319551822711436),(339,34291942078),(341,10915271776421398),(346,34291142295),(347,25549431974),(348,17078481461),(352,16930540701334),(356,15417634504769),(360,4265087366884905),(362,2256100293730140728),(366,3027304756852862243336),(369,17557481424577),(373,4258729888161243213),(377,42176379939),(393,55465242143),(399,30913940105),(405,8425104534758031),(409,2272956331817466404490),(420,26267917541967),(429,11406618723912196),(430,11406619798702596),(432,3970500136137988229),(433,22590056488),(434,8460705125745373),(435,27432946308),(436,31326309001),(438,30655220356),(441,33887184549),(444,4439684908055109270),(446,16451656322694),(455,850138279326084241416),(457,17144227410103),(459,15833180768905),(460,4439755275993715350),(463,16383207117454),(465,10622352916),(469,8775229331048584),(470,15970888681608),(473,8739743891999),(476,5985186129328247820),(479,8396144941599),(480,7305831054646482452),(483,16592989691590),(485,16108059989642),(489,7516303142908365325),(495,38436355606),(496,11687544348772364),(497,17556950864097),(499,25279153804),(509,16245767637132),(512,8636626986706594),(515,16251108878),(516,16270010945),(517,50686547),(518,8327423885844),(519,4476191314312223),(522,25461303),(526,16383207118022),(527,14321487285390),(528,16383207117966),(529,16383207115918),(530,16383071587470),(533,4299171016777293),(536,16517131446849),(542,8742560889887),(543,32827404),(548,47274312265),(559,30458453),(562,7444210364902313015),(569,14786179920862793),(570,8330648251926),(571,13766482530950),(576,11970670340647492),(577,12371143236),(578,11970670340647444),(579,4184979315852874248),(582,8330924036664),(588,15491464790174),(596,16793494548),(598,26759229106),(599,12531145408052),(607,26892914772),(617,23376050819604),(619,8741141632827444),(620,15208045159162954),(625,17281662946454),(633,17416281227422),(637,17413995315870),(656,92332641),(657,4511531395053884570),(658,47270115416),(659,49345089),(662,30256771280),(663,15491466895520),(664,30256771232),(665,30256767136),(666,30255718560),(669,108046901),(670,12939140819507),(671,25279670325),(673,49717),(674,27959288397),(675,22967089926670),(676,7011619336587609122),(680,4546678509609978432),(681,25953921705),(684,16792828323893),(687,2347282469841447184432),(700,34290911969),(701,22276404709925),(708,4300063295445557),(711,53578405),(721,1197059743353617554962594),(728,8142874722520726),(729,7154040716105616388),(732,4548370185586037396),(736,7395884564),(740,6489307539484996105),(741,213845),(751,4494115958587740834),(761,17074703667368),(762,217929),(770,4602555018950068428),(776,4548367364044128286),(777,4602519489358691490),(786,188203),(787,8531211309384866),(789,125525),(790,8459120813904032),(799,3753900383104436232),(804,2021205844322177063),(805,20080727443977),(818,34154340046),(819,62740106),(851,34289319091),(852,17212950832818),(864,1206541459597744002912930),(869,34020880053),(874,17555866093214),(875,33888004788),(878,16383207119558),(891,4602484304986602658),(892,17212682104501),(898,24460421663),(900,25854794590273),(904,65399016),(908,13382521663546901),(924,25682068111),(925,13378667598354997),(928,8989156282301602),(930,4565996803046603418),(931,15966584522793),(936,34021169340),(940,20080727443972),(942,26267917806702),(943,26267917806654),(944,26267917802558),(945,34016178384),(946,13449173917031486),(947,47262347),(948,7516410623937001521),(951,34291182830),(952,34291182782),(953,2198916836179791387780),(954,34290130110),(955,17557083487415),(958,66682550),(959,203559),(960,1145719587597314974248),(962,74739231),(963,32936921749),(964,34288812751),(965,193345),(966,221977),(968,217873),(969,221969),(970,276136600307456858147800074),(973,37732252728),(975,5232362016805),(976,8671255282406038),(978,213789),(981,219933),(982,221981),(987,4475100085782),(988,221983),(990,201509),(991,203557),(995,16312469911717),(997,539384764021271092560930),(999,66421408),(1000,14292153034100775),(1001,199467),(1002,31319215759),(1005,12254092478485),(1011,24144425),(1015,148836232685332932127424279074),(1017,16262655541),(1018,211767),(1020,215863),(1021,7157583745567),(1022,204601),(1023,211771),(1024,213819),(1025,50686624),(1026,8605527997490),(1027,204607),(1028,14539542089475146),(1033,222017),(1036,7225763712521),(1037,187205),(1039,207685),(1040,208709),(1041,7498148007314492438),(1044,215881),(1045,12942927011468),(1046,219977),(1048,2292128675074182199),(1049,7588219999861902358),(1050,14680279577830474),(1052,15187352095),(1054,217933),(1055,30255718605),(1056,211791),(1057,3418942160256534),(1058,217935),(1059,16807652895),(1061,8744182538837),(1062,215893),(1063,174925),(1064,219989),(1066,7444104811786046486),(1067,215929),(1068,15102492042896458),(1069,2292129227782001166),(1070,16808962591),(1071,7281835314229838882),(1072,199535),(1073,208745),(1075,201581),(1081,7778344141368),(1082,39487557129),(1084,27702402701),(1085,20492642438671),(1086,7155734524663464994),(1088,1923158263898641611654178),(1091,203625),(1092,92336737),(1094,51036093044),(1097,208749),(1100,2237733707351869961),(1101,37612704278),(1104,217969),(1105,15594727956),(1107,204661),(1108,16455825723560),(1109,13042227732),(1110,5299729345556),(1112,6058740295692),(1113,59477),(1114,16372310777400),(1115,47214612),(1116,16270781983),(1117,12364299796),(1118,28368005286),(1120,74496085),(1121,17078435348),(1125,34154340069),(1126,15592368693),(1132,33483506381),(1133,17419645338300),(1134,26894749705),(1135,4473915578322809396),(1137,13218342826553),(1139,6627193233942674),(1140,17419501666997),(1141,2021525393107865103),(1142,8918235100058308),(1145,12815647305127461),(1147,22075208658485),(1149,2183901960995908116),(1150,11771251123330591),(1154,14525081391161),(1155,52514825),(1156,17074570515112),(1157,2183901962205174328),(1159,7590688892565879863),(1160,6784962644265967689),(1161,34020367043),(1167,55388813),(1168,17140191948447),(1169,31319215753),(1172,16524814699726),(1173,8917958606015136),(1174,16455824940209),(1176,16455825729186),(1177,34154317454),(1185,44110409),(1188,18960945741),(1191,12674084645129765),(1194,89188437),(1195,28367211157),(1198,11407237869474308),(1199,8989434393762466),(1200,45658188356),(1201,51036093036),(1203,4602590203447962274),(1204,16802689101),(1206,16524806540943),(1207,62740109),(1208,6627055124946571),(1209,8425308004898468),(1210,11424786975),(1211,8424486197093007),(1212,16452050296461),(1213,4440178865806094516),(1214,16867465722533),(1223,17419506909342),(1227,20218438504487),(1253,16455679697060),(1305,31320001161),(1375,26887628809),(1407,16243748065932),(1424,5639138527419912),(1459,6767930576764985),(1465,8878992902910521),(1473,8883530013665856),(1495,4548366539411483166),(1504,8738942892437561),(1541,6203463430070287),(1553,76423),(1558,16520375747153),(1569,8601642183781028),(1648,114368),(1702,4006809374648466470),(1724,3681564075375012490),(1737,211021),(1739,17418428455620),(1747,34017217212),(1748,1197059743847644161737890),(1773,3753197116437044233),(1779,4548366539411221022),(1808,26130479634524),(1813,76427),(1834,23929580069),(1843,12814753958240844),(1853,13081980261536),(1881,14040017214090),(1891,8388201361776266),(1892,16809241141),(1898,13766483055238),(1907,17144229513944),(1912,34020360894),(1917,4088820295309897),(1919,7983292783124),(1938,12461891996808),(1951,17419506904757),(1954,8950049109503552),(1977,27419548298),(1978,20079519484420),(1979,8918790100606652),(1980,92324437),(1981,38403337759),(1982,50497644599),(1984,33320501),(1985,8918308121838754),(1987,4602590340760058056),(1988,25543124622),(1989,12885191691639851),(1990,196383),(1991,4476814885404182),(1992,147225),(1994,37603274774),(1996,59087561),(1998,15489719176334),(1999,27836912270),(2000,30253355662),(2001,16383070510219),(2004,6038629745811559436),(2005,73701908),(2006,174877),(2007,16808978956),(2008,6838365632402564),(2009,13766487773828),(2010,8425243860378778),(2011,8636695169306792),(2012,17005985766591),(2013,16524812852395),(2014,33479309472),(2015,17350658478771),(2016,4511425704489727115),(2017,8495405637407428),(2018,1034912703362023575055),(2019,187179),(2020,32930621074),(2021,31326310597),(2023,7711229236749),(2024,203589),(2025,52529829),(2026,27432946341),(2028,153383),(2029,16930540704391),(2031,20287294825000),(2032,32130567823),(2033,26488164517),(2034,199463),(2035,20149855871528),(2036,30914203279),(2037,8742249091680424),(2038,8460704588861608),(2039,4439367835572841607),(2040,30252831392),(2043,3736558609911311),(2045,6415946449452596),(2046,12815647311435819),(2047,74492469),(2048,612804715951486085588665498),(2050,10351841726713381),(2051,17143951617705),(2052,8777703231672968),(2053,17487022118121),(2054,40026002959),(2055,581386830296207356271087766),(2056,13010546485288),(2059,16269995561),(2060,34291150495),(2061,19257710881800),(2063,147229),(2065,5849894119967),(2066,26130479638620),(2067,4476813812464688),(2068,4475102182934),(2069,8738860575),(2070,16270803511),(2071,17557482746016),(2073,219935),(2074,4566420599288202402),(2075,4602449191089046690),(2076,16808994913),(2077,34291176167),(2078,15592368660),(2079,34022474400),(2080,2301023607606325109909),(2081,8744181203487),(2082,174873),(2083,7982882515478),(2086,11759150178277958),(2087,32405565645),(2088,22321737),(2090,16257412628),(2091,17344989511183),(2092,213885),(2093,8177645703238280),(2094,16791661087),(2095,8744181219902),(2096,17077666359),(2097,4476814886206520),(2098,180321),(2099,17078447647),(2100,1090054355677896779784),(2101,17419645328060),(2102,30452255),(2103,211839),(2104,38271217686),(2105,33484825289),(2106,2356363878522562372770),(2107,13036190776),(2109,1357619695031260069248534),(2111,8742154566704),(2113,4602590409611642018),(2116,4265433113072184),(2117,4494221511301360290),(2118,17557487731388),(2120,146201),(2121,12362721288),(2122,8989434389563039),(2123,8989294401258658),(2126,8777913827689634),(2127,215833),(2128,4169151857939541654),(2129,17482160581193),(2130,5174288396266005526),(2131,16792828330037),(2134,4087720768448520),(2136,37600111636),(2137,567765169850526192391690),(2138,74496053),(2139,23450420045916),(2140,33484288183),(2142,8460291593560743),(2143,16524812864206),(2144,13237654829437496),(2145,21594306539061),(2146,42966741047),(2147,4477021053038654),(2148,16808978975),(2149,99678836),(2150,34290909813),(2151,34291184318),(2152,37600129046),(2153,34291969214),(2154,8606197248022),(2156,32405567689),(2157,16592452820682),(2158,16808979009),(2159,2201912642201478166),(2162,32132906127),(2163,16257409055),(2165,32830037),(2166,45666857557),(2167,34291940535),(2168,26130210142261),(2172,34290909781),(2173,74488340),(2174,3027449752200131940872),(2176,2183901959383445524),(2177,17078481439),(2178,33352735),(2179,6334020086294),(2180,110415051410020551738492961549480482),(2181,4406030335507504),(2183,17419646130381),(2184,17419646132941),(2185,65398935),(2186,17350251357876),(2187,45665790517),(2188,164633),(2189,22070777883668),(2190,74511892),(2193,25459743),(2194,8986884915424918),(2195,34290919640),(2196,28947167357496),(2197,4494256488447059094),(2198,22053726261),(2200,5912387943879447048),(2201,164637),(2203,15591567415),(2204,15591567382),(2205,15491466887326),(2206,16262654495),(2207,3100699038592020),(2209,145485),(2210,11969020535539732),(2211,50497638455),(2212,13237654151786025),(2213,34022478005),(2214,16593392080073),(2215,33341983),(2216,100204087),(2217,17419512426677),(2218,17419504545461),(2220,108330551),(2221,7530092552),(2222,4265433113081897),(2223,34016178336),(2225,34020377289),(2226,22310920),(2227,5849895956528),(2228,11427676713),(2229,17418838702235),(2230,8918925657080994),(2231,19732302418454),(2232,145493),(2233,75004959),(2235,16248049867460),(2236,8330924020255),(2237,16800328245),(2238,21247108239),(2239,4566385071184509096),(2240,16792832795817),(2241,4602449119003896482),(2242,8460291861991589),(2243,74512916),(2246,29220562311753),(2247,8670227180917398),(2248,34291936927),(2249,22585610886),(2250,4476745904320567),(2251,17144231355081),(2252,8318658069502604),(2253,4602449116050057890),(2254,34291942071),(2255,34291970750),(2257,6677214031391),(2258,10351428197436934),(2259,17077386774),(2260,16039741299332),(2261,34291155639),(2262,276136600307031751799606276),(2263,27295064541700),(2266,33320479),(2269,28672829470740),(2270,26267918593086),(2272,8601357806102),(2275,51430864984),(2278,74989070),(2279,33479309520),(2280,33479303328),(2281,1549980450121374890484232),(2283,27432946313),(2285,37612711432),(2287,16589230019214),(2288,7775921142815),(2289,16245767608389),(2290,26267917808190),(2291,51304526398),(2292,5280543270716836868),(2293,16270781960),(2294,17350658477796),(2295,8883537142993608),(2297,26882675334),(2298,26267917808238),(2300,12709269563033676),(2301,1035021108688100298792),(2303,16789602887733),(2304,5851509457449),(2305,4263157708367880),(2307,17418433174204),(2308,16245767606917),(2309,18710926761996),(2310,13449173917819471),(2311,13248581629667860),(2312,26267918593134),(2313,27417975433),(2314,13039860767),(2315,33484812405),(2316,26890807945),(2318,26881102468),(2322,34273584287),(2323,17548070436506),(2324,34284602015),(2325,17066899337279),(2326,1173570164624520418374),(2327,2256100293058013716),(2328,75038239),(2329,16524813914830),(2330,34290919649),(2331,37612726839),(2332,43098581000),(2333,55992920076),(2336,75001375),(2337,24217332791384),(2338,4474294773768),(2339,40024692237),(2341,34291184366),(2342,34291970798),(2343,34290913496),(2344,7444246582619846738),(2348,33484300969),(2349,17143552896681),(2350,32825933),(2352,32935873165),(2353,27432946317),(2354,7444245549811277389),(2356,11689678545656332),(2357,17209723291294),(2360,32936923333),(2362,6903672856501586966),(2363,2356472129889051885070),(2365,25028950543948),(2368,195401),(2369,4602202692574348450),(2371,43638870053),(2372,12102154865161),(2373,4601779719627959970),(2374,437583886993995954972191125559),(2375,38406995478),(2376,14389802781321),(2377,58802719),(2378,17144223994537),(2381,23398746485301),(2384,16270004791),(2385,4602448570858699938),(2386,4602590407456031394),(2388,2338007347180106777762),(2389,33335882),(2390,2337917134241624332996),(2392,47270111824),(2393,24268725296136),(2394,7754883078363205),(2395,16587347818665),(2396,16793496095),(2397,17143555266761),(2398,8918790100580529),(2401,37604060725),(2402,8918789685345461),(2403,30255718603),(2404,16799526453),(2410,92600852),(2411,32817749),(2412,16808978999),(2414,27686410886),(2418,33484298981),(2419,213589),(2420,180821),(2421,49749),(2422,34018282172),(2423,3500820990655270020),(2424,5138402540597583437),(2425,6633282058657472013),(2426,33484292791),(2427,33354271),(2428,26880053894),(2429,75299444),(2430,6415673073930374),(2432,22310934),(2433,13043280404),(2434,25471508),(2435,37595664916),(2436,37612704276),(2439,33483494071),(2440,8744182528085),(2441,10351832607),(2442,52238505482),(2443,49017280010),(2444,2021455027325916682),(2445,14327750679119948),(2448,8178472618662089),(2449,30256767175),(2450,8738594847),(2451,6203463699599374),(2452,74512908),(2453,2328763740058706799668),(2454,17077424183),(2455,30256763552),(2456,32405559968),(2457,8316799949293708),(2459,20080727443981),(2461,19253281713684),(2462,58556086),(2464,16792832002101),(2465,20075359522853),(2466,548792224456107534854156),(2468,17075377105061),(2470,8213862748890262),(2471,24469110335),(2472,32811573),(2473,31762997),(2475,37612720695),(2476,32405557920),(2481,15964425216585),(2482,42018901),(2484,42018869),(2485,17557085586079),(2487,2328763740059117857334),(2488,8738115297538132),(2490,2021525323583080973),(2491,8918926451892388),(2492,16249252831396),(2493,49358901),(2494,27417449609),(2495,27425315465),(2497,25456181),(2498,13041441300),(2499,17419639823036),(2500,34022726332),(2503,13457906113474078),(2507,8743764386847),(2509,17549015738547),(2510,73726484),(2511,2338025255404732774562),(2512,43103055894),(2514,5174290186064117270),(2515,10316732260993100),(2517,8495682662785167),(2518,1140271225408425574883471),(2519,27425315460),(2520,27417975428),(2521,27432132237),(2522,3735817413582200452),(2523,4566419219520252578),(2524,47277458000),(2526,25264680501),(2527,2021455024095250957),(2529,20079519484425),(2530,11291483990579),(2533,22833557555),(2535,23905463861),(2536,15968183312969),(2537,30255718093),(2538,18702455300104),(2539,8775843361131652),(2541,32122162831),(2542,52238241289),(2543,14178771287567),(2544,2301059674753244687010),(2545,62740111),(2547,4367838971614823586),(2549,20217226874383),(2550,17477337120296),(2552,6489131755068493864),(2553,6489096157701104168),(2555,4331881023840525965),(2558,32122162822),(2559,32122162825),(2560,32124522121),(2561,40025478669),(2562,52239291917),(2563,4584325795690396822),(2564,8741766837915785),(2565,31316856454),(2566,31316856457),(2567,24471752329),(2568,30914203273),(2570,12814822948522060),(2571,14182023462927),(2572,16520364744719),(2573,32125833383),(2574,7587727005261271560),(2575,40025478666),(2576,31320526473),(2577,8212343651896452),(2578,31320527015),(2579,22592426628),(2581,33342007),(2582,8035323900938884),(2584,15968870158984),(2585,16930540702879),(2588,34021171893),(2593,108330527),(2596,33479301792),(2597,25951559840),(2600,34022480053),(2602,4548369841988651156),(2603,215654397285196390114244065519650),(2604,5664837106086779002),(2606,34022474448),(2607,17419509793461),(2609,2292093695785997382),(2611,13766481484425),(2612,3898442473245577348),(2614,33065617046),(2615,16244139924024),(2617,4602519490029769378),(2618,25854794584129),(2619,22995090575),(2620,12943598102645),(2622,15973171958408),(2623,41492101),(2625,25280464532),(2626,8178604278108836),(2629,17549419966112),(2630,17549419966128),(2631,32397163708),(2632,4548366538067963924),(2633,16807674456),(2635,17557485631676),(2636,16383072345223),(2637,12943593892403),(2639,8883537142995660),(2640,17484837060127),(2641,16860475116164),(2642,12942928582765),(2645,17349986081484),(2646,34288008375),(2647,15415743135801),(2648,75013663),(2649,30655220365),(2651,42005033),(2652,33888004843),(2653,22586135172),(2654,17466038451743),(2655,29175148210),(2656,62215818),(2659,34113355295),(2660,7048435559879252),(2661,12529525106745),(2662,2291818250791670859912),(2663,32527967893),(2664,21243959942),(2665,16792832791188),(2666,16792832791061),(2668,8742248280051849),(2669,32931145907),(2670,577218765406926042336278),(2671,42012745),(2672,30922330279),(2675,25953391264),(2676,21243958409),(2681,31752735),(2682,16860475116173),(2683,8319615835904138),(2686,17557486942389),(2688,13378667734677589),(2689,4548370460463941780),(2690,14680279575993933),(2692,13237654554444343),(2693,34291178679),(2696,17349552931377),(2697,15489718126728),(2698,42979328568),(2699,30256766665),(2701,4566279105339288226),(2702,31863181509),(2703,12113723592752),(2706,8597930391458452),(2707,5851913163312),(2708,4474294773772),(2709,15186821688),(2713,47277458008),(2714,15490927663776),(2715,974489395753895337682975),(2716,8326482263071),(2717,42979328574),(2718,32810025081),(2720,6677617471519),(2721,17480558918718),(2722,34022482613),(2725,6330932289548),(2727,16802672159),(2728,39134349),(2729,38154844180),(2732,22314015),(2733,17413459769476),(2734,20218437193225),(2735,6055650159135),(2736,17557482732704),(2737,84211220),(2738,11429486858281),(2739,1163393298678892761524872),(2740,14940098106510),(2741,26745577164294),(2743,24202521234),(2745,17418824274580),(2747,74521108),(2749,1173364702221172109036182),(2750,34288009911),(2752,7226149638314630),(2753,31998188233),(2755,15968870158857),(2757,55405747),(2758,16385488820878),(2761,595927079599154979709465750),(2763,32237725777),(2766,22279223282185),(2768,8743779861054),(2769,7778344136233),(2772,17144227934409),(2774,33481150168),(2775,17350255012005),(2778,92324429),(2779,12364311071),(2781,17557489050319),(2782,13288139997343),(2783,8743776975903),(2784,8744179630623),(2785,14539888233848334),(2788,27701354121),(2789,113518604),(2790,89401356),(2791,61429391),(2792,16035841395332),(2795,3419217034484748),(2796,21247109770),(2798,54077071),(2799,13494286078537),(2800,12943195449397),(2801,27686410889),(2803,34291942047),(2804,30256767177),(2807,83919415),(2809,3898442473245580941),(2810,10505161318092839),(2811,20081801185813),(2813,12814753958238257),(2814,44111497),(2815,6203463415652367),(2816,26887657097),(2817,14327750947556430),(2819,31325260420),(2820,16792827275317),(2821,31316856463),(2822,34290916542),(2823,2021522502997528079),(2824,33482459829),(2825,33354305),(2827,4602449121966916770),(2829,17078452791),(2830,21998972988981),(2831,42177166386),(2832,13237654829437495),(2833,2328784010534050443444),(2835,17136699139222),(2836,7444423398232464973),(2837,17078477389),(2839,25276532777),(2840,49311273),(2842,8744167829535),(2844,9857674456866317),(2845,16271321653),(2847,6057931849224),(2848,2165675699789123087),(2849,26737658318351),(2850,49901219),(2851,17556945861792),(2852,17487022105231),(2853,28103220877),(2854,34288004767),(2858,74525261),(2860,4477017554959884),(2863,74492428),(2864,27417448068),(2865,27432917641),(2866,16265806398),(2870,42981425719),(2871,22315551),(2872,33472999081),(2874,32002907849),(2876,18423023689),(2877,2165675699789123078),(2880,13694432249957454),(2883,20748831),(2887,37604060713),(2888,37606420009),(2889,2338007347179695211682),(2890,4312491818902959254),(2892,8989296944317602),(2893,8988945826008214),(2894,8670640299928734),(2896,22315575),(2898,19596867807240),(2899,33483509464),(2900,8460291059062921),(2901,38268321302),(2902,15591572023),(2903,4157813842787862),(2904,926638045803243414742933066),(2905,600867978437466918002250),(2907,42286145),(2908,17144230560425),(2909,49741),(2910,17143555255977),(2913,18285351432),(2914,7444423398635118157),(2915,6203864581950501),(2916,41971241),(2921,13288273410100)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s30269,get4 s30269 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s30269 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (q (packedGroup 6 0xb13969e127a30e9948e7e178814a30a8406045a83e57f85eaa2c846a3eb951611c83362d980e60268cfa059827932cce4e39198cd25fc2e239045ab16889f259885aa25f8dfa2a1a0ca43590da43b818e3ff8f4a82c902632c962649b969a57681124b385ca0a394365a7866a052824618e8e0b3918e7e11c8c2aa2c857532cd62649b81365768112382943525fc97e589969a2b8ec265a8497f421966225f962649a92725a8969e1828ae125fcdea285922632c45ab25f85aa48dcdfa18c8ee23f7801516ad08683290d64368ffe8378f4a5a696a28f38e4e17f92365a7a0728c3a65235581ea05285a948dc5ee95b8dc654545ab1248c6e17a85a925fc97e2a195da5a8a29e50d81323f751cb124a895382c63a8cd4cb38aa8d963678946a36923525fc632a568bf6b228cb2037a335168ce0a4c0960225fa0ca437a13e42b8a8627c95da5a696968a3a3b61688b6a036a862545497f58092fe3788a8683290d6063a482472926e04d943618da6d62a9ad3217a897d472c016472527710192754c3ca1617c8c7aa4b4e0b3829303580882a5894e0b38290865808a3e04289f229290de84f90d6063a482b48943604c8aa654552bf580a2a25a850872a195d9382d66228f8e0a4c39301382d08638293122fdabce4af85fe89191dd4c4ca865d1530f3f78492a2586360b8530358092ffa1596a14adc9f229290d6063a0de920a71d382d08638296da5d197423788016aa791cb9b59461421ca864214e0b9c197be5f08e0a37880169b591c94a9c016925527f49ba11549dcf4a82c828e39f814aa5252376d48e2148cd13624ba2b93f7c5eaa474dcf5d098c607e85be72f4b6707d8b65371c5ce7974c2f17b8d9e8898c2d356d482961946130bcdea8aaa58a367a8be388868215f899ab08a17916ae8b214940e3172aa2a407a13e42b901a82c8f4a2828e4616a8d5a0a2a65239f81f607b814e30b8dce359a8ea24b8dc6038a035373cb762dba35a038822e80d47c72da87c510adf1a10a4ae338eab4227b898282faa6686390d643690ee3738dd6837a0b24098ec2710865e2b88bf23f7521b17aa6f126ae45a26a906116ec98a03c85b9483c6921dbad6142cd0b2463a1e12bde50e2bd51eb021aba146fc5ae2e34e8f16b858a550437b0de8e8d2e3d1c646f9701136c4da78f9d861399e5129eca7a79344ef73b9d16a6d84b675484ee71d44db2e39d961369e810ded20e47aa8420de9e1e0dd9dd50dec37ab63520f7659d760ed83866d5a84275851f347a9d9675d83b66d551eb47a9b7e0e79b7547ac3aa94446a71a986aa20e80dd472d4829c194611efc22a4aa90921a0818e1ef513b34d8b4234f512f0078042083a90544ae94250e50ff288aa09133de1672684ce78450d39f18d35432c9d686da2d92e0c1fa2e0509784e8e25421e8565b6502b07f95d9408c1420b25007084a6c93fbcdea889857d3f8cc06342a0153f6c61e5714313045831299b4fb772a8fb67234fd7355a1713f4cd5697a420b01d8209078c4f60784f9b8ff8f973e584e613a9c8d3e5dcbe13b9d95078c1e22774f5f022ac0d3c1ce4e1889cca9cb84ce7984ef711c81b60679bb53bcca968f64edb023867d3a6cb062f64e432fd8e1f17a8685348c59e5834d0708a898242148a31229519224c1eaa4d408f401808d1b1c0ea501462702385ea1a185fe124848a547952a04c95024fe862643586c6546889e224ab6a90a9d42542950e22895111b1c48a02385ea1a181324fe950212486c683395251b1e07e1b1952133ec89e9598a41248c89e341490f02dabfa06146c754786c624389928af8eb633e46c71b1810e2f98922914a916a9e8d566d180ea551917250146c7264a2be545952a5498d6a91486c5248c10e2f98921243c10e2f9950a483890d0c7c266468408f0c7866e12294fe387808e853850a348408f0238e1f7469d1213284d21339d2673a851a71a49c327689c29c34d5305d9f45348dd1a73a84e271a4cff227888a563408f023ac127e4801a141408f023a99e2a7833d0c7c68617c848a1a186528089526282a16a3d3909a0c7951533ed51e548952a54990965454cbf005a3552fdcde20058ee1248d58203a890d1eacae23e5442b185a37a3738dd62488e3a2898a0a821842ab2c8f6282c906a4b18bf62b887aa3e54c1330493f9317c602861850eb0e4c172cba359304d502186aab25454bef07f9f567ca4bd7390a4a239f4bbb31ea8a12e8c9969e9426784f921e07a8265018cae601890363104b8f13284d276e4b0f08482a214845131808511274ca0a8dd493b22da3a124ac2067ff891f7d689a5225c0b620b8821141c506a51486f336a829018cae601886b520cccda8fd482304e81851f9c7e66e79c320679d051f9c7e606981b66c047e76ca81a270a47b37419b3a06a9bd51cacd1a34787611b5cade0ec9ee9195c1160df82b50b1cd8e35442c339c8b42346865620bac927dc8cc60628a360b082c666e87327da88d228388d9) (packedGroup 6 0x63810a2d98dee17babce15385a217fa246099948137bd8c662f97be8a3a2928ed8b6aac3959d373d692042816e334d2d259848ab05c86e221aa4ed224c8aa6cb9b4e432462744e8d36189878633444979bd946105bd1aa125a66205b9695125d1aa05b82da37388927cc88c2283849631b84921898d361e18c8237b94b2533886a7a94def3938622adf489328394da08aa20a8d38dbe62e89967cc8ba28e78e2e619989a2138b6a3fd449737391aa0b6849605b85f219c9f3237b91b22244f073d1a88650d4def536986662f862203a9b9295c810e2a99739373c4965a84cb3149846607aaaa5309c62e19f496718b8681125c16e46aa4522598c265a59f3291488c23c4818a7a99c5206981a27899b8e125810d259df32283a8922988a66998896621388a6536986662e989a08a8ff6a58829a381a749309d69619ca09e25089c33b885ea005462734f87ee3d787f90a4cc2637b416f05b91aa18989c2a2485f219c85ea084a8920b68ba27cc829232c94625389f0207e94823f4836d32ccf064b34293037987262897460a481fa1d149c346a816e18988927f88a0e2988a66259884e22989c217a82129b849c317a82129b497465c4972e2de80ea25fe83a239489317c86720b685ea084889225f881e373497f6328f065cf48934c09461207e20642e9745189d1aa05b8cd67cc86262e8a892037867219e802d189d1aa7cca45205b85f217a80168d58216224862642e96da950971100bc9963a08de22bc802e2ad8306007830238b8bde04083ed09ccb7a32382721a44627631986e95097bd085d48208594dd13ade2619d9e8d0a4d1de3a094e5096cc8e42d416f09691aa7cca45218982924c384ea416969a207848a2a985fe8b98f623d9900209997be282816d207ccd6a658be6a649e7513ac29246a84ea5764627096930e46a8a0e7cc8ba28e7884e265a452378a46a38b818a3558b6a4c58a0a865836e7979c5246382563d59b8e0a3810e0fa831f0659e250a4c25a0a4863233591aa7cc8682122957e2f9810e6e8a9925a6429318c900e2fd897e44b8ba20378e81096d6a21e6809a270825a0a4881e0c79d1ea25a9ce189a99616797b90c7c2da0c7a36a08aa34e5ee431f52092b6537861e0c7481f62b810a5ed85a6996a2a28ca861e2da8b7a2df91a23559862565832aa18921e03e8b0d0a4c25a270879a0268e024748cb2207a89262d84c65ed98b28a8861e282919e3d2900282cac3e177a19639f849e1298d5630c852636181ea452a80a0a4481f096879a026881e5f098b608c8a0e2659f322e8a39e0b69872628884e539898aa58a0f63fd481f27091d232c825a1e6809a5a48a0e7cc8ba28e782da2139062188a36a20797a9418d48252c94ce2628c8e1b89a7e418532730a95fd096d33a096ab7a4c9533b46a825a0b693275a8931b50d822a8d39699416ccd653794b203a8b7a6e39eaa043a3de2dc832a01d8b0d096c9c24748dea46a8a0e2659f322e8a5ea8e79f7a38b8d5621382da2da905a09681ea0db9315416d8726288ff6539425b4c5a1967319e5e45f918e095825aa21905a533a26252c5317538986e3fd989d46ac79a3b6c09a5a449c33b691aa1e6809a4c584eb2708a0e08484ea31e8ea23aaa9b6395a692af049c32838a2e08489967cc8ba213a80de31e89c23a88eaaa6d8d9a27389d6396abc20c09fa6800a13a1ffa9ea2e98e2d4c5d8b67c097b546ac79a02697365b69746283a2a2376861e46891aa42ba0668b994620b69fe27de9712b10973d4c0d4e653885725374edb3b68a7b084a6f513ade5e7318a7a13a84e27ad86e676752ff7979cc629e84ea7e49eb53b6c79a02697365d18a0e4b3946218b82da7f89f7a5c4973e370891a1738ed94b3c62208aa2e68d384d65cf8ba25cb52b79c7948149de98e50d522318c897d403c24618c8dfab068bf680cad362a989da9ed82d5143c50e1764fb391389da80c4e7b633a29e5384cd31e28cd12d9e33a5a748935ee98c682e973d18ad3128a79461178c1aa73f45ab5efa482538416f82c8f4a391816d168d7ba92094dd14dd60a92094d90b4cdc28ae416f8c38e7a224927617841134ad94828a797c1026c5a216a809a05b8dfa2a1a0ca43590ee06390265899696576811250d824618e85365a78576391a0ca436a0b227c8e7e30a8f4a0a3814a0a290ee40990d63ff8a3ea2c847219a82560bb82d233e45378cf969a172aa2905be0ca43b902658996965a8860aa9d409b16a85a214d89f2194809a3ada33a49a92725a5969e2a1a0ca39195da43590da3ff8f4a82ca30e9948e7a39f81ea0528d5630a85ea57f8526545849ea2cac3e1788472045a83e0398fae3ec8cfa2d9900e05b8629026c9f259896965a889822a1a0ca393a29e57690d6437943683790ae414a13e026969a370a3ea906a2ba320967a545ab06acb96464888b7a84480ea0948d5609885eaa6a409b091813283290da82c8f4a4358ffe2a195da49c926a04d926e27c8c2e)) (q (packedGroup 6 0x1f182de33d47c736287c62184d8b2658d67378824618e92421608e811f1c7c617faa76340e5ce40647c72658de23ba8ee232089be296884e120a2e23d491664508d561f18d01356c59699da232a8a4c179758c16b379439094e1622268251305c6520bb8fb23054cf771d821274a851691a4cd32ae8cc530ccc7a8874c17975ad425814c0b08190292eded425224b77367a4692b8c5963cda67516ac32ab0f8e328c345135a6851216a4ad73188bb634f45135a687ca17280e22b88ad65a489f2444a0ee1448a8643590da43b85fe58095da3ff8f4a82c90260918dfa8c8828e19a969e0528e092b5cb765a7a3228b196022b596452ddcf1259e927249a8ab6580824618e8dfab26a03226f89da86ca44e0b596467f0ab9203a886a2718a566e74b6f16baabd2d9c79a9094ad7172a6ae88ca18921fc606aa540e30389695129c4a62b58b6520ac2de99740e35a6882a1f280e239a887d20ad69a1f285ca20a80e216a8b6ea95aa2a598901e7cca13e5e485ca246892e8684b6f8c88ae116ac11216a943520ad6965a68b6e1f28eda04280e220a8dca1658232281acda180a0aa883901640781ea5cd8fea42b85527bea2921278d5656585f6a924b6f5a687ca0388b6e2dd85cab09931217d9e5d2ddec2662d4b6f5808b6e8c880e12dbc7ca3b68a062238b6e62b94de1818d052dbc48217290e687394d52d9cd8a9ee91492ccccca7384b133938a264834ac32828e46180a18a31790164068ffe3d2a0b2b0f85de994a19639f84a62fe811630ca1652adcdca08c8a0a1728e46862860282aa1be405901a40781f607b84a63fa8ffe3d2a0b242ba13e15685de994a19639fa28e8ed80a20458d662fe8c1521fcdca08c85ca2638602b3691ee405901e3fa90ae84f855a154a292a84a28e8ed80a21298b6e2dd8d8aab59149038c0e25a7481f26380ea87e40e35a687ca5a5926a49c80e11dfc77e3ec47cb04496251dfc63a0918dfa22e8a5680cac9a276ad2a27145aba799625168cbca0caa90914dc32a57f84979d7845d099c012b30421722b8a6905bd6a21259679044c266085811228482da997816e59881566f6acc617c9b46a73957d125cc8e5a54217099816e598821605581128b1849614d94b216894cd14dc496085816e5988156044a2c614d85aaa219b2516ad6626289872168c8b622080ea705acc66e745373c49679125c16e598ad0e50d42170448536085899617c85a216a877e47791e29db8212125477f05b9662281a20aa218dbe3d1a2a685a95d9168ca1217185a2477a54916ac11217c93ba4eda76e084a6f65d145a308a8996284816e598854e1718de217fa54a8a9915a07e92c9085d31a5a88112284967aa8ba33a17ca11a3559696085969a45c960114dc16e5988a06201885e037853616a85a2393877e47794da9db8c8e2c4946116ac0de952a49a2ad8ac2331453705b9662217876e0558a0616a85a217c853516ac85e1db8a22393877e536ad6653745a3539907263045372848a068cea92e8468c2a35587ca41b907606390ae1689efa58042675a7853609985aa21f81120b6893a38e8a269ac816e5988a06207a28661599b6978487f04482da9ac816e207986a74a857217a971116ac11216a8535207d66205580ea6f6acc66d145ef055a65292e8f468ac960916ae4525a84537044816e59885aa26585ee14d881e4ec93ae53897be08a861a456a36a07e98ce8c19741207c16e59881562078eb69948f46837a8864ad481f05b9662055887e9948d563d1818e20794e692097c1207e46a04445375a785ee05b853659848173789dce30245ef5a7811216aa5ea355816e598815621f45ab05b966217b85aa0558f0699445ef05b96620448b32207816e59881562cc85ee04488163c497c25398f0a994481705b966217b81562818e469948f463d38f5a063a13e168898e2d98a221db877e26c88163564b675eaa4825334b3317b816e598969e14dc15692ea65280f853517bc26617b8492a4696a117bc16e598811209985ee207d8ce5388f12b43989d17bc5ea32f94e620798c916ad4e297b98c5099c16e598969e92e9695029cb3202941135a4826605b96622a1811216a95da2608d9ea2f85ee45581ea14c843a257c1321a0462b18b8c2d16ac16e334969d044c16e334966283290d60638a8616a811218a94628ce895e891411383290e245090d60638982367a8be17b8e2230a8b6a2d981129268c827bb85362218cf52d9e33a2d94cd32608cd116ac5aa4888e7927ac9ba2758ea5099d692421826605b96625a48dce27a8deeada90d683792bd37bd69e37b862e7784def0b891c927ac2665a48dce27a8dee17babce0b89d2937bd3b24eba0ca435818e16a86360a484922a68c620ce921927ac6323f742675a48dce099969e5a6816e598810a5a5915607a815683290ee3c990de42b90d683789ea22196a23938dc23aea2ba545aae63559216383825633981c52d9d2768919435099e0ca437a13e42b90d6) (packedGroup 6 0xaa142cb194931e2a38fd20b283a1110c9fe1d940f3b378046016814e110858237a8ae203c899646ca57690b86a903ce5d603c4ae307f8046016814e110858237a86522f2ad7a4598d5638a8946a03849e9758ae253a458337a94fa8b889764598f4a35590da8cbaa6652f8fd28b4ad7a50644430538bb60118a8e0168cd6459a5d6b0d8d56110816a46ca4b21604a8fb50948d1aad2aa426918a44694ba505a40253240f319482e650381fe45985c27198d56611a32e52d9daa03c9b31160c5821aa491f055891d269cc4e11845a312385a11e8c0ea16ba125053c14e26587a2179cdea179492b05581feae692a91e8c05a05a805a4598d5646c87a1247c91e0a047a3016a4b207fad421e881560a08f4e84f909a2699546170a60d1e8cd02552416b46ca575053c05a011814e27f81fe98181690e8cc5637a897607fa4b28cb9156564a2d261442cb3158c66285897627fa222275a2e22418f4a1ab90da92187ed06ecd56956416b2a382ca315816aaa2821231a8dea25d81fe27f86528cba4b206ea55624187a20bb9c6d0b2ea8a084816a315865224a8c66285879a0918dea07f8e6a33589fe888a32e27589da0a28f4e42692aa4b086ae2bb87fe0bb844a10f815e71b82ca7179c6290e8c466c4911e0e88f7e9e1492b07f82ee71a41bb612a2d2562416baa2816a25d89feb5096de5e9a556241892a1db86ae5e597ae2f1899a7e1416b31a897607f89fe285816a5b7a20e0a28e4e182a556241892e3d18f521da86ae8378f226cb87fe4768eca5eb814a06e979505aca1607fad5a08c816a1658d563b68f3288886ae3d289d6abb87fd2a3ed4245997ca3558dea8cba4b22a3414f9758046016814e2f593ce4f18f352f5ca2633589fe23881fe25d9166358860a8b88bd69554ae31828951110d166358897628989fe238930a4c1860a8b8a5562418f463d687a9053ce3625d8dee5ac405b1108ae2265805a5788976b50919a3f59609016c0460538ae2110865279f960a190805a4164d5bb5ba07d110cd5a08486523029cc61209c9e126844210f843210583723c24d5b2b8814e0118d5941dc88e9ea50632d885792b8c0462b8a5d60538e6a4a0927a3cd500f9899729143ce4e182850d3c2dbca7239cde0c49c91356c1fe79f8d9e27f8d5a4038f0a0a2500f4038482556828a3d38f4a388905284f901a2da8bd219a82525e7505b17d9e8d3f4ecde53b4fb317da3013cde2e2955860a39391663d18f4e3d28c033ffa0de426901a1778c02176414f05396ba011814e5af89fe1828a2623889768b8a55624191664a3928a3d18f5a35887ab83791921ea4f2b25ba749340c4763ec414f053aa2201196ca182866334086611a7c26206bacbd053c14e3cd45e790b9165053ec561208e3a28989fe238860a83fa216aa586623218c8a3238d6235e814e4058ffe40485e61a78f293cdcf360118fd241681fe4039529416c99627f81fe37a828a0db8f4e3d28d56414a13e406a00e38aaa2a59690272da825112aca0e12a50232298db92d8c9622d8a9c1403c5c2039a472a8a4fd35858d5b07f89763564fb317080e69224f370118ae23cda5d65a94f5f0bb9d293cde2e23c2c60a3d2901aa9d4c033008d4225d89fe3af865e375a2112f5c9063d18f5a254869e83791920bf87ab8de92c62f58dd61e887a93c1cb022f74e3797598d92b8e5d65ac4a8f61ea2d256b463b3899f6e38b459385b890905ac97605a458318481fe25d8ae1143c50e19844fb17da7110cccc769f3410b12096b5011cf06164810a3c28652011a031042c5923c28f0613e810a3c4859218e82468c8a032b2689be2768c8286c82d6059a2e23d190820cc98aa2a398810cccf0604284fa37e824680cac9a18e89da0b58f1203785820a48e3607f897627fa2e2241836e3d686ae355919239f8c2a39ea7b6a3983322c844fb13e85923c2ecde51044fb3c1810a091863a07f859213ea032b2689be27682d639e92daa8b882e5ad96522269cd513ecf06042824618e8dfa6118e7a80cac9a26f89da3988b5a0b58cc6a8b882e15da3e612b84faaa89ea670081ae6e34f07164ad425834ad71238ad53bacdfa18e8ee227682ee913410b164810a27f96aa9748a493b6c9fe7caa08a4b04ea70f58e7b37e863aa194e3301cac020584e0f5b4ad0e5b54e0b333a7c64084df311791ea1194baf117a9ea1194b9b0588461164e1f216447c74298f5a8b846ab500947a900947d164c59219482ee40145931f186520bb85923ec86a9164c7c6378a0e619482ee3829166355a4b2164810e46e9b451aac6aa315852a2e646ab1aa8da92e6ce222e68bae81ba12e37c4e0baa287c537be5d2a994593378a0e6388a4b214a8bae25dac2e951a0ea17f849e164ad42555a2d25e64593164aa664358ffeb0f452b0c3801e01083020838529373d3864e0a50536fddce2848d9a3a74cd32ab8cd133de12e92545ab3d2900282c85a9305e42e81e47c71f18c15218c99692747c719481fe))) (q (q (packedGroup 6 0x194882a23442ff13e85c10a3cc3257842371708a128b18f12230a9fa1708e521988c3208dad0e57542375c788aa5c341f35cbad0e598414f5af86620a585c219489e622d88c259dad0eb3798a1003c662170814e2848a2a011816e0e8a9fa17d80e2582a11a238897227f8dca1669ef6183859608d8d563d88f660bf8f4a2e590ae3fc90662428902385855a02c81f22b68702003828d0e8c6620a585c219489e630c9ff60e8960a22d88c238343a3198a62619882367bd8046372829617086522798c3205b83a220680e10e8e2c622d88c20e89661053c14e19486620a586461818669053c6620a585c230c86525ba97465d889e6230814d198c65a198822d19ad05a170466324a816e14485c20118812877a32217f866219a481305b8512011ad42204960924ac5c205b85123948a1231a8c563a7422f30c95ee24a8bb608b4c5f2c3aae508bc16e14492b208b492b17085f605b8512a1ca40e355892a59d4bb712096bd206ea72011466b172a2cd170cc5e097866aa8889fe01181fe172a2ca20685c259588c679c466b4a8822d097cbb6317422f01185ca07f89fe25ca27e19a892e089822e406901e8808f4a2e5a13e8948d720a08b7609787120034c5f05b8511313ce4642c4c47084a92130cc04605ba6a6144465f1978f163844c032cd8c9d0d4c37e0d44beb1ea9bcd1a9c6a63b94bd719491bd21bcad221b472737a872520ccdfab4d46d727f8831014c0521b542c737782c52ede1ba0114b7727f92c12b8c0564ae4abf022a35128cd112011416f380816d278e49a3288caaadd80de81a49076a79a99054c13a05448cb26388c921ae0aa011483325d89051eace025d746f32ca88311b2c86a3fd46ab99398160679641198c48250f465bb098045182c60a5b245c306d81aea9445bb0659b0d16be9e651145ab33b9ea9165c2368529ef5143ca3237f86f1011c16e01196990e9c01680c435707e87a905bc04605b86620d583a510ae2da46d435746c8996194931e10a835637aa4b695d8e26355943618585a90d5c42a194931e1438356355a0865a743570d5969d10ad6a216b9436194899689d89be26e859646c96623c4860636aa4963208ca232a927e95d842916be46a5a845ab821959e61b822a8b985c28b74357b1a835692c85c2553450f520ac36538447b282900910ae2e6adb8f6a5c4a31a5cb43a705b86623568046198816e50d85aea5e969e16e842a143847a8b98f6282c85aa0e9ab8116ac5aa568442b4e8939e630842a8b945bb08a8f6d143ca0a143ab6e2af450f282850e8b997463d88e3a3b4ab8116bd436866969e181a5f68b94597278a275160cde22659dce1b2450f08a85ae814447717fab6d0d5c596815416f011866205ba8ba2138a120d5a32279f850e46ca1b2b5e966255f8a06055828e3d48f229ea8476545450f1e895da143860a1aa450f0848dea265858207e85aeb388e2e72598720fa80ea6c54357a2e835622d85ba037926e8414357a2ea07e28e850e378a12a8cfa49a39485fe0ae82b20af8b7608483561e88a12a2e899607e85ae196901a4078f4a84f8282097815606480ea598993a22e8c322589f6a4d6ad251e8c4825a543575b683561658232196901a4078f4a84fa286868966222e971116ed1b259881562818a1286c85baaa2860a393828e3d18f4e3ffa13e2b896da5e481fa1e84ae3861859608ca1a25c445bb5f098721658232838828d160c84e630974656881fa16b80e63f3825e2818f3a5988bea22988ba62885ba61c450fa2e850ea2e8582582860a120aa7683f901a3238f4a5eaa2862299661160ce4e830450f63097c212086021658232196901a4078f4a84fa286868966222e987105bc0465a780461988a3a194816e143824616085fa256c21273181fa40a4583b5e8dea46c899695d8e2655f810e6e3991213f9061143d1b259881569948f4a406abde580416f01186622658582362816e5a88ae23209696b158482598aa6aac6902214382be127895905bc16e5a88ae338e9696120860a813458301186622b896627cc85825804ae3055a4ba582abde899a651160c046160823216598669d0abdd2b0ebba7c447ab1808c5eab1ac39198c046198ad7602646ab39381fa16ba0c6197892e245a235198c0465a4458301185962b0410b1ab86a9011c5820118109016cc6a46d848e9bb40470168046182897639a89fe393a2e2241a5564598f463d38f4a1a59296300410b01684c60118a2627f88e225d8ae24598d62182810a335a2e2241a5563d18f5a1a592961ea410b0168046182810a1984ae325d805a01189fe4f993ea393860a8b891663d18f4e3ffa0de42685de1768ebe3b08bfe3508dd6a2b4a8f220aa4d160c04601685825794767288a4c91aac76a1fb4583393860a08189fe0a28f463ff85da3d2901a8378ebe19789161349199011c05a01196c50e8d70e3ca971d0b2c156aa5414f811900d03ce13a9f0405b016814e01180f2b3786524c782e60b2860a) (packedGroup 6 0x45841e781466b28f88de06b9ea5198c7b61ee9ea61ce9e99197c3ae797465b0ea9e5d191c49a19dac5e02346177a68ae27a9460f7778bf247540b32cf80b20d3460b0da9ddd181c82e7dd42172648215180cc1eae745db03986c5172de5e767ac5e0eaa8026e345c33078e65156c00e2818a0a5fd410b2388b7604289b10d0c232b478262858957a036a0125f942cb0038156525404b0b2804a0d085c2172ada615645cb1549185170c04a0b285c20d0d5ee01282ca5ac85ca0d0a5ea165cd5683681110d0c11283685960d045cb2e0961513eea2e5a342cb01281f20b2800e57285ca17682964c784f9176c00e9a89625172c00e57281fa188822a00391762689f1e3709631170c112a218a7516bc14a1ab9161166c91e5f844d7b43980505bc4d6323a51e47e892e42291a6908404b012816e165c5f21564573169944d05bc316012816e0b2455703a80e65574483281885a2c4416f05b8a7909cd62e323962105bc272003848252b949e05b94a6134c996179448309c81fa12085be15584d22658dea3898d56003916658944d308485be16d824628481fa00395724d293461448e4e25da07a8b88d563e584d23d1832e1138ffe3a785da8b685fe0114557003983e607899637a8976305448307e916d09cc1f20039f0257c404b012827212095dd154c1fe044448301282725ab804a09c85565ac441716d858a55442731058272120947251d8e3a265855251aa4ba5169f322e8907e515945e213898a03a817a5138dea97a8e2e3558b6a446a502898455346c945a05a8551156c1ee0444553515a0a20444483105827215494fa07e899615c94f21209f32532815622382823d1855a53488ae1ba9f42af99c15156c88e3238e4eb14448315c94f253e81fa52e855a03a8ba212094d115cc1fa46c816a156d4ca52e891e044455738e9d9204445539a88111129d5e232395d5105c272105946e51c9476282a622044441707e82720848dae2fa9ce509cc2da401811105bcdc2b1d404b09c82ca05b804a0c5417b2628dda129404b0038552606897623881f207e85565e1804a5fd815624782825f88f4e3d4909a3c892aa355a00e05a957660c847e0399075012c00e15481f260688e225d85565e18dea091934e4d4821207e8996283855a2298786105a31e7cf88f605d817a012815e1b0441700397e203a85fa105455b46c800e60c980a3238b31155ca2607e800e08c8dda9618f2e3cca0de42a8f4a1b7a23a0a08eba0558c825fd902246c980a3239831154c1f238e9d9214bc00e58944fb0039635129cc8e1b889a9120cc8e3329ce290c9ba509cc2720c54417731a4326e3427309c800e5c2984260f83f735b81fa274915e3cca41d09cc00e58c857258d425b2de89862268dc209688e61b88272414819e1c843a3003962d0d5c14a8f1434335f8d76638431700395c908bc22e46390a288b81110b2c00e58a428f0c5811107cc00e58e416f0039425011cdfe3d0400f011800e07c85f6293400f003804626385caaa0828e05b941d0a3ca86003c00e577816e011898e0b286062db416f07c816e17d8a4e01141ef08481fe731416f07c816e8c881ee196828d097ca8657b41ef05b81f28c881ed07cc25e07c85ae01141f305b825e003865207c83423ba86090d0ecca01141f307b816e011800e194a9e63ba943907bc65a07c416f05b81ee28c90da07dcf4a8b8851107bc00e07b960639a804626385ca372835608cad42af7860219790164078fea42ba13e154855a0e884a68ed41ef0039606011898e172800e1948dca0d5823221aabde18081ea07b81f6405901e1978fea42ba13e355855215685560e8a3b612783420e680a22da80da12084fa0ca852e0fd843e10582ee66d99be73b9bda73e88caafb81161a6a3d113ec00e011922a2ad95a912ac32a12383f5120c00e01197524b58ab5110c32a17d8c5d0e8cdca1668e190bfcd6a03842cb00394390a3ca324368b96011a53657b422f282a1e107cd6b2003c00e07c422327f8a06598400f1988296194800e1858eb6192866907cc22200386620a585c205b865207c822e08dc8b627941f31988c3211081f1088c6620038296170816e194822208bc442038422323089e5003c23619882961708a1228b822e394a4d619489e60038482335816e03889fe0a382ca8778d9617fa3c2aa58f6e17d81560889d2a6a08eaa597925e295850e7c142cb011800e335816e03889fe120822e08d828e19885c29928a120b2aa2e7c3887e05585f69e8978d0b2c482992860621fa3c205597a10a3c5c230c828e87785fe0b295d10a3c662992829630c96d27fd82c908dc6620a585c2194822e2798e5200384829928c327cc88a613e8e5208d8dfa57588aa57342370a59ff6a9b414f46584a9003c00e05386620a585c219489e62848a2e394a4d637e82360a385c239486620a586522798dfaa8582360bf8d9605b80e2213a1ca28485f68468eaa3558da630a83a29419f423739df64d943a3)) (q (packedGroup 6 0x380837e003806e7009dde7ab9d9e99b8f823fe849a1919e8e797854217484c60a340ab0df806e1a580aa7009dde7ab84127818bfa0d49b8e13c807a7aa8b2e7fb9c5202d81061bf86621bc9eb21c09ea633a951d0d4c412781811611c80a2126808e13a9e5e150a83e7ec834502addde0df806e7009eae767846a99b8f767f28f8640f86960d49b8e1919e8e797a00a1509eb202a9c522259ea61eda9769048cfe56243537678aea77780a21919e8e797a00a1509eb20d4a34a02a8b267aa9c522f686062c086151a5c37e124838300395050dfc06e7778382b179c020e49b8e01e9e5e0e59eaa0df9ea6a5d8a3113ce9b22c48be61049ea67ac87427818cde7e79e990e0c06e7009eaeb179dde0e0882a7aa4383335800e7778d2a3469ea67ac84121248b362fc9e06045840a58a8fba21cac050dfc8ce0c6c07a1b0874a236810629da93101bc41a01b814a11c9eae7779e062fe843676786460c681660df951a27c84f2aeb437f0df83826e39eaa243a8ce9098696ac1431b7779e8e10d9c5243d8fae3bfac5e0c680a901bc41a10d806e3468d1e7ab9dde7819d9e7aa9ea62fe8b2e0e0800221b9fee7a6a766714406f1249eae7779d9e7ac800e541962a0df83826e39eaa34a806e7a9888a5874c17034a01d300ce2e266810d2edcb067f64ba34829a492e4cbfa3e847176e19afa0669b091c1c7067a587166e047071c1870a6e2463f01e863e02fa7aeb5348b3a3388b2af14b83306a4652dbcb2e2e14b3f0689c3d2cccb422d48e2d15acaaeb1143ef28d83ee97e856a7f74b132c19fd5090ca3a0904af72d08b062f8470f1c39b860699b09274c9d270b4ae301ea84d2b7df6215e4adb408893e9e940ff25389ce3b740bb02e80fd2adda7a69b88fe65f4a933e9abe929edfbeaae49d30679b3521bc70626a47df2baa74e325470f06d819e7134703a009dde0f7870271484127818bfa7fb470320b890d0c6c5427974003000843676740031069e062fe879a1b19b8ea009dde0e0a8027778b2e1069e062fe8ad27fb9c5202da5ba20b9ea633a8c3e445911e7f28f7e4438eb20c68b86000a77a8d246c72b4879a0148f863e2903e449ab3a30f9e9a33a87de7a946977ab84361728436767841a7818aea2d08d1a1a59c52b218f7632582f26e39e9a0fa87423c1469710d9d9e79786966e383ea01ca9751a5e7863dd9fca0289d2a39c9e8e1508345196c192700406f0fa9d9e2ba8bf21e6841a781865a7778b3601b9c52b179fed01bcaea02da8ce27486fe1d09ea67a69cce01b90361ad465b3ea86ba7149ea68069f8e73346133ea9c528068fae3df865a325434f0699c51074c89607440af7ab9eaa1e687de02b8ad27898cee1e686c6777838e2cb83761099e0502bde9a7ab9eaa7899a7e6a19eb229e9dde0e382f62ca8bf21a58ad233b86f221b870e1c0911644791267f290c22a4910e3f2932e0d38c9a3748e4a2e1848618480ae93aa3c929ec07a7ab9e2602f83ca04186fe1c886f129dc0b604146c31d286c11f8c386797454778183772fea6363e84007767806e7ab9e262ba9a7e6a186ba77783763ac8f3e2bd8f763e2896e7f28fa6449abf67ac92de781a83e02c80061519e5d1aec0be0f689d1152c7e223245472fe8ae63dd8f863e29fca3e9903e4498346a0f86ba310854a151812227e8e46a6e481b1f79e9a2b9879aafd91164479fca3e99fa2aaeab3a7779eaa2d383ce1099e060478819293c1b67a94a330669c51240c1ae70048cb06a9c0120ac39679743930e49e5d1b0cd161b048230328821197c65e20a48ab10d9d9e1069e0628f9b8e22a9ea62408c963dd8fa6232811e71448cb10d9d9e3258f8a4318f763e99fca2ba841a781a7664bb9e9a7ac88caafa88de77786fe3ea88e67aa4a2b05881260679c51279c25679749a32b78b2e4a791064429fca3de834e0009ee9197c8ce1979ea920ac41a7818aea2fe88ce7aa89a21bf873a7a6882a0bc9eb23e290c623949a32339eaa01c841a78188de3479eb22ca848ea33810671480be7fb9ddd233cd2ab54460f0dc8426781860e201deaa1c8c3ba797460f2fe874a27488de233a8ce02f8cd634588067149dde7ac811e3128c01182de267aba5227a68ae61099e0618286fe1d289a27aa9c5233b811e7e28fae777910e2e28b2618f460b1099e067899eae23788ce2018722714860e0479eaa34c8fae32b8efe18f8609183ccd60f989d234580be1839eb1274c072a1149ab1eb8f3d268deae7aa8ad27898cee1099e062fe898677792f27ac8d329f98b2a2359106201ad01261cb2e2e290c63e8492b9d688dd240dd9e1969b8d239ccda9f848cb3358d2a3479eaa7ac87129f848ab7679b8e22a9e9a1969b8e3258f8a431a9662c08b167aa9eb62e49e5d22add9e6e3870a1eb865a3cf487f0649c5121ade2670081b27a9482b4bba8027149dde0e0ac863dd82f1206dfd271448130e79e5d1c8c07a02da7560f981051b1c3ca9ff46c32d083e68c2469b) (packedGroup 6 0x184660d1a7b6714811e3e98fbe12181a60679ea66e38d1602b43471198d3234d8b4e1ae9b8e7f4834e714431b001805603484925479a8a6a09e5e0c49eaa0f08ae26e343132c18152a1240d311780567678006124951e01bde5e0ea83ae0344057001805601b83c60f383ca7899b8e0d3846671483124bc8a4d0c4cd320e8406f0159eae7818bfa0038006767846a11783d60f4848e7aa9b8e60886c622a4057781800e7ab80060c48056789846601ba7b6714811e3e98fbe121819e0699b8e7a986c202bc0ae183406f0c480561199e5e0039e26001806e55b83ba0ed80d37aaa81a6e3406f7ac80867899eae0018d3234d86ba6e3881a28a40570c4800601b8b5aa00a7b60d9836271480d60349e5e6e3800e6a29a820d1956e01583190d1db8e34781a27a9406f0c49e06003806e58b431b0f09ea901bde5e7ac9eae2fe800610d9c020c68e0218f9b8e01b9eaa2b48b2a0f08b86055a3f101bcfaa34a806d0c6c00e79780060c69eaa2b89b8e0f095050c6deb20038b4e3ea8d2a2c18be27149ea61cf880a58843137ab9e062fe8006767846a11783122d6a8020d99b8e17283450c4de067ab9d9e117846a2ba8bfa001831230f879a797831a12643471f7879a099431b0039eae0018266a059eaa34b83ae19788aa55a43137ac91164478fa63dfa01a7148faa1269eaa34b88b20149b8d0bdc0ca0afa9a1077c2bea3b41231c381226db41c30f3874a01e9f6501bc06e1c541532d3a8160358c15015cb06807403310d83d63ea8b4e0c18d1aa0da816092801200c80d6099805637ea51618c8ee28928afe005a97e0a88531015d1963329f3e7f6400701583727ab9dde0038f5e0d49e26070800670081de7aa8cee1419c520548345077deae7899c0200383720659c5204e846e0f99b8e0c68cce7ac4007777800610983f1001c12e7899eae0778cd63388cf27ac9ea62d0860671484267898abe7a6819e6e3929200141df78983720779c520bd81526e341c30d49e260039eae01583727818bfa0709c0292383123e99d9e06a8fbe6e384860f985a9070c3527819e260039dde7ab80560dc836a7aa8b2e2b48cee07085060dd9b8e2d99c510dac3521179dde7898f5e0039eae01583720f99b8e1a0834e0c681327149eb28728a4d0d4cf5e1228055070deae7898cee00381c10d3c19e789434706a9b8d0bdc00e0c69eb206d9ea6028cd1602841df0dc81de76783e60a3c19e6e341df0038aea1218fc63f08f7e3bf90ce9e182f29f59b8e7a6a4f61e686d1074c9de0508ccd048cb3e78840bb2749d0102cce529c440a32d0860501bc06e6ff8192713406f06b81a26ec405701b9eae7779e2607480567aa838e02880b201e80ba700846621a8196714889629d9eb21bf86621bc40bb7899eaa0e381d27ab8cee02880b22b4856e1099ea6781828e2fe86fe26140b3789838e7ab8cee0039d9e11b89a212186fe3f1a8ce3bf836a71440a3789838e2cb9b8e02c88ca0e380a27ab8cee48b8ad22cb82f6109837e7818ea27ad8bfa3e895b6440acf502cdb8e7ab9e2633b8352293405701b9dde0749e267ab87e20159b8e02c951e33c8ce27a986c27ac40b30159b8e7ab9e261f89d9e11b80b27a9874a2af8e327a6879a00140b30a386fe1d089aa7a6405707480ba3809e267ab81de23281b67a9800e1f8831a7ac8bb61cd9e9a0158ae61bf80a269f9a8647a8426131837e7819eb62fe819e714882e235879a1ad902e40e903e4109fca3e9914e4488fa202c8346a0f8c422a08b3a08c81222828e6e36188faa6e41df78987e207740bb7ab9e261f89a8a6a08be61bf834e6e3a9b21d0874e7a99e9a33c87ae26a958e767a41202eaaf50d3deae78987e200381de2c49eb20c6cce229e41df7899eae767845e3258f767f2aaba0679eb206d9c522d086067a941d37899eae33581d238081de7aa8d3e34c8b2e2b4838eb208b8671491067f28fa60c68546225856e781a806700431b43a9b8d077de260038bc61f881de6e3831a3459ea60d38466069a7c6714434f7a99e260a3e8ce0d341df1f8828d074ccd678981de7aa8d3e34c838e13c854615b9c02074846515bc0ae1824547789838e003845e2259c52141dfbe0da44f333581de7aa8d3e2cb9e260e383526e388ca7899eaa0e39eae2b48b2e34f8cd613c86fe2e284264318b9278144f37899eaa0e39eae2b48b2e0679c5224a84261e685450dfc51a2799cc50d4db8e7ab8ad27899d9e0148f8a11b819e4319c522e2ac96aef41df789800e077828e6e3831a3459ea60699c523459ea62d0a8127a6835201ea9750d4deae767846e26a86fea33431b7898cd60038d367ac874ab079c5229da8ce01e846d0a3ccd629e9eb23458a4d077c7e278941c37ef90e902ac0ee5f8406f1a580aa0df806e7009dde7ab84720a384120d49e066e38bfa01e81c202384ea19d9e5e15095023fb850615b41c36e3800e55b956a0558a42227956243b9ea63c9831a07081de7aa428f1a580aa)))) (q (q (q (packedGroup 6 0x6e8a0e7cc83460e29f0eab085feaaca6c6524434700383465f643c3003963200381ba04283f28c884120f09622226800e207905e3c6a6ae57c44130039f3258643f30e281090f0c5120d1c0ea00381fe17d834690196fd0e2ca3e17d804906ec10a2308a0e14487c63198b764aa86ae06e410b283810a2298786144838a1ab86d507dd7de6018746529410b0039632003810a0f09f3260c980a5f8889a20781f6413410b0038a0e23085120fc983a6018e4628881090fcc5120f6e1d658d43d703a889a6e743c7b2681ca4b68e790f0e1d614443af08c83ad030c0c27ce42b727e82b5074ce463808512074918e428a1d90edcb7a219897d0ebc97607fad4a0a042f3323a262412904e41482f23d2913e979a6510ead77216795610e6c97607f82610e4c9768b881feb52438b1fb84561fc437f00393290dac00e527436700394910d4c212080431f45f918e0638f568b9828a07f831e607434f5b39781042c8e227f81fe042828a1158f463d39012426876a95a8b750d0c55a25d81fe459828a3558f463d3a0de84f909a2dd86ae0d0a2a25e185ee5dc43430d097890d1d82e16f96fd0bfc97607fad4a8c3427338082fe423424f09c9639031c0c609343276cc85e26f4431f188949d0c6d706311426b2268b7a03a826a860431308aa6010bec1fe28282fa849823203a976d0bec1fe9ce9f29042c10a46042f751b971a1d197310bcc876ae1410b3d38f5a42681090b0dd3e74281b66d042b728096610a3c1a606c9aed08ec1ae6eb41d327eaa01014cf5e000c23a0749b8e00082b61079e060a3a7b63ea843a7ac9eaa7678bfe11180527008f761a6a6290adc48a08e428f0bc823909dc8be044423b0bd81d36e3800277781d208e8d123499eb20ad9ea908ec1d23359dde6e3800e789838a08e8a7a7ac423b6e381d278980023438a4d074ddde6e3800209d823a0749eaa0a39eb20adc41e78182b61119c010adc39a000869a0ad428f6e3839a0bc82c27a9839a0a3951e546888654342c3000882e4bb88da1e687da10e86fe7a68f3e76741d308e82766e39dde00083121079e060749eb20b0844600042c3700865610e9d9d074c0022be9b8e48482fa3f8839220b81d21a882c2480a5450c4c23a0bcdb8e0bc9c510becb4249642f30008446196423b7779b8e0039e260e2823a7acaaba06d8f927a98f7a0bc9eaa3398a790bcde260e282f2000423b08e9b8e7898a4e00081aa9fb9c0109dc48a09d428f1e6800240c9e9a1fa890109ddb8e09d9ea606d9e2509dc2767779b8e0ff9e260dc80020a39eb2aae8f923de82f3152800223787367a681aa700842e78184529a19d9d0a3cc0620ba46509dc48a08edc520d39b8d01bc70601b40bfa088b5e02fa81630040af2f7899a02b41df003982d074cc062d0915233188361d541c328d8ed607440af81a909501bde9e6e187127a4405701b805602b4103055a2b5034c23a09d406f01b9bb102bdc3e0669e2101bdbea0699bfd009c02697c405706c819671340330a98101001cb0a9724003001800200c841278980560f29b8e10988c9015c0060008326001803200084127899eae7ac8ce2015951e001800200c8412789806e714ac16201406f00c80021099c02104831d015c4127898d3234dac16070805500cc00200c92e602b806e0dc9d9e7ab803278980020019eb20349eaa34ca6660528b2a2fc8ce22ba800e1218f025a98fc63ef8fc22828f7e44390c24338c960bc88e6327abf625e871d034de260f6868e1a09b8e06781de71440af00c800211b812e33380320039eae7899eb2338962e7ab80327899eb2338806e0dc9d9e003800634c83da6e39fce325406f7ab8032000800602b846e01b9e260c99eb2338951d01bde260c9806d02bdd9e2049e2501bcd3234dac161ae80570a39c5100cdd9e00c8002015841a70080060f49b8e9f1887d015c48a00183d67aa9eae7ac8cda2fc83d26e38372000800e12398221069c029dfa6ea1e686fe19a403300180020c99eae7ac803201b80567aa8cda124951d015c0060008faa4919c526e3841a1964033003806e54140037ab9a8a6a080060158cd600080327898cee7aa83ce0c4403300080567ab80060f180327aca8029ed9b8e714843619640330f18cd66a29a8233683127aa400311780021229d9e00180020f49b8e7819eae0f59eaa2fe800e11a86c622a9629000deae7678006034846a02b9eb22d680320d99eaa000826502bc0567819eae02b800501bdd9e01b8005034c056335849902bccda3379eaa7a986ba1849b8d015c00601580ae03483c60f282f77899b8e1a386820d39c520bd88c9034c0ae015848a11740af781800e7ab80060c69e2602ba7b6714811e0348fa67aa8fbe1c8848502bc31a7ab9e0678980ae2fe82fa0039a7e7ac80d27aa8ad22ca8346569922e3c084863f18fbe3f0910e43e90c24338b8a38f9f16afd897a21543471c89e25034c00603480ae6a29a820c440af0c69e260349e060039eae) (packedGroup 6 0x7783ee11286a9077c026b319466a7b41cb04085f20028102914811205e80168d581ca0c48455072c21236b8bea0a494f651ba592521417b17a8103072800a05e802e03281de81f89960058de236fa8ba9258bf6284800e28b82de80ca12a0ac82ba08481f207d88ae209821e04089de07f88f266081be1ac932107dc1f22348316055800e07e82122138bf617f8de200582823d18f523ff907a57c84a2861a4d230a8e9ea6d99761cca49d07cc22200396f25dc966225da586848a169077c1ca032800a00b81de0b7aac203885feaac8299077c17a03280e2002801680c800e57295f23f99631072c5fa05ec5f607c80ca002802e05e82960b781ca59880e2b23822a8a185feb5541cb0a582de07d81de0a582de10b821607241f700397f2077eab217fac8d05ec17a14b41cb003a0a25f7417b07781f692e81f607c800e002817a0bd886207281fe5e183aa08c8bd20be8bed07dc1f2003800a00b97f287c9661077c1f2032800e00281de87c981107cc0ca38080e207c80ca00b85f60c7a1920a582de07d907207f82f208583a907cce0203280e2032800e00b81f252885f6003949692e81790a6c00e52582de0b2a0a23088366264a05d07cc5f60a6800e07c800a106a03226faa2e1b5a1d62a8429b07c80ca00283c610641f3003802e4598d6a17d97f5032c0ca07c81120a6831a00280168d585f29148456510431b07c80ca00289963788bf60e292a50a6c00a03281f217c80168d5a452044829a0c4e27a0f0429b3808dae08487aa0a4ce0207f835215c9cb907cc0ca003800a0e48a060a481f2144836a5be84762fd41f30a481f2032800a0a6899689d8a1217e429b003970252992ea836831217f970687797810a4c39200280ca00b829a0a485110a6c00a032801600b834217e41f338085123808392032800a00b82929a981f10a4c21207f8016003a0320d3831a284a2c631a8e9e355a4e272c86b20a640cb17a800a3c4800e00b85f603288621048b6a2f1837e4d393224cc93361b886b2214896e39190fe4138719032c00e58c800a03285f600b85120c78f12037800eaac8312828a1d617f85ce4d397e20a495762318ad50c7c00e87597f5032c512238839200b800e17d855a0028f12032817a526a1da288876e0c79091032c5f6032841b003916635a841a5e144570c4a0da9b7858a579435336b835107ccf1207c442f00384d5106c2321698bed104c00a0ebcf1203789968c1439300b82fd0e2c6728e88d1638b43432848c6a3a7a496a2e89e2347803a00783020c28b99072c9963598009032c00a3c480de39ea032b2681ca0c18b5a03288227f48e5e96e832a12389a50c7ce46404400b28f804a17a800907cc00e5bdad0e514400b0e281f228f800a0124103003977a5be97d616280ea040400b0c7802e003800a10696610bed5761679785002c00a00382fa00b83410c7c00a0be839214b8c5600ba4b2003855607f831e247800e5db81560eb43ab00385990c7c1fe156800e0eaa125002c2fa0028dea2658e26355802e156831e003897683681fe16494a90c7c2fa0da800e6068dea2658e26355802e156831e81242cb4aaa0da07f90a60b2ab95002c2fa37a8996389851613f800e00b800a104800e179841b606a4ba60444131799661002cdea091857a2658e2e28ba61eb5e810e418a81626d82662968d2a15598ea00298f90fcc5ba6bf439305a82f90bfc00e58742fb28f804a17a800e0be983e393802e5fca2863d18f4e3d48f5a4268f220bf97de82885110bfca26144815628188e22dd89b21d986ae1e798067d0a416a8942fb0e2800e07496350bdc00e60e42f3003980907dc00e60c417b00394a9042c2fe044402f042817a2838996298867246c9f329e980de19e802e07d42033559166044417b283810a2658a620b7817a00382010a6d76e5bb97d608c858a82342037cc820203a829a08c8392589429b2838996296877e57c4203265a24e35591665f5417b05e81bb28f804905ec10a2ee810a06e800e265a7a646c9f32080981e7cc89969e98a0e296884e46c82020a682f20038e3a5f597fe05e97790bcc00e37a981e5ff97d638b898a03a8b6a0bc429b00391b260442030038202179829a5f9978a03a82320bf429b07f800e4598d560bea30e3d18f4e388a0de414a13e2daa2a2094976d080c1fe25d88e200398365f6980228980ea1b885e65828232376a0d106ec00e2659f32606800e5f880ea179978608c8391042ca0e28f810a08088a69e98a6625081ba19c89c1080c202042829a9149f32044897607f83f217aa2f60bd43f3042811207f82020a6a4527cc85f262098aa1d194f5080c10a0a685f2044a45217a80160848dae8d582020f0e1d651c96e60c4434787581110a6c10a07dca3e06ec5ea012414f263822a0a686ca381ad5d042ca0e7cc8a2e04281ba07d8ada22987869e98a6627d893624f89427ce82be0aba1a63a2814d07dc00e0f085127cc81fe07d800e0f082de144810a)) (q (packedGroup 6 0xa8c4f2341418328f80220b884d607c8d9e8a5a8be0c8868627a8fe217f864e8aa818224f899a0a8a8fe212985a34144978a795ed0c8cd9ea2f92560e2404f13581120088a3e01381fe12584c1013c04e00883221938a3e0b88e1e1304323008804e135811225a89f207a864e29290d6837832251da2a2513432307c8d9ea2f8f8e0e2404f135811200889f207f8a3e0b8a33a044896a292914671d84c24368d5606082a28a5a8be30b8b961578502013a8fe01d8fe28a29cf273b9c36ab29d4e2bb83210c4de5e0c484e913cc1fe3d88f663d2a13e1a744d7135811225a9ef2063d0de84f90da3d290d606381fe08aa39ab1cacbd13bc63239044d7044802296b9445130c2120b89c7512cc022507449737881f2926a2968a98b42976899a2f782e2a734473008847651b4453044802211d941d0f1cda20e24393125846d0bde78a7454287114a9ea3a841df2ab8ef210b40232a184722a1802207786362fdabce0a1811283290de84f88be96ba65691b97650a1c02232f81dd097c08605841df2a184b2008825e17c81de122895d077c9f283290de84f828607796e90a1c9820bdad2254f425f2a184b209785f231a82763a8425f12c84c200884d609783c615485f283290da3d290d6837898227c95e639386920a191568fa839205295d23208a1631eab061e187fe7e9a665135c4b2130802227ca0ca437a13e0f195e648c94fd130c24618b8dea15f811217c88be2598d5695e8ea2388a172001899a85e43370cd811112cca86008811296b95e9128e8163884477081a60911cc0220c543c72a195e10e4ca8657541dfa1595c5008c02200381dd0d5cd5622f80e10cec1f22a6833a0d0cc629bc402304c8fde00843372e58f4ab2f83562dd42d7391a3ca467809f3d2900282c8119008c02218d854e0b596ba00886362a982d683290de84f809e582ad22547409f008809e39e42d70cd82d60088636153839212283c65b0834258443c718d8a424368f4a0ca848a15381f237e8246b22857612c804604d84722a6921a31d8b0a59cacaa0e243930cd82d6008863615389f229090de84f96c248c95250cdc476227a772436a0b23d2802218d81f228fa30e86581ea355838a0e483360f184a27c48d4e13044a3a5d800111dc9f2227a7724368f4a82ca6523918e7e05293250f1c3c639e42d7227802218d8de2b068ee22a981122768e5e95890da2e592aa355a24e388a2262668b422ed82d67f4857e10b44732b2a12e3bb84573068c06117409f26081f228f809e0f1c3c600043438328982372a05a35590de42b85a68a38b6a0d04443216ad89093ccd609342830a0a0d5098c94e098442f07c988510ac1f2473441b0029e5d104c1f2012440707ca9a5100c1f230943ef07c912d0f1c3ca2b843c3002a40d0eac00a46d439307c85250e2c1f214c436b07c85210d9c1f2147435307c85f90b1ce560b1434f002a1190d0c1f2946431f07c85350bec4c64bf42d313184ed0a2c1f22dc40cb0028429016c0ca01642834898891078c4fe078426324d8e2d089cde6895418307ca081059c1f2a81410307ca8a9018c7ba018408307c833614c8082116409f07c828aa4981eaa3c40230278102059862a18b82460084167582a8565af4023b228d965ad81665478046008416783290de84f85529844103027a0ca437a13e27c8132059810248c8aa654a410338081320608aa6040416704ca0ca438914207c816608996c5059c13283290e245081f205982278a5a8be1a08b6a30a8472248402383290da3d2811222facbe355814a11095fe0089f05040c9f283290de84f81020c7418304c8246b228d9627c8dc28ae813683290da3d290d68378e4e1a4a3ea3218c8a06091fe481811283290da3d289f228788e207f88be35c8d5e41a878242f4167059a85658341674a6813604ca0ca4368f4a36582460599522060c0467c195fe0528181059c89e04ca0ca43b8f2607c847e0398cfa9ea816659b82d631e82768b54183b2f8111027c09e11c81f2257411b38e81f2046ac3d027c09e0a096b9046e04a71085de1278d5630a840632c409f0a0809e06082fa584409f83290de84f89f218b809e2a9811a6389232570411b5b082d2549409f18ba0ca437a13e414827637a81f25b2809e803848a0ca9fb659585328f980ea07a84024099b69027d2a283290de84f90da2e58f4a435898254980e60448cfa2dd81fe098809e24b8226046431f58382d2540431b07c89650c4c542777427735582750bec9f2ad195250bde38e8a842f3003977d0b2c00e52b429b0d883790a4c2ee743428b96aaa650a0c9ee83290da3d285520a241f300381f1087cda295142170d79dc907ec1362ef41f317a800a07c962907dc13684b41f317a81df83290da3d2a2e258941cb18d868905ec61a798410391b811100bd2aa044400b04085f20728996040800a05e8bf619c9f7a26d8de28e8801692580ca38ba07691a8af236d8aba33188ae7f6882e19ba35600b8816) (packedGroup 6 0xa74816a57f845e9be8cce170814628389de6b79ae66589a1e6838ce2b07416b3038169059c08e122832aa5c921a059a93e6119f3208042170b68401020c32a122838a0359c562c3aaa2020a98257f42038f9a999077c38a0da8b0e15985621578076ab341cb02381320ca803e002848aa2586820b681ca077984619381ef1228de297e82a68f941df122a8960b6800a1a0832a10a864e00cc01a00a848a378803297e41cb00f813205cc08e0ca81de122a90a0a2984697ea3e601d8bce7cc808e0ca848a0c7a956a4f842d04fc4baa6d8d4a3894133044803e00281ed042e68212d8ab1027cba6ad6403f042803e023848a04c809e0c684b104cc04e042803e02382e213b912a12c832a04c411b08ca15900fc08e042804e00f811a027832a13c81331548171046c08e00f832a013851604c81ea05c409f18d809d00fc03e013810a023811a0278049046c04e18d804900fc04e042808e12282e2046864e99e8016378868e92582a607283020cb844e112820251986aa00d818a00f882e9419fa61fd88f2286a2fa04f42030808e21072c2e27479cee57784ca0b4411b122809e104410b042808e0ca8aa617f817207a811905cc9520db849e3558369046c366046838905ac45a0cca6f904cc5160ca84060d9811b355849e11e410b12c8cbe01389ae0fd822e08c858a0a840d70e281da0da409f2a98bf5023c10a549809e04c816a02381320b6809e03592360428492002a91e17f8a3e28282d611da2e63d88f4a400a0b2046834656f40d702780d604c816b1348111035c10a023809e04c80d60b693fa548a20654a40d70b6a35626f80d6abe8946296a1ca002951e4fea4ba714950e05ca7a6544409f042952605a8492042808e04c800a0b6a91e17f8a0a08581ca55694028b9a5723d8809e54b41cb05a810a02381320b681ca085c00a3c493fa062a7be714416b0429526042950204c808e042816a0b681cb4fea0ce54a416b0238132042816a080a46905ad5020b693fa09c952104cc10a02382e20089519042c08e042800a07c867a19c804e12c8cbe005a7363b88df60a684225778416798a79678f410b02381320b6816a042a5ea355811283692aa426918a8659445042c08e04c82da042944604281ca5b28472a4785fe0a796c1072c10a05a81328d589be5b080e6173880e6df84fe82b410b023813204282da3719441063c39a044410b08a80e6042416b02381320b6816a19d818eb1896169a79e8d063c16a19d82da28b818e2658de291aad3a0728e2d063ec62371960d05ac2da063899605aa24e3558216508821f1ef8111085c232167a272044418f0b682160c4818e0874217039859e78784a211f96ba50f82725ad416b265826e05aad4e0438362039821612883866d9426f085847e087943e5afa0ce5ae421728b9e1e687835e085837a09b83966dd9e32043abfaa74807a1d29f32711816278b819a6fc418f039818e128db7e043abfaa7488c671281a679c43130c4960e1739e1d0c4c59e787413314984d604c862e0918dea15fac4e04481fe03980be6c8984614284a104cc4d6023813200884c200880e6581859e6dfa81e0c4452f379899aad445271358dc6141c0225aa44f35ac861e58144d70b8808d085da22085421f11f960904cc132a4740d78d58e6227589ceabe8dfa28d88329eda7fa2d68b620358cc6295883d072cbf60fb821d023c1ca023851e14142d70b5941111cd6c213596b9072c04e14b81ca18c84f213b804e14981f2a5b98d611c974d149c04e5aa85ce74644f30028685072c4f214d808e072804e1498411072c53602381ca3044413104867d14ded9214cc04e581452f1049d29149c132304452301396ad0b5d4165068a0a0b58049147c00a1a34243273a2da2d582410d0ca9a0cb83410a7c22a44d9f220a74517581861a50e450701395190fdc3f65f14503008804913fea2e04344f30029d2913ac03a00783020c287ce0588c6e11744d7370a2f1130c47e5a944b30138049125c992a34447753f90ba54844732828fcd114df322308c6e28386250d5d2e205f432325d89090a8d74e62ba382635427700f9265063c5ce348404f063811201382760c88276063811225a89f229290da2e584d68ce854e11c85fe88b82a10c8c96a27c8a4a4368b96435832288ba88657b432325a89f229290d6a2184765da4277114818f135818e09da871063c18e135811225a89f229290da2e583228ce854e17f847288b82a2044896a27c8a4a4368b960d58473135854e17fa33a044804e11ca34611d96e10d5e22e12c4323044804e063896a27c8a4a4368b96008832288b8496507432311d95e5063c11225a89f2292818e07c8a3e00882e2a73804e135811225a89f229290de84f81f200881fe0d5a70a3a88c7a53194c248c94090a8e346571418300a88ed013c4d6013aa8a0448c0a28f802201384d6aa284c1013c11211d84d6044804e060a33e17f896a08a82a28b9418301385520088a3e06084c1))) (q (q (packedGroup 6 0x4da545059c136360415304daa3504fc1367d8413304d8e81044c136800410b04da505039c1368b640df04da115032c13609e40c704d9f0502fc1362b240af16d8e8d027c0020d4408f4718bd655c402f747802e73b4083003800249340472a5a17d00fc1360c2a5dd001c1363a8800628489962d1403b0e58b6d00dc00e49340332aa850e1e5402f1399d51007df9e79a401b2e58f4ab2f87a62dd400300c802e02385f20008a2e265801a37a9e7e97a872638b8d8e007849219d80e5007c02e000899600c801a1c98a128e785f200784eab5388b603780c9007c03200b85f21a08002006a5ea3638d5679f82122658dea38b81121c9a33a02382da2848a2e09d801e29f804605c852e0278b4e043857a092835600f828647c94fd007c30e15884f60898171006c08e00082da00c802e007849219d854e09d808200b800202382da007849200c867615382761228a1226585f2084813e04482c600e8d56366801a0118172379852e38b810e7f68b4a02f80363aa841e10e844602ba69e2419b927689eba7828656701403727589c6212803603140bf02ba69e04c40af8369475011e0da470401b0be8fb6006a85900ec49202382da00c8676153827600b899617c8e223a88e269768c5210e815284e401f265803228485f21a0864e4c3a49a0d3a92e171a49e007a551000c03200b808e17c803a37a804612286760b8824615f80be000404f976a179011c03a00c808e17c89660b8403b00c802e0118492122803a367a8be8a5852a31c8c5210e80ad00ec08e011867612281c600c85f20138212042a9b607982fa00e410b3a8843a042803b00e8fda14e404f023804619d81c600c85f2013912a7a34153042923904cc4a67ae4047071804600c403b0089755007c03a00781621f340e71a0823e122815213d81cd020c3ee9db404717c820100bc08e00c81668ce80460b6802e020849251096c618880e5020c08e01182da00b944200c804617c868217f816600b80820398c6a3a88d5608740e728496b6882a8869188e4e21e8916249904a3c78f623dc968646baa2e08a8ec2594817a59b408300ca33a5b1402f00c8166011808e0b6a33a00b848a19d80820399e6217393f9039c2da9f681de173810eafe9f329be9bfa055942d020e5ee00c81668ce804600b848a28481ca26380e607785ceb1f84fa043402f00c85f2011808e0b68a121a085fe06781ee0638132370821650f942a8f3891a46785be2e5941e00b808108acc7a2298335085df32a8b943e50b848250c413300c8166011808e0b68131063e5ee00c85f21a085fe059a33a8b98f6684f822a085965a03a818d085c032059a33a01185f206781ee2849f32a8b96be59d90725a341ef31a83aa01683423a88e560ca8db1067c03217c804602382da0678c6a0eaa2c63a88e5a0438112355a6f214681fe83685da6c841df039ad85067c03202381668ce80460b68a1206793fa072e5ee54a419f03985ce6df9e1e043abfaa74847ea8ba8327124047072850607b8166072862e00c9de25a98166072862eb228032091819e36581de01185f204d9f0657f814a0448082b2f9f5a00b41df05981ca07b803218b9de20918a3a17ca95e69a951a0398b7e6df9e76043a2fe1d3a141067c16607b80328ce804905ce2da9cf416705c8166067808e0b69421067c16614c402f355802d059c1de05c808e06782da510803202382da284816650f82da51285a6950942aa8b8cca45a9431067c08e0b8850602382e2077803217c85a607b819e00c85f25a9a02e22882033be8681067c49231a9de27878ea20af8d56712819e8f541ef02380220b841df05c808e00cabce153930e19d81c60d38d5651085a68f59e1e06a819e6fe9c4a099a9a1071c08e00cabce0b8417b03a889a055a3a6071417305c817a583a5ee58541730a5803217c817205e864e9158682798848a167952105ec03207785960d341730a5817219385a605e41df0a581cb0b8808d05cc08e00ca5260d38d5645c416b25c8d760819dfd059c64e77840af10b8aae2b180ad04ce33a512408f3e7803100fea3e0fc819e06a9bb900cc08e122803e07281f2059803205a813297a8d5604487be511403305981ca023848a05a851e0b68aa6193832a00c842a61181ed059c1ca023848a05a81722a9863205981f20d0832a0778452040a9720804167023817207281f22a9816a0ca848a05981dd05cc1ca05c8169072c03e57a816a023848a14782da00f9446023848a05a800a1a085fe4ba811105ac03e148413300282da309403f072803e002808e12281320ca816a48da91eb5e81dea5c833a1148102080dc561039af105ac08e122803e0728132085832a002868218c81de0fb82760598996027a116364816a0d99c56aec820230383326bc4203023832a0028a2e12295fe117923e7b985c20518a4505ac08e122803e00281ca04c832a1a081de0598d920fb821618c8276265809e845ace228b8372194855e12b9e4a009827e) (packedGroup 6 0x44740bb00aa5ba03440230038502008828691282f209ea79d02bc12a11881427e040a31db8c8e2169f52826409b4278b75025df32930a2ed017cd960314047af0836608b40130008996378801202b849a08d8082011809a9258cb691a8cba037800a2bc81a208b8212af04047004808202b8996002849a0118a12059404702b89960208012126809a9258cd2011a19e91a8de20028a3602882de01782ba02589b6283827e2588b3236d86fa7dd832a0998469028c99629aa52a316409b3788e5e39881fa38b405f2658012017a46a02080ae378800a28da19e92582ba0ac8046334ab260268262ac5a22a06992620d9923e11a409700480ae1268de2265a529017cde23a98e2d004e46a02080ae3788996002813200489be283a4960178d92368810a4e58e2e2e0846602190f2058832aafe812229480b9017c01226fa49686789b604c817a91a80ae37889960028a36065805e03f8096a7a80a22eb40972658de201780fe004813205e89be925819686789b602b800a28d809611980a37dd80a202f40ff5198e2d02fc17e29486a9028c83604e8665025c9963788e2e2f48012283805e02181623b3a46a04c817a1b9800a0008d5602b8096133800e5bb96f22a396f9025d166025405f04c801226fa4960029395004c13200280124e581320028012117846e04ba496398840d004c9963788e2e91a8b1a0049f7a2658a5a04c800202080ae0028a3605c80a22e98bd206781f602f8466021812a03f88d21f4805e27740ff9e9816102fcb8220981c1028c0be91a8b1a0208996296813205e80ae378800aad78df22ab819e18e8b820289f4102fe46a0208b1a364800a265800204c9f7a00480fe02f81722d0818a0b740ff05c81ce017c2b20b7401304c817a91a808202b800a03f88622bf805e88a84560ca80122ed417b002823904cc1322658de2773a46a02080ae9e98816363817904cc256265827e7de8de277380020208a3638b81320a381f69a682ba0b7428f2658de238b80ae925a076494427f02b89be160a495095c99691a808203f8b32200423b284a92d062ca360aea6f29a68b0606740af003800a25680ce02b818a91483ae0df93228289335062cf12000a82e062800a71441cb000963502bcde2839409b10c9a81025c7a25894013004809609f9fc5025c0122c7894a24d80960f883de1d888ba10c8051025c0960048b1e0c09a821128242026853e0ff409b27288f626d873a03d81ca1fe409700080122c7894a24d83ce0f2876222e82ee004809623d820e66898f60959965004c27e08e8012519809a1089a124be92ae1bf8299026c01251988f225389360268b1a4bd409b4ab8012519894e24d8e2a2ad8511004c0024ab82a208e82a6002824202682a608a82a224d894a1d78b060a3823a23c8db22f4833e00482be02b83250afe81645e42a74ab8ba10a8da820a7c00209d429b090800208a88f223d835212f8e6a0a6829e0a88bfa01842a3645992e137991d0a7d98a6b684de68e429b6aa99821379a310a3c8f6ab7828d0a5c002126428f10c88f60be822d026d91a66a99a61ee809909fc1f26a0409b66999b2026996508ec44a6a042370f88e2d085c38a2ac822d073ce6208e41b32a68215063c08206340332728031069c30a07341a30c38d4602f419b0e38985065cb5215a4183003855503cc0020b740cf00380ce46c826d033d1b214483c200083d902ac0aa3c4850102ac8b602a8a0e000893102ac00200382de24e963200380020b7893a22d8236033818202a893229a89baab440ab0b7851204ea8fea3b9d66a74a8fa1b380aa35a819610780f2836949503cc0f217541971ec83be0a34183123818204ea8eea7484aa36b97060b041831f9a6fe06581826ea81b270a4183069abfd033c00222d80ce346828a24c813a26e9d8d033c8b63c4800a033818204ea8fe0e48fe20a6418322d81820a5883d060c8b624f82de29a40f3220961902ad7e25fd8aa255d80aa31f40cf0338b0622d8f1228f830a06681a201e946603c81827d08af5060c73e06086a5068c42622d817d03cc8b60c289960a28c1a03c419b0ca804905fc1a26e7827e06640cf22d813a05f80ce1e3ab9d0a6dd8e0a5c9ba24c419b0669b0506dc8b60a241a306881b5023c08e2e3428f5578882558428b211884224fa58d09fc27e3bd9b9d0a1c022609427f3bd828d073cb42073427b16c858e008977d023c4c616d808d09dc00a0bb42730dc8499030c0b6030426f0009631092c2f6747423b28d9f6a92542273e68229066c1a60669af5068c1a208941b76ed81b608e4243027844e08a8e923e6823f07c8211026c00223f800e026980d065dd066f5819670c422b000822908bc0020c5422b07c8315089cef66ed81926fb421f2b99ff9085caaa1e28111080c3e634f41ef00083a1063c18e38a41e77f28a91073cc1a02f413704d8241072c136ac041c704da76906fc1362b7419f04d8cf503cc13603c418f04da13905ec13606f4173)) (q (packedGroup 6 0x86c9faa01188b612381220438009027c04622d802634f404722da39e033a1b2011809e1e480d60f983e2097817d035cb062f88af62d28845027c8b6991883d015e7c602f4047011a1b222da39e02a81462c1a1b60ca8be1011c04686c802602f83e2043801f0008182007404703380869d8402702780260118d0a22d8055011c02634288b626e883a1bd8a12b3a80d68f983e60118109035c026342acea04340472f283e67df8045027c8b60098d0ab3a828a2be8a5a24f878e02780b6043a3e62e783e604281a2011409f22d80263428057b3a8122033aa3a00b402722d80ce009a8fa048aa3a00240270098c62035402722d80ce318a6420158026043848e34e8cce027405731880ce22da64210e807a90e8055035c0ce990acc500fc8b60338d3e00f8b22990848e043403f033a3ae01f9f4290980b6019803e03580a9052c00258841431d6812104fc00e09b41377f88121010c1761e181c623d89de06c804104ac00e072400736780820014123003800258640ef0008381025c0ee007402f025801e1c2802d047c00257c406f0c0830a00a400b002806d011c00a0114117002aab503fc00a04840070028005037c00a41540d30028391015c00a01540b300280b102fc00a11940bb002846d02bc00a9bc409f0028459025c00a7a6408f0028ead01cc00a3aa40670028469013c00a117403b0029eb500ac00a31e80b201480ce11a8ea20259f3200aa4c200083a21e6800a1178cca0008e6a0238072013806600e91e64478f7e09c8eb1013c00a0008e6a7699db20878cda4459dae0139d6209c81e5023c00a781405300280023d7403703889fe47d402b0028c7a11a815e083800a31e846a00a80360258ea1010d1963308b5204d403701481d601088f600a8a2e06c8c7a05e8a3e076804a0028c7a00080ce11a845e126815e05680363ec4053014800200a8c7a05e86422b082dd014c00a31e846a02e802a05e8002076808d00ac00a02c800a076802a31e846a0568002027805206182ee0344053002800231e846a05681da075809e117804223d8a3a06c828200281da010849a3a882ee0b3864201483d20fa812a37f815214040530028051027c00a00082ea023c64a73d403700d808204f4037126808e15e8dfe00d8151023c3060d6815101cc00a7ac406b002848e11b403b0029ead00bc00a7a940230028ea1007db8e002c00209d809e00e9bda0079b46002819270d400b39a801e6d1803a6f6800a10c81aa743400b0909d4a0079b460089cfa00e9bda00b9cee01a9d4e002879a479911e3dfa66e0dca7b6ab2400b0079b4600e9bda00292ee06b9d4101ac65673c8faa75183b2336913100ec00200282ee08f844a050401f000801e01a827600e807208a81f208681da092406b01a8002670406b08a803a3ed8f9a090801e00881f201a9dfa69a9d9679e8bfa7e4809e00a8e8602383728c9406b090803a08a806a76c84e2737406b00080be0d4803a723801e10f99ee0089d6a08a8f9a3ed824201c8e6a3a58e8607880ae058879a1f59da601a8ae608791164478fa67e8811e1ad9c3a1bfa43902fc03a08a8f9a007843e00884e27279c92665839e2fe809e3a1808f2ba822a00e8fb63e68242007843e01c8e6a3a581e202b81621e687d6310806602f403b112801f000801e008822a07c993264d9be66fe80fe10c807a5199bf2707824270880de00e9be20f2a946388808d00ecad22fe83ba2cb81723e88376a0f9126431877630e803a2808c4d03fc01e6fe822a07c9bde13884ca6f29bf6076820900bc022045401f000801e08a802e09d824900bc00200282ee00b801e03f402f000801e08a827600b413b00082fd04cc3ea0a541170908461007c09e04c807a09081f2007833e2b3829e7528bfa055811639aa62e31041330088131007c02200781330a79cf9007c432007800a0008291007c1f2519801e04c8cee090800200282ee75241330008276751401f05982420458432052801e0dc81f2519822a04c9ede2cb81721028a7204e41733eb8fa63bf8fbe0d28586121413b2cb800e1218c923f1858e443803904cc16610c814a00783ca0dc81f2519822a04ca8063eb8fba3e98efe4498fbe12185860d28a6e04ea4f5059c2420458432052801e0f281f25199dee77c8cee2b48bfa04ca63204ecbfa1e687b67eaa5221bf9ed277a819a78b413307c946608a83720f29f9e78a9eca7798ad2a018fae3e9910e3ef803a16c8485007c02207c9e1e77e82421189e7a5199e7633b81327f1801d04cde7a2b48cee2fe83720f29dd62cb819a0dd86fe1e69faaa374023027800208a81f2002816604c8e520e9813a05ca496008417305981f204c83a604e842208a8cce3b38fb504cc00204c416707c821200280020b98422050e25a08a413b10881f2a6d822a07c84da12d8f9904cc13207c850104cc22a07c800a0b982129b4412f28f8012012412b06f80760fe410b089821503fc22a142a259037dc2233b9c1d02fe35e) (packedGroup 6 0x1dc8e3a110906d007c05200180f2006800a003801e02b81ee0279072019401f014800603c8026055801d002c00a01c8a8a07b401f04f805229785122849f5e04a401b00180f2014800e008802a04f8052003801a053803607b800a007403700a813e006814e00180f2014800e2269d4201988a6035402b00180f2014800e265802a04e80cea9a81ee019809e014800603ca07e04a8012003874605b81fe054402b00180f2014800e008c136035401f0338165006c0b6001c03e00a813a00d802200780520038182047823200e8046376801a04a8bee169800604f401b25d81fe0558c3638ea45e3588d7a38e8a2625d89fe238acbe0068f463cc919e41190120e680a6908403b014801202a813e96c812900dc02a00cc00e1f2a0a2035402b00d812a00e802a282801e00387ca07f800e04787ca03a811900ac022014802a265803a00d812a0078d5601381ea8c380423d3832a106842e2a78aba0638b6a00c404f3558406010c0ee4a1809500ac02a00e403f00387c900ec04e01440370148bba04f8036144809a008801e27f800e02c818631e898e07f803a1e1808e35583228809092169a0de05d869202e403b0148a0e1fb85ae1fe40372ee802b04f8022007800e950811d008c1ee00a813e007800e144811e08c85a689ba1aa355802204a402b07b801e00a8052002800e01980ce03587ca01e86b21ab80ae039814100ac1ee0148996b5385a200a895626580ce4a180ae0398e2203d807e3c3810d00ac996b5c8e2e4a180e5007c052007a5ea0038d5645987c9007c01e074813d007c01e00381fe1f2401f04a800e014a3220118e4e04f805a0078a5600a81ee0368dc2014800e09a8b7a09680320198f4e9e9a1f6035402b01483aa31a80fa00d80ad007c05204a8a12024802a0ea8c6a0078037396806a4a1402b04a8092014800e8c88046393813e07b8036009802900dcdc2003805209a8b7a096806600c8f4e87d80d631ea412030acf100cd05284f825100ac12a0248052016800e8c880463938a12020813e28b810200e802a00c8c828fa919e3d2a1f60358c7a904804100cc13e00380528c880463708d960208246408810a20e8d52022a42604c803200d8e9a037402b014a322016810207b809204f800e0118dc23938d96020824628b80660158cca9069ce279b9ab6467807617389623d280ee37fa1f60ca803600f80d603d808600a80ca051806d00ec1ee0038046393812a02086de02f803a1cb805e01980563329ec2906a8c61de9ed6467899e018a475024c05204f8a1203e811207b40370148a1204f8b6a03180d20248d5600d410307b8052284808228b800e22388760358106019815e00e8dba010c1020ab8041044ca5a0f5802503ec0520ea8c6a0778e5a01a80ed016c05204f805a03ea2bd036c09a01c80d903ee9be00940db0358482019405b036800e014a322011898e09180fa24f80261f29286828832a01680d600a81ee38283b6408806503ee2be014408f26e89d6023401f02b801d022c0f602280f9040c786040410f2c783c61b6410b00e8845041c06604e8c7a8cc410300e883d01bc06e04440ff2209df501eca0601e40fb1d8812103dc75204840e72f18121034cbaa04840cb1af8121031cbc204840bf1bb812102ec00e05640b7003809d02bc8c604840ab08c834e0048d5604f88ea144409b22e8121024c0e6031808d015c05607b408b01f8115021c2aa0ab82b2032407b055809a1f0407322b8121008cc6a008406b123832a02b4003003800241c8171019c00e05240570038191013df32048403f03d812100ec6ea048402f36b8039009c992048401faf48121002c02e048801e0028026033804eafea6fa02e803e346ace900fc02600280ce007802e04889921ba88b61d4a6422c5803d013c02e048801e002802603380fa013402f007800a00980ce00b404f12380d100bc6feb31806a043401f013801e00b80260028ca602b401f123801d013c02e002802622d80ce1ba8992a89a8d21ca808a02e402f013800a22d80ce02a802e8e780720158122264aa2682d8bb20248101015c04e00b807222da39e003851204f80263c480ce8518dc201982b635a80562da8d2d01cc02601c860206d4067828810900bc9ba8a6812222d80260338d2e7e5802d015c1fe47d404f002802601988b6033804e931808a1ba8495013ea26048800a0098086013400b01e8056048800a021c48e02580ed01ec00a02188b6009817e43480bd002c00a26e88b602d883e1bd807902dc0b601ec07a015802622d81060f983de34f405702180ce0028b1e26e802622d86ea264a3be8a687523468055021c0ce0028b1e26e80868efa426a89408722d80ce021802638c84360804087033808622d816210d812603f400300082c9064c002093418b0009705061c0027a24183000924905dc0025e2417300097f9059c0025fa415b0009775054c002607410b00097f5035c002587409f0009425011c00258e400b033809e))))) (q (q (packedGroup 2 0x30a80e20558015006c00208b4017081800a07b8222014800e035888e03f80263b1807205a806604f876e004a68a0118912028400b000805228f800e04b804a00583aa001c18a00b4003006879a00c801a0558a061e6800603c8052002801e019801281f885e1db812a75080ae07b8002) (packedGroup 1 0x6e400b000822e002801607b8002014800e04b813e038a22e426918a39d80d5005c00e03580520008a3e002804a004801a04a834e355817a)) (packedGroup 0 0x16014800a000800e00480b200140170148002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h12 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xab:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xaf:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xap:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xay:=zu 3 0 [7,11,19] (by decide)
  have XaC:=zl 3 1 [2,1,11,19,35] (by decide)
  have XaD:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XaH:=zs 2 (by decide)
  have XaI:=zs 3 (by decide)
  have XaL:=zu 3 0 [7,11,35] (by decide)
  have XaP:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XaQ:=zl 3 1 [2,7,11,19,35] (by decide)
  have XaX:=zu 3 0 [7,19,35] (by decide)
  have Xba:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xbb:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xbc:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xbe:=zu 25 1 [24,17,9] (by decide)
  have Xbf:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xbg:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xbh:=zu 9 0 [11,25,41] (by decide)
  have Xbi:=zu 30 0 [31,28,26] (by decide)
  have Xbk:=zs 59 (by decide)
  have Xbl:=zu 35 0 [34,33,51] (by decide)
  have Xbn:=zu 21 1 [23,29,53] (by decide)
  have Xbo:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xbp:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xbq:=zu 26 0 [27,30,18] (by decide)
  have Xbt:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xbu:=zs 18 (by decide)
  have Xbv:=zu 35 1 [33,51,3] (by decide)
  have Xbx:=zu 23 0 [31,7,55] (by decide)
  have Xby:=zu 39 0 [37,35,7] (by decide)
  have Xbz:=zs 54 (by decide)
  have XbA:=zl 26 1 [24,30,18,10,58] (by decide)
  have XbB:=zl 31 1 [30,29,27,23,63] (by decide)
  have XbC:=zu 19 0 [18,17,51] (by decide)
  have XbD:=zu 51 0 [55,35,19] (by decide)
  have XbE:=zl 24 1 [26,28,16,8,56] (by decide)
  have XbF:=zu 39 1 [37,47,55] (by decide)
  have XbG:=zl 54 1 [55,52,50,62,22] (by decide)
  have XbH:=zl 7 0 [6,3,15,23,39] (by decide)
  have XbI:=zu 27 0 [31,19,11] (by decide)
  have XbL:=zl 62 0 [63,60,54,46,30] (by decide)
  have XbM:=zu 19 0 [27,3,51] (by decide)
  have XbN:=zl 37 0 [36,39,33,45,5] (by decide)
  have XbO:=zc 5 (by decide)
  have XbP:=zu 21 1 [20,23,17] (by decide)
  have XbR:=zu 25 1 [29,17,57] (by decide)
  have XbS:=zu 55 1 [54,53,23] (by decide)
  have XbT:=zl 9 1 [8,11,13,25,41] (by decide)
  have XbU:=zu 30 0 [31,26,62] (by decide)
  have XbW:=zl 59 0 [58,57,63,43,27] (by decide)
  have XbX:=zs 17 (by decide)
  have XbY:=zu 35 0 [33,51,3] (by decide)
  have XbZ:=zu 21 1 [17,5,53] (by decide)
  have Xca:=zu 39 0 [38,37,35] (by decide)
  have Xcb:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xcc:=zu 11 0 [10,3,27] (by decide)
  have Xcd:=zs 31 (by decide)
  have Xcf:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xcg:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xch:=zu 23 1 [21,31,55] (by decide)
  have Xci:=zu 39 0 [35,47,55] (by decide)
  have Xcj:=zu 7 0 [6,5,3] (by decide)
  have Xck:=zu 27 0 [26,31,19] (by decide)
  have Xcm:=zu 57 1 [56,59,25] (by decide)
  have Xcn:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xco:=zu 19 0 [18,27,3] (by decide)
  have Xcp:=zl 51 0 [50,55,59,35,19] (by decide)
  have Xcq:=zu 25 0 [24,27,57] (by decide)
  have Xcr:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xcs:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xcv:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xcw:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xcy:=zu 19 1 [18,23,3] (by decide)
  have Xcz:=zu 51 1 [59,35,19] (by decide)
  have XcA:=zu 21 1 [20,17,29] (by decide)
  have XcB:=zl 38 0 [39,34,46,54,6] (by decide)
  have XcD:=zl 25 1 [24,27,29,17,57] (by decide)
  have XcE:=zu 55 1 [53,51,39] (by decide)
  have XcF:=zs 10 (by decide)
  have XcG:=zu 30 0 [28,14,62] (by decide)
  have XcI:=zl 59 1 [58,57,63,51,27] (by decide)
  have XcJ:=zl 35 0 [34,39,43,51,3] (by decide)
  have XcK:=zl 21 1 [20,23,17,5,53] (by decide)
  have XcL:=zu 53 1 [55,49,21] (by decide)
  have XcM:=zl 5 1 [4,7,1,13,37] (by decide)
  have XcN:=zu 26 1 [24,30,10] (by decide)
  have XcO:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XcP:=zu 57 0 [56,61,41] (by decide)
  have XcQ:=zl 11 0 [10,9,15,3,43] (by decide)
  have XcR:=zl 31 0 [30,29,23,15,63] (by decide)
  have XcS:=zl 47 1 [46,45,43,63,15] (by decide)
  have XcU:=zl 18 1 [19,16,22,26,50] (by decide)
  have XcV:=zl 35 1 [34,39,43,51,3] (by decide)
  have XcX:=zu 24 0 [25,26,28] (by decide)
  have XcY:=zu 39 1 [38,37,35] (by decide)
  have XcZ:=zu 54 1 [55,52,62] (by decide)
  have Xda:=zu 7 0 [6,3,39] (by decide)
  have Xdb:=zu 27 0 [26,19,59] (by decide)
  have Xdc:=zu 57 1 [59,49,25] (by decide)
  have Xdd:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xde:=zl 61 1 [60,63,57,53,29] (by decide)
  have Xdf:=zu 19 0 [17,23,3] (by decide)
  have Xdg:=zu 51 1 [50,59,35] (by decide)
  have Xdh:=zu 55 0 [54,53,23] (by decide)
  have Xdj:=zs 45 (by decide)
  have Xdl:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xdo:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xdp:=zu 19 1 [17,23,51] (by decide)
  have Xdq:=zu 37 1 [39,53,5] (by decide)
  have Xdr:=zu 21 1 [23,17,29] (by decide)
  have Xds:=zu 53 0 [55,49,61] (by decide)
  have Xdt:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xdu:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xdv:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xdw:=zu 10 0 [11,26,42] (by decide)
  have Xdx:=zu 30 1 [31,26,62] (by decide)
  have Xdz:=zl 59 1 [57,63,51,43,27] (by decide)
  have XdA:=zu 35 1 [34,39,51] (by decide)
  have XdB:=zs 23 (by decide)
  have XdC:=zu 39 0 [38,47,7] (by decide)
  have XdD:=zu 6 0 [7,14,38] (by decide)
  have XdE:=zl 26 1 [27,24,30,18,58] (by decide)
  have XdF:=zu 57 0 [59,49,41] (by decide)
  have XdG:=zl 11 0 [9,15,3,27,43] (by decide)
  have XdH:=zu 31 1 [30,29,15] (by decide)
  have XdI:=zl 61 0 [60,63,57,53,45] (by decide)
  have XdJ:=zs 19 (by decide)
  have XdK:=zu 24 1 [25,26,56] (by decide)
  have XdL:=zu 54 1 [55,62,38] (by decide)
  have XdM:=zu 7 0 [5,23,39] (by decide)
  have XdN:=zu 27 0 [25,31,59] (by decide)
  have XdO:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XdP:=zu 33 0 [35,37,41] (by decide)
  have XdQ:=zl 61 1 [63,57,53,45,29] (by decide)
  have XdR:=zu 19 0 [17,3,51] (by decide)
  have XdS:=zu 37 0 [39,33,5] (by decide)
  have XdU:=zu 55 0 [53,39,23] (by decide)
  have XdV:=zu 29 1 [31,21,61] (by decide)
  have XdX:=zl 19 1 [18,17,23,27,51] (by decide)
  have XdZ:=zs 38 (by decide)
  have Xeb:=zu 25 1 [24,17,57] (by decide)
  have Xec:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xed:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xee:=zu 30 0 [31,28,14] (by decide)
  have Xef:=zu 59 0 [58,51,27] (by decide)
  have Xeg:=zu 35 0 [33,39,51] (by decide)
  have Xei:=zu 21 1 [23,5,53] (by decide)
  have Xek:=zu 26 0 [27,18,10] (by decide)
  have Xeo:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xep:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xeq:=zu 60 0 [61,44,28] (by decide)
  have Xer:=zl 18 0 [19,16,22,26,2] (by decide)
  have Xes:=zu 35 1 [39,43,51] (by decide)
  have Xeu:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xev:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xew:=zu 27 0 [26,25,31] (by decide)
  have Xex:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xey:=zu 19 0 [18,23,27] (by decide)
  have XeA:=zl 51 0 [50,49,55,59,19] (by decide)
  have XeB:=zs 25 (by decide)
  have XeC:=zu 39 1 [35,47,55] (by decide)
  have XeD:=zl 54 1 [55,52,50,38,22] (by decide)
  have XeF:=zl 62 0 [63,58,54,46,30] (by decide)
  have XeG:=zu 19 1 [18,17,23] (by decide)
  have XeH:=zu 51 1 [55,59,35] (by decide)
  have XeI:=zl 38 0 [39,36,34,46,54] (by decide)
  have XeK:=zu 25 1 [29,9,57] (by decide)
  have XeL:=zu 55 1 [54,51,39] (by decide)
  have XeM:=zu 30 0 [31,14,62] (by decide)
  have XeO:=zu 35 0 [39,51,3] (by decide)
  have XeQ:=zu 53 1 [52,37,21] (by decide)
  have XeR:=zc 2 (by decide)
  have XeS:=zl 26 0 [27,24,18,10,58] (by decide)
  have XeU:=zs 57 (by decide)
  have XeV:=zu 11 0 [9,3,27] (by decide)
  have XeW:=zu 31 0 [30,27,23] (by decide)
  have XeX:=zu 47 1 [43,39,15] (by decide)
  have XeZ:=zu 18 1 [19,26,2] (by decide)
  have Xfa:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xfc:=zu 23 1 [19,31,55] (by decide)
  have Xfd:=zu 39 0 [35,47,7] (by decide)
  have Xfe:=zu 7 0 [6,5,23] (by decide)
  have Xff:=zu 27 0 [26,31,11] (by decide)
  have Xfh:=zu 57 1 [56,61,25] (by decide)
  have Xfi:=zs 14 (by decide)
  have Xfk:=zu 19 0 [18,27,51] (by decide)
  have Xfl:=zl 51 0 [49,55,59,35,19] (by decide)
  have Xfm:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xfn:=zs 55 (by decide)
  have Xfr:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xfs:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xft:=zu 19 1 [18,23,51] (by decide)
  have Xfu:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xfv:=zu 21 1 [20,17,5] (by decide)
  have Xfw:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xfy:=zu 55 1 [53,51,23] (by decide)
  have Xfz:=zu 30 0 [26,14,62] (by decide)
  have XfB:=zl 59 1 [58,57,63,43,27] (by decide)
  have XfC:=zl 35 0 [33,39,43,51,3] (by decide)
  have XfD:=zs 50 (by decide)
  have XfE:=zl 21 1 [20,23,29,5,53] (by decide)
  have XfF:=zu 39 0 [38,35,55] (by decide)
  have XfG:=zu 53 1 [55,61,37] (by decide)
  have XfH:=zs 6 (by decide)
  have XfI:=zu 26 1 [24,30,58] (by decide)
  have XfJ:=zl 11 0 [10,9,15,27,43] (by decide)
  have XfK:=zl 31 0 [30,27,23,15,63] (by decide)
  have XfL:=zl 47 1 [46,45,39,63,15] (by decide)
  have XfM:=zl 60 1 [61,62,56,52,28] (by decide)
  have XfN:=zl 18 1 [19,16,22,2,50] (by decide)
  have XfO:=zl 35 1 [33,39,43,51,3] (by decide)
  have XfP:=zu 39 1 [38,37,47] (by decide)
  have XfQ:=zu 7 0 [6,23,39] (by decide)
  have XfR:=zu 27 0 [26,11,59] (by decide)
  have XfS:=zu 57 1 [61,49,25] (by decide)
  have XfT:=zl 14 0 [15,10,6,30,46] (by decide)
  have XfU:=zl 61 1 [60,63,57,45,29] (by decide)
  have XfV:=zu 19 0 [17,23,51] (by decide)
  have XfW:=zu 51 1 [50,59,19] (by decide)
  have XfX:=zu 55 0 [54,51,23] (by decide)
  have XfZ:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xga:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xgc:=zu 19 1 [17,3,51] (by decide)
  have Xgd:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xge:=zu 21 1 [23,17,5] (by decide)
  have Xgf:=zu 38 1 [34,54,6] (by decide)
  have Xgg:=zu 53 0 [55,61,37] (by decide)
  have Xgi:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xgk:=zu 30 1 [31,14,62] (by decide)
  have Xgm:=zs 60 (by decide)
  have Xgn:=zu 17 1 [21,25,1] (by decide)
  have Xgo:=zu 35 1 [33,39,51] (by decide)
  have Xgq:=zu 23 0 [19,31,7] (by decide)
  have Xgr:=zu 39 0 [38,55,7] (by decide)
  have Xgs:=zu 53 1 [49,37,21] (by decide)
  have Xgt:=zc 0 (by decide)
  have Xgu:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xgv:=zu 43 0 [42,41,11] (by decide)
  have Xgw:=zu 57 0 [59,41,25] (by decide)
  have Xgy:=zu 31 1 [30,23,15] (by decide)
  have Xgz:=zu 19 0 [18,17,23] (by decide)
  have XgB:=zu 39 1 [38,47,55] (by decide)
  have XgC:=zu 54 1 [52,62,38] (by decide)
  have XgD:=zu 7 0 [3,23,39] (by decide)
  have XgE:=zu 27 0 [25,19,11] (by decide)
  have XgG:=zl 57 1 [56,61,49,41,25] (by decide)
  have XgH:=zl 33 0 [32,35,37,49,1] (by decide)
  have XgI:=zu 19 0 [23,27,3] (by decide)
  have XgJ:=zu 37 0 [39,53,5] (by decide)
  have XgL:=zu 29 1 [25,21,61] (by decide)
  have XgO:=zl 37 1 [36,39,33,53,5] (by decide)
  have XgP:=zl 20 0 [21,22,16,4,52] (by decide)
  have XgQ:=zu 38 0 [39,54,6] (by decide)
  have XgS:=zu 25 1 [24,9,57] (by decide)
  have XgT:=zl 41 0 [40,43,45,57,9] (by decide)
  have XgU:=zu 55 1 [54,53,51] (by decide)
  have XgV:=zu 30 0 [31,28,62] (by decide)
  have XgW:=zu 59 0 [57,51,27] (by decide)
  have XgX:=zu 35 0 [33,39,3] (by decide)
  have XgZ:=zu 21 1 [17,29,5] (by decide)
  have Xha:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xhb:=zs 5 (by decide)
  have Xhc:=zu 26 0 [27,18,58] (by decide)
  have Xhe:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xhf:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xhh:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xhi:=zu 35 1 [39,51,3] (by decide)
  have Xhj:=zu 23 1 [21,19,31] (by decide)
  have Xhk:=zu 39 0 [37,47,7] (by decide)
  have Xhl:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xhm:=zu 27 0 [26,25,11] (by decide)
  have Xhn:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xho:=zu 61 1 [60,53,29] (by decide)
  have Xhp:=zu 19 0 [18,23,3] (by decide)
  have Xhr:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xhs:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xht:=zu 27 0 [31,11,59] (by decide)
  have Xhv:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xhw:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xhx:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xhy:=zl 62 0 [60,58,54,46,30] (by decide)
  have Xhz:=zu 19 1 [18,17,3] (by decide)
  have XhA:=zl 37 0 [36,39,45,53,5] (by decide)
  have XhB:=zu 51 1 [55,59,19] (by decide)
  have XhC:=zu 21 1 [20,23,5] (by decide)
  have XhD:=zl 38 0 [39,36,34,46,6] (by decide)
  have XhF:=zu 55 1 [54,51,23] (by decide)
  have XhG:=zu 30 0 [28,26,14] (by decide)
  have XhH:=zl 59 0 [58,63,51,43,27] (by decide)
  have XhI:=zl 17 0 [16,19,21,25,49] (by decide)
  have XhJ:=zl 35 0 [34,33,39,43,51] (by decide)
  have XhL:=zc 11 (by decide)
  have XhM:=zl 21 1 [20,23,17,29,5] (by decide)
  have XhN:=zu 39 0 [38,37,55] (by decide)
  have XhO:=zl 26 0 [27,30,18,10,58] (by decide)
  have XhP:=zu 57 0 [56,59,61] (by decide)
  have XhQ:=zl 31 0 [30,29,27,23,15] (by decide)
  have XhR:=zl 47 1 [46,45,43,39,63] (by decide)
  have XhT:=zu 18 1 [19,26,50] (by decide)
  have XhU:=zl 35 1 [34,33,39,51,3] (by decide)
  have XhW:=zl 23 1 [22,19,31,7,55] (by decide)
  have XhX:=zu 39 0 [35,55,7] (by decide)
  have XhY:=zl 54 0 [55,52,50,62,22] (by decide)
  have XhZ:=zu 7 0 [6,5,39] (by decide)
  have Xia:=zu 27 0 [26,31,59] (by decide)
  have Xic:=zu 57 1 [59,61,49] (by decide)
  have Xid:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xif:=zu 61 1 [53,45,29] (by decide)
  have Xig:=zu 19 0 [18,3,51] (by decide)
  have Xih:=zs 37 (by decide)
  have Xii:=zu 51 1 [50,55,59] (by decide)
  have Xij:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xik:=zu 55 0 [54,53,51] (by decide)
  have Xim:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xip:=zu 15 1 [14,31,47] (by decide)
  have Xiq:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xis:=zu 19 1 [18,3,51] (by decide)
  have Xit:=zu 37 1 [39,33,53] (by decide)
  have Xiu:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xiv:=zs 53 (by decide)
  have Xiw:=zl 25 1 [24,27,17,9,57] (by decide)
  have Xiy:=zu 55 1 [51,39,23] (by decide)
  have Xiz:=zu 10 0 [11,14,42] (by decide)
  have XiB:=zl 59 1 [58,57,51,43,27] (by decide)
  have XiC:=zu 17 1 [19,21,25] (by decide)
  have XiE:=zl 21 1 [20,17,29,5,53] (by decide)
  have XiF:=zu 39 0 [38,35,7] (by decide)
  have XiG:=zu 53 1 [55,61,21] (by decide)
  have XiH:=zu 6 0 [7,4,38] (by decide)
  have XiI:=zu 57 0 [59,61,41] (by decide)
  have XiJ:=zl 11 0 [10,9,3,27,43] (by decide)
  have XiK:=zl 31 0 [29,27,23,15,63] (by decide)
  have XiL:=zl 47 1 [46,43,39,63,15] (by decide)
  have XiM:=zl 18 1 [19,16,26,2,50] (by decide)
  have XiN:=zs 51 (by decide)
  have XiO:=zl 24 0 [25,26,16,8,56] (by decide)
  have XiP:=zu 39 1 [38,37,55] (by decide)
  have XiQ:=zu 54 1 [55,50,62] (by decide)
  have XiR:=zu 7 0 [5,3,23] (by decide)
  have XiS:=zl 57 1 [56,59,61,49,41] (by decide)
  have XiU:=zl 61 1 [60,63,53,45,29] (by decide)
  have XiV:=zu 19 0 [17,27,3] (by decide)
  have XiW:=zu 55 0 [53,51,39] (by decide)
  have XiX:=zs 9 (by decide)
  have XiY:=zu 29 1 [31,25,21] (by decide)
  have Xjb:=zl 15 1 [14,13,7,31,47] (by decide)
  have Xje:=zu 19 1 [23,3,51] (by decide)
  have Xjf:=zu 37 1 [33,53,5] (by decide)
  have Xjg:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xjh:=zu 21 1 [23,17,53] (by decide)
  have Xji:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xjj:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xjk:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xjm:=zu 30 1 [26,14,62] (by decide)
  have Xjp:=zu 17 1 [21,25,49] (by decide)
  have Xjq:=zu 35 1 [33,39,3] (by decide)
  have Xjr:=zu 23 0 [19,31,55] (by decide)
  have Xjs:=zu 53 1 [61,37,21] (by decide)
  have Xjt:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xjv:=zu 31 1 [29,23,15] (by decide)
  have Xjw:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xjx:=zu 19 0 [18,17,27] (by decide)
  have Xjz:=zu 51 0 [55,59,35] (by decide)
  have XjA:=zl 24 1 [25,26,28,16,56] (by decide)
  have XjB:=zu 39 1 [37,35,47] (by decide)
  have XjD:=zl 57 1 [59,61,49,41,25] (by decide)
  have XjE:=zu 14 1 [15,10,30] (by decide)
  have XjG:=zl 62 0 [63,60,58,54,46] (by decide)
  have XjH:=zu 19 0 [23,27,51] (by decide)
  have XjI:=zu 37 0 [33,53,5] (by decide)
  have XjJ:=zu 51 1 [49,59,35] (by decide)
  have XjK:=zl 55 0 [54,53,51,63,23] (by decide)
  have XjL:=zl 29 1 [28,31,25,13,61] (by decide)
  have XjN:=zl 34 1 [35,32,38,50,2] (by decide)
  have XjP:=zl 37 1 [36,39,45,53,5] (by decide)
  have XjR:=zl 20 1 [22,16,28,4,52] (by decide)
  have XjT:=zu 55 1 [54,53,39] (by decide)
  have XjU:=zl 9 1 [8,11,13,1,41] (by decide)
  have XjW:=zl 59 0 [58,57,63,51,43] (by decide)
  have XjY:=zu 21 1 [17,29,53] (by decide)
  have XjZ:=zs 39 (by decide)
  have Xka:=zu 53 1 [52,55,21] (by decide)
  have Xkb:=zl 30 1 [28,26,22,14,62] (by decide)
  have Xkc:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xkd:=zu 60 0 [62,44,28] (by decide)
  have Xke:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xkf:=zu 35 1 [43,51,3] (by decide)
  have Xkh:=zu 23 1 [21,19,55] (by decide)
  have Xki:=zu 39 0 [37,55,7] (by decide)
  have Xkj:=zu 54 0 [55,62,38] (by decide)
  have Xkk:=zl 6 1 [7,2,14,22,38] (by decide)
  have Xkl:=zu 27 0 [26,25,59] (by decide)
  have Xkm:=zu 57 1 [56,59,61] (by decide)
  have Xkn:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xko:=zu 19 0 [18,23,51] (by decide)
  have Xkp:=zu 25 0 [24,27,9] (by decide)
  have Xkq:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xkr:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xkt:=zu 27 0 [19,11,59] (by decide)
  have Xkw:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xkx:=zu 19 1 [18,17,51] (by decide)
  have Xky:=zu 51 1 [55,35,19] (by decide)
  have Xkz:=zu 21 1 [20,23,53] (by decide)
  have XkA:=zl 38 0 [39,36,46,54,6] (by decide)
  have XkC:=zl 25 1 [24,27,29,17,9] (by decide)
  have XkD:=zu 55 1 [54,39,23] (by decide)
  have XkE:=zl 9 1 [11,13,1,25,41] (by decide)
  have XkF:=zu 30 0 [28,26,62] (by decide)
  have XkH:=zl 59 1 [58,57,63,51,43] (by decide)
  have XkI:=zl 17 0 [16,19,21,1,49] (by decide)
  have XkJ:=zl 35 0 [34,33,39,43,3] (by decide)
  have XkL:=zl 21 1 [20,23,17,29,53] (by decide)
  have XkM:=zu 39 0 [38,37,7] (by decide)
  have XkN:=zu 53 1 [55,49,37] (by decide)
  have XkO:=zu 5 1 [1,21,37] (by decide)
  have XkP:=zu 26 1 [24,30,18] (by decide)
  have XkR:=zu 57 0 [56,59,41] (by decide)
  have XkS:=zl 31 0 [30,29,27,15,63] (by decide)
  have XkT:=zl 47 1 [46,45,43,39,15] (by decide)
  have XkV:=zl 18 1 [19,16,22,26,2] (by decide)
  have XkX:=zs 24 (by decide)
  have XkY:=zu 39 0 [47,55,7] (by decide)
  have XkZ:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xla:=zu 7 0 [6,3,23] (by decide)
  have Xlb:=zu 27 0 [26,19,11] (by decide)
  have Xld:=zu 57 1 [59,61,25] (by decide)
  have Xle:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xlg:=zl 61 1 [60,63,57,53,45] (by decide)
  have Xlh:=zu 19 0 [17,23,27] (by decide)
  have Xli:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xlj:=zu 55 0 [54,53,39] (by decide)
  have Xlk:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xlm:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xln:=zs 34 (by decide)
  have Xlp:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xlq:=zu 19 1 [17,23,3] (by decide)
  have Xlr:=zu 37 1 [39,33,5] (by decide)
  have Xls:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xlt:=zu 21 1 [20,5,53] (by decide)
  have Xlu:=zu 38 1 [39,54,6] (by decide)
  have Xlv:=zu 53 0 [52,55,61] (by decide)
  have Xlx:=zu 30 1 [31,26,14] (by decide)
  have Xlz:=zl 59 1 [58,63,51,43,27] (by decide)
  have XlB:=zl 21 1 [23,17,29,5,53] (by decide)
  have XlC:=zu 53 1 [55,37,21] (by decide)
  have XlD:=zl 26 1 [27,24,30,18,10] (by decide)
  have XlE:=zu 57 0 [59,61,25] (by decide)
  have XlF:=zl 11 0 [10,15,3,27,43] (by decide)
  have XlH:=zl 18 1 [16,22,26,2,50] (by decide)
  have XlJ:=zu 51 0 [50,55,59] (by decide)
  have XlK:=zu 24 1 [25,26,8] (by decide)
  have XlL:=zu 39 1 [38,35,47] (by decide)
  have XlM:=zu 54 1 [55,50,38] (by decide)
  have XlN:=zu 7 0 [5,3,39] (by decide)
  have XlO:=zu 27 0 [25,31,11] (by decide)
  have XlQ:=zl 57 1 [56,59,61,41,25] (by decide)
  have XlR:=zu 14 1 [15,12,6] (by decide)
  have XlS:=zs 33 (by decide)
  have XlU:=zu 19 0 [17,27,51] (by decide)
  have XlV:=zu 37 0 [39,33,53] (by decide)
  have XlW:=zu 51 1 [49,55,59] (by decide)
  have XlX:=zu 55 0 [53,51,23] (by decide)
  have XlY:=zu 29 1 [31,25,61] (by decide)
  have Xma:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xmc:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xmd:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xme:=zs 52 (by decide)
  have Xmf:=zu 21 1 [23,29,5] (by decide)
  have Xmg:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xmh:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xmi:=zu 26 0 [27,24,18] (by decide)
  have Xmk:=zl 55 1 [53,51,63,39,23] (by decide)
  have Xmm:=zs 47 (by decide)
  have Xmn:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xmp:=zu 23 0 [19,7,55] (by decide)
  have Xmq:=zu 39 0 [37,35,55] (by decide)
  have Xmr:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xms:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xmt:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xmu:=zu 57 0 [61,41,25] (by decide)
  have Xmv:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xmw:=zl 31 1 [30,29,27,23,15] (by decide)
  have Xmy:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xmz:=zu 19 0 [18,17,3] (by decide)
  have XmA:=zu 51 0 [55,59,19] (by decide)
  have XmB:=zl 24 1 [25,28,16,8,56] (by decide)
  have XmC:=zu 27 0 [25,11,59] (by decide)
  have XmE:=zs 58 (by decide)
  have XmF:=zu 14 1 [15,6,30] (by decide)
  have XmG:=zl 62 0 [63,60,58,46,30] (by decide)
  have XmH:=zu 19 0 [23,3,51] (by decide)
  have XmI:=zl 37 0 [36,39,33,45,53] (by decide)
  have XmJ:=zu 51 1 [49,59,19] (by decide)
  have XmK:=zu 25 1 [24,29,57] (by decide)
  have XmL:=zu 41 0 [33,57,9] (by decide)
  have XmM:=zl 55 0 [54,53,63,39,23] (by decide)
  have XmN:=zs 30 (by decide)
  have XmP:=zs 35 (by decide)
  have XmR:=zl 19 1 [18,23,27,3,51] (by decide)
  have XmX:=zl 30 1 [31,28,26,22,62] (by decide)
  have XmZ:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xna:=zu 43 0 [42,47,11] (by decide)
  have Xnb:=zl 57 0 [56,59,61,49,25] (by decide)
  have Xnc:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xne:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xnf:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xng:=zu 14 1 [12,6,30] (by decide)
  have Xnh:=zu 33 1 [35,37,1] (by decide)
  have Xnj:=zu 51 1 [49,35,19] (by decide)
  have Xnk:=zu 38 0 [36,54,6] (by decide)
  have Xnn:=zc 9 (by decide)
  have Xno:=zu 53 1 [52,61,21] (by decide)
  have Xnp:=zu 5 0 [7,1,13] (by decide)
  have Xnr:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xns:=zu 47 1 [45,39,15] (by decide)
  have Xnv:=zu 54 0 [52,62,38] (by decide)
  have Xnw:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xnx:=zs 32 (by decide)
  have Xny:=zu 61 1 [57,53,29] (by decide)
  have XnA:=zl 8 0 [9,10,12,24,40] (by decide)
  have XnB:=zl 27 0 [26,25,31,19,59] (by decide)
  have XnC:=zu 62 1 [60,58,30] (by decide)
  have XnD:=zu 37 1 [36,39,5] (by decide)
  have XnG:=zl 17 0 [16,19,25,1,49] (by decide)
  have XnH:=zl 49 1 [51,53,57,33,17] (by decide)
  have XnI:=zu 39 0 [38,35,47] (by decide)
  have XnM:=zu 37 0 [36,33,53] (by decide)
  have XnN:=zu 3 0 [1,7,11] (by decide)
  have XnO:=zu 25 0 [27,17,9] (by decide)
  have XnQ:=zl 28 0 [29,24,20,12,60] (by decide)
  have XnR:=zl 51 1 [50,49,59,35,19] (by decide)
  have XnT:=zu 38 1 [36,54,6] (by decide)
  have XnU:=zu 17 1 [19,25,49] (by decide)
  have XnW:=zu 53 1 [49,61,21] (by decide)
  have Xoa:=zu 51 0 [50,55,35] (by decide)
  have Xob:=zu 39 1 [38,35,55] (by decide)
  have Xoc:=zl 57 1 [56,59,49,41,25] (by decide)
  have Xod:=zu 14 1 [15,12,30] (by decide)
  have Xof:=zu 51 1 [49,55,35] (by decide)
  have Xog:=zu 3 0 [11,19,35] (by decide)
  have Xoh:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xoi:=zu 9 0 [8,13,41] (by decide)
  have Xoj:=zu 45 0 [44,47,13] (by decide)
  have Xon:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xoo:=zs 20 (by decide)
  have Xop:=zu 9 0 [13,25,41] (by decide)
  have Xoq:=zu 45 0 [44,37,13] (by decide)
  have Xot:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xou:=zl 53 0 [55,49,61,37,21] (by decide)
  have Xov:=zu 39 0 [37,47,55] (by decide)
  have Xow:=zu 54 0 [55,52,62] (by decide)
  have Xoy:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xoz:=zl 13 0 [12,15,9,5,45] (by decide)
  have XoB:=zu 61 1 [60,57,29] (by decide)
  have XoD:=zl 7 0 [5,3,15,23,39] (by decide)
  have XoE:=zu 27 0 [31,19,59] (by decide)
  have XoG:=zu 14 1 [10,6,30] (by decide)
  have XoH:=zu 33 1 [37,49,1] (by decide)
  have XoJ:=zl 37 0 [36,39,33,53,5] (by decide)
  have XoK:=zu 21 1 [20,23,29] (by decide)
  have XoM:=zl 9 1 [8,11,1,25,41] (by decide)
  have XoN:=zl 59 0 [58,57,51,43,27] (by decide)
  have XoO:=zl 17 0 [16,19,21,25,1] (by decide)
  have XoP:=zc 10 (by decide)
  have XoQ:=zu 21 1 [29,5,53] (by decide)
  have XoR:=zu 39 0 [38,37,47] (by decide)
  have XoS:=zu 5 0 [7,13,37] (by decide)
  have XoT:=zu 54 0 [50,62,38] (by decide)
  have XoV:=zu 61 1 [57,45,29] (by decide)
  have XoW:=zl 36 1 [37,38,32,52,4] (by decide)
  have XoX:=zu 25 0 [24,17,9] (by decide)
  have XoY:=zu 28 0 [30,24,20] (by decide)
  have Xpa:=zu 62 1 [60,54,30] (by decide)
  have Xpb:=zu 37 1 [36,33,5] (by decide)
  have Xpc:=zu 38 1 [39,36,54] (by decide)
  have Xpd:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xpe:=zu 10 0 [11,8,42] (by decide)
  have Xpf:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xph:=zs 43 (by decide)
  have Xpi:=zu 57 0 [59,61,49] (by decide)
  have Xpj:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xpl:=zu 24 0 [26,28,56] (by decide)
  have Xpm:=zu 54 1 [55,52,38] (by decide)
  have Xpq:=zu 37 0 [36,33,5] (by decide)
  have Xpr:=zu 25 0 [27,17,57] (by decide)
  have Xpt:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xpu:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xpw:=zu 37 1 [33,45,5] (by decide)
  have Xpy:=zs 26 (by decide)
  have Xpz:=zu 6 1 [4,14,38] (by decide)
  have XpB:=zl 61 0 [60,63,57,53,29] (by decide)
  have XpC:=zu 51 0 [49,55,59] (by decide)
  have XpD:=zl 24 1 [25,26,28,16,8] (by decide)
  have XpE:=zu 14 1 [15,10,6] (by decide)
  have XpG:=zs 62 (by decide)
  have XpH:=zu 51 1 [49,55,19] (by decide)
  have XpI:=zu 3 1 [2,19,35] (by decide)
  have XpJ:=zu 25 1 [24,29,17] (by decide)
  have XpK:=zl 55 0 [54,53,51,63,39] (by decide)
  have XpL:=zu 9 0 [11,13,1] (by decide)
  have XpP:=zl 19 1 [18,17,23,3,51] (by decide)
  have XpS:=zl 9 1 [8,11,13,1,25] (by decide)
  have XpT:=zu 45 0 [44,61,13] (by decide)
  have XpV:=zu 53 1 [52,55,61] (by decide)
  have XpZ:=zu 54 0 [55,50,62] (by decide)
  have Xqa:=zu 43 0 [42,35,11] (by decide)
  have Xqb:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xqc:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xqe:=zu 25 0 [24,27,17] (by decide)
  have Xqf:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xqj:=zu 25 1 [17,9,57] (by decide)
  have Xql:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xqm:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xqo:=zu 53 1 [55,49,61] (by decide)
  have Xqp:=zu 5 1 [4,21,37] (by decide)
  have Xqr:=zu 11 0 [9,27,43] (by decide)
  have Xqt:=zu 25 0 [24,17,57] (by decide)
  have Xqu:=zu 62 1 [58,54,30] (by decide)
  have Xqv:=zu 21 1 [20,29,53] (by decide)
  have Xqw:=zu 38 1 [39,34,6] (by decide)
  have Xqy:=zl 30 0 [31,26,22,14,62] (by decide)
  have Xqz:=zu 35 1 [34,33,51] (by decide)
  have XqB:=zu 26 1 [30,18,10] (by decide)
  have XqD:=zs 61 (by decide)
  have XqE:=zs 36 (by decide)
  have XqF:=zu 27 0 [25,31,19] (by decide)
  have XqH:=zu 14 1 [15,12,10] (by decide)
  have XqJ:=zu 37 0 [36,53,5] (by decide)
  have XqK:=zu 51 1 [50,35,19] (by decide)
  have XqL:=zu 25 0 [27,9,57] (by decide)
  have XqO:=zu 26 0 [27,24,30] (by decide)
  have XqR:=zu 39 0 [37,35,47] (by decide)
  have XqS:=zu 6 1 [2,14,38] (by decide)
  have XqU:=zu 57 0 [61,49,41] (by decide)
  have XqW:=zu 54 1 [50,62,38] (by decide)
  have XqX:=zl 7 0 [6,5,3,15,39] (by decide)
  have XqY:=zu 27 0 [25,19,59] (by decide)
  have XqZ:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xra:=zu 3 1 [1,19,35] (by decide)
  have Xrb:=zu 25 1 [24,29,9] (by decide)
  have Xrc:=zu 41 0 [43,33,57] (by decide)
  have Xrd:=zu 9 0 [11,13,25] (by decide)
  have Xrg:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xrh:=zu 38 0 [36,34,54] (by decide)
  have Xri:=zu 25 1 [29,17,9] (by decide)
  have Xrk:=zu 30 0 [31,26,14] (by decide)
  have Xrm:=zu 35 0 [33,43,51] (by decide)
  have Xrn:=zs 1 (by decide)
  have Xro:=zu 5 0 [4,7,13] (by decide)
  have Xrp:=zu 26 0 [24,30,18] (by decide)
  have Xrs:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xru:=zu 43 0 [42,59,11] (by decide)
  have Xrv:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xrx:=zu 61 1 [57,53,45] (by decide)
  have Xrz:=zl 51 0 [50,49,59,35,19] (by decide)
  have XrA:=zl 33 1 [32,35,37,41,1] (by decide)
  have XrB:=zs 49 (by decide)
  have XrC:=zu 62 1 [60,58,54] (by decide)
  have XrD:=zl 37 0 [39,33,45,53,5] (by decide)
  have XrG:=zl 11 0 [10,9,15,3,27] (by decide)
  have XrH:=zl 35 1 [34,33,43,51,3] (by decide)
  have XrK:=zu 37 0 [36,39,33] (by decide)
  have XrL:=zu 51 1 [50,55,19] (by decide)
  have XrM:=zu 3 0 [2,7,11] (by decide)
  have XrN:=zu 25 0 [24,9,57] (by decide)
  have XrP:=zl 28 0 [29,30,20,12,60] (by decide)
  have XrR:=zl 25 1 [24,29,17,9,57] (by decide)
  have XrS:=zl 55 1 [54,53,51,63,39] (by decide)
  have XrT:=zu 10 0 [11,2,42] (by decide)
  have XrU:=zu 17 1 [19,21,49] (by decide)
  have XrV:=zu 35 1 [34,33,3] (by decide)
  have XrW:=zu 39 0 [38,47,55] (by decide)
  have XrX:=zu 6 0 [7,2,14] (by decide)
  have XrZ:=zu 31 1 [30,29,23] (by decide)
  have Xsa:=zu 61 0 [60,57,53] (by decide)
  have Xsb:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xsc:=zu 25 0 [17,9,57] (by decide)
  have Xse:=zu 9 0 [8,11,13] (by decide)
  have Xsj:=zl 30 1 [31,28,26,22,14] (by decide)
  have Xsl:=zu 35 1 [33,43,51] (by decide)
  have Xso:=zu 39 1 [37,35,55] (by decide)
  have Xsp:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xsq:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xsr:=zu 33 1 [35,37,49] (by decide)
  have Xst:=zu 9 0 [11,13,41] (by decide)
  have Xsu:=zu 45 0 [44,41,13] (by decide)
  have Xsw:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xsx:=zs 4 (by decide)
  have XsC:=zb 28 1 (by decide)
  have XsD:=zp false [5,29,63] [] 0 0 (by decide)
  have XsE:=zp true [19,22,26] [] 0 0 (by decide)
  have XsF:=zc 3 (by decide)
  have XsG:=zb 33 5 (by decide)
  have XsH:=zb 55 3 (by decide)
  have XsI:=zb 11 5 (by decide)
  have XsJ:=zb 38 0 (by decide)
  have XsK:=zb 61 1 (by decide)
  have XsL:=zp false [29,63] [40] 1 0 (by decide)
  have XsM:=zb 44 1 (by decide)
  have XsN:=zp true [22,59,61] [] 0 0 (by decide)
  have XsO:=zb 23 1 (by decide)
  have XsP:=zb 51 5 (by decide)
  have XsQ:=zp false [3,63] [40] 1 0 (by decide)
  have XsR:=zp true [22,26,61] [] 0 0 (by decide)
  have XsS:=zb 35 2 (by decide)
  have XsT:=zp false [6,29,63] [] 0 0 (by decide)
  have XsU:=zp true [22,35,59] [] 0 0 (by decide)
  have XsV:=zp false [3,17,51] [] 0 0 (by decide)
  have XsW:=zb 61 5 (by decide)
  have XsX:=zp false [3,30,63] [] 0 0 (by decide)
  have XsY:=zb 18 1 (by decide)
  have XsZ:=zc 4 (by decide)
  have Xta:=zp true [47,55,61] [] 0 0 (by decide)
  have Xtb:=zp true [26,61,62] [] 0 0 (by decide)
  have Xtc:=zp false [5,15,27] [] 0 0 (by decide)
  have Xtd:=zb 31 4 (by decide)
  have Xte:=zb 53 4 (by decide)
  have Xtf:=zp true [22,31,38] [] 0 0 (by decide)
  have Xtg:=zp false [3,9,63] [] 0 0 (by decide)
  have Xth:=zb 59 2 (by decide)
  have Xti:=zp false [6,63] [40] 1 0 (by decide)
  have Xtj:=zp false [17,18,63] [] 0 0 (by decide)
  have Xtk:=zp false [27,30,63] [] 0 0 (by decide)
  have Xtl:=zp false [3,18,51] [] 0 0 (by decide)
  have Xtm:=zb 14 1 (by decide)
  have Xtn:=zb 41 4 (by decide)
  have Xto:=zb 62 2 (by decide)
  have Xtp:=zp false [15,27] [40] 1 0 (by decide)
  have Xtq:=zb 18 5 (by decide)
  have Xtr:=zb 47 3 (by decide)
  have Xts:=zb 54 5 (by decide)
  have Xtt:=zp false [3,15,27] [] 0 0 (by decide)
  have Xtu:=zb 11 1 (by decide)
  have Xtv:=zb 37 1 (by decide)
  have Xtw:=zp false [17,23,51] [] 0 0 (by decide)
  have Xtx:=zp true [22,37,61] [] 0 0 (by decide)
  have Xty:=zp false [3,23,51] [] 0 0 (by decide)
  have Xtz:=zb 14 5 (by decide)
  have XtA:=zb 42 2 (by decide)
  have XtB:=zp false [29,54,63] [] 0 0 (by decide)
  have XtC:=zb 48 0 (by decide)
  have XtD:=zp false [15,18,63] [] 0 0 (by decide)
  have XtE:=zp true [22,26,31] [] 0 0 (by decide)
  have XtF:=zb 26 2 (by decide)
  have XtG:=zb 28 4 (by decide)
  have XtH:=zp false [5,30,63] [] 0 0 (by decide)
  have XtI:=zb 51 0 (by decide)
  have XtJ:=zp false [20,29,63] [] 0 0 (by decide)
  have XtK:=zb 0 4 (by decide)
  have XtL:=zb 34 4 (by decide)
  have XtM:=zp true [35,37,38] [] 0 0 (by decide)
  have XtN:=zp false [3,15,63] [] 0 0 (by decide)
  have XtO:=zb 38 2 (by decide)
  have XtP:=zp true [37,38,55] [] 0 0 (by decide)
  have XtQ:=zc 7 (by decide)
  have XtR:=zp true [22,38,59] [] 0 0 (by decide)
  have XtS:=zp false [29,63] [46] 0 0 (by decide)
  have XtT:=zb 17 4 (by decide)
  have XtU:=zb 44 2 (by decide)
  have XtV:=zp false [9,29,63] [] 0 0 (by decide)
  have XtW:=zp false [18,23,51] [] 0 0 (by decide)
  have XtX:=zb 23 2 (by decide)
  have XtY:=zb 31 0 (by decide)
  have XtZ:=zb 53 0 (by decide)
  have Xua:=zp false [15,24,63] [] 0 0 (by decide)
  have Xub:=zp true [22,26,62] [] 0 0 (by decide)
  have Xuc:=zb 35 3 (by decide)
  have Xud:=zp false [17,18,23] [] 0 0 (by decide)
  have Xue:=zp true [22,35,61] [] 0 0 (by decide)
  have Xuf:=zp false [3,17,63] [] 0 0 (by decide)
  have Xug:=zb 41 1 (by decide)
  have Xuh:=zb 62 0 (by decide)
  have Xui:=zp false [17,27,63] [] 0 0 (by decide)
  have Xuj:=zp false [3,33,39] [] 0 0 (by decide)
  have Xuk:=zb 18 2 (by decide)
  have Xul:=zb 47 0 (by decide)
  have Xum:=zp false [18,27,63] [] 0 0 (by decide)
  have Xun:=zb 31 5 (by decide)
  have Xuo:=zb 53 5 (by decide)
  have Xup:=zp false [23,29,63] [] 0 0 (by decide)
  have Xuq:=zp false [3,15,18] [] 0 0 (by decide)
  have Xur:=zb 7 5 (by decide)
  have Xus:=zc 8 (by decide)
  have Xut:=zp false [3,18,63] [] 0 0 (by decide)
  have Xuu:=zb 14 2 (by decide)
  have Xuv:=zb 41 5 (by decide)
  have Xuw:=zb 62 3 (by decide)
  have Xux:=zp false [29,39,63] [] 0 0 (by decide)
  have Xuy:=zb 20 0 (by decide)
  have Xuz:=zb 47 4 (by decide)
  have XuA:=zp false [9,57,63] [] 0 0 (by decide)
  have XuB:=zp false [54,63] [40] 1 0 (by decide)
  have XuC:=zb 33 2 (by decide)
  have XuD:=zp false [6,15,63] [] 0 0 (by decide)
  have XuE:=zb 55 0 (by decide)
  have XuF:=zp false [15,33,63] [] 0 0 (by decide)
  have XuG:=zb 11 2 (by decide)
  have XuH:=zp false [9,15,63] [] 0 0 (by decide)
  have XuI:=zp false [17,23,63] [] 0 0 (by decide)
  have XuJ:=zp true [22,37,62] [] 0 0 (by decide)
  have XuK:=zp false [27,51,63] [] 0 0 (by decide)
  have XuL:=zp false [3,23,63] [] 0 0 (by decide)
  have XuM:=zb 17 0 (by decide)
  have XuN:=zb 42 4 (by decide)
  have XuO:=zp false [9,27,39] [] 0 0 (by decide)
  have XuP:=zp true [22,55,59] [] 0 0 (by decide)
  have XuQ:=zp false [29,57,63] [] 0 0 (by decide)
  have XuR:=zb 20 4 (by decide)
  have XuS:=zb 48 1 (by decide)
  have XuT:=zp true [22,26,35] [] 0 0 (by decide)
  have XuU:=zb 26 5 (by decide)
  have XuV:=zb 51 1 (by decide)
  have XuW:=zp true [19,22,35] [] 0 0 (by decide)
  have XuX:=zp true [22,26,55] [] 0 0 (by decide)
  have XuY:=zb 35 0 (by decide)
  have XuZ:=zp false [6,27,63] [] 0 0 (by decide)
  have Xva:=zp false [15,53,63] [] 0 0 (by decide)
  have Xvb:=zp false [3,17,18] [] 0 0 (by decide)
  have Xvc:=zb 38 3 (by decide)
  have Xvd:=zb 61 2 (by decide)
  have Xve:=zp false [29,63] [46] 0 1 (by decide)
  have Xvf:=zp true [26,31,62] [] 0 0 (by decide)
  have Xvg:=zb 17 5 (by decide)
  have Xvh:=zb 44 4 (by decide)
  have Xvi:=zp false [18,23,63] [] 0 0 (by decide)
  have Xvj:=zp true [22,61,62] [] 0 0 (by decide)
  have Xvk:=zb 23 5 (by decide)
  have Xvl:=zb 31 1 (by decide)
  have Xvm:=zb 53 1 (by decide)
  have Xvn:=zp true [35,38,55] [] 0 0 (by decide)
  have Xvo:=zb 59 0 (by decide)
  have Xvp:=zp true [22,35,62] [] 0 0 (by decide)
  have Xvq:=zp false [3,18,23] [] 0 0 (by decide)
  have Xvr:=zb 41 2 (by decide)
  have Xvs:=zc 6 (by decide)
  have Xvt:=zp false [29,33,63] [] 0 0 (by decide)
  have Xvu:=zb 47 1 (by decide)
  have Xvv:=zp false [39,53,63] [] 0 0 (by decide)
  have Xvw:=zb 54 0 (by decide)
  have Xvx:=zp false [15,29,63] [] 0 0 (by decide)
  have Xvy:=zb 59 3 (by decide)
  have Xvz:=zp false [27,63] [40] 1 0 (by decide)
  have XvA:=zb 14 3 (by decide)
  have XvB:=zb 42 0 (by decide)
  have XvC:=zb 62 4 (by decide)
  have XvD:=zp false [29,51,63] [] 0 0 (by decide)
  have XvE:=zp false [5,6,15] [] 0 0 (by decide)
  have XvF:=zb 20 1 (by decide)
  have XvG:=zl 62 1 [63,58,54,46,30] (by decide)
  have XvH:=zb 26 0 (by decide)
  have XvI:=zb 55 1 (by decide)
  have XvJ:=zb 11 3 (by decide)
  have XvK:=zb 37 3 (by decide)
  have XvL:=zc 1 (by decide)
  have XvM:=zb 17 1 (by decide)
  have XvN:=zb 42 5 (by decide)
  have XvO:=zp false [9,27,57] [] 0 0 (by decide)
  have XvP:=zp true [22,55,61] [] 0 0 (by decide)
  have XvQ:=zb 20 5 (by decide)
  have XvR:=zb 48 2 (by decide)
  have XvS:=zb 51 2 (by decide)
  have XvT:=zp true [19,22,37] [] 0 0 (by decide)
  have XvU:=zp false [15,23,63] [] 0 0 (by decide)
  have XvV:=zp false [18,63] [40] 1 0 (by decide)
  have XvW:=zb 35 1 (by decide)
  have XvX:=zp true [35,37,55] [] 0 0 (by decide)
  have XvY:=zp true [22,35,55] [] 0 0 (by decide)
  have XvZ:=zp false [3,17,23] [] 0 0 (by decide)
  have Xwa:=zb 38 5 (by decide)
  have Xwb:=zb 61 4 (by decide)
  have Xwc:=zp true [19,37,55] [] 0 0 (by decide)
  have Xwd:=zp false [29,30,63] [] 0 0 (by decide)
  have Xwe:=zp false [3,29,63] [] 0 0 (by decide)
  have Xwf:=zb 18 0 (by decide)
  have Xwg:=zp true [22,25,35] [] 0 0 (by decide)
  have Xwh:=zp true [25,26,31] [] 0 0 (by decide)
  have Xwi:=zp false [33,53,63] [] 0 0 (by decide)
  have Xwj:=zb 24 0 (by decide)
  have Xwk:=zb 31 2 (by decide)
  have Xwl:=zb 53 2 (by decide)
  have Xwm:=zp false [15,27,63] [] 0 0 (by decide)
  have Xwn:=zp false [23,63] [40] 1 0 (by decide)
  have Xwo:=zp false [23,27,63] [] 0 0 (by decide)
  have Xwp:=zb 7 0 (by decide)
  have Xwq:=zb 35 5 (by decide)
  have Xwr:=zb 59 1 (by decide)
  have Xws:=zp false [17,18,51] [] 0 0 (by decide)
  have Xwt:=zp false [27,29,63] [] 0 0 (by decide)
  have Xwu:=zb 14 0 (by decide)
  have Xwv:=zb 41 3 (by decide)
  have Xww:=zp false [9,23,63] [] 0 0 (by decide)
  have Xwx:=zb 62 1 (by decide)
  have Xwy:=zp false [17,29,63] [] 0 0 (by decide)
  have Xwz:=zp false [3,39,63] [] 0 0 (by decide)
  have XwA:=zb 18 4 (by decide)
  have XwB:=zb 47 2 (by decide)
  have XwC:=zp false [18,29,63] [] 0 0 (by decide)
  have XwD:=zp false [53,63] [40] 1 0 (by decide)
  have XwE:=zb 33 0 (by decide)
  have XwF:=zp false [15,30,63] [] 0 0 (by decide)
  have XwG:=zp false [3,15,24] [] 0 0 (by decide)
  have XwH:=zb 11 0 (by decide)
  have XwI:=zb 59 4 (by decide)
  have XwJ:=zb 14 4 (by decide)
  have XwK:=zb 42 1 (by decide)
  have XwL:=zb 62 5 (by decide)
  have XwM:=zp false [33,63] [40] 1 0 (by decide)
  have XwN:=zp false [29,53,63] [] 0 0 (by decide)
  have XwO:=zb 20 2 (by decide)
  have XwP:=zb 47 5 (by decide)
  have XwQ:=zp false [15,17,63] [] 0 0 (by decide)
  have XwR:=zp false [17,63] [40] 1 0 (by decide)
  have XwS:=zl 62 1 [60,58,54,46,30] (by decide)
  have XwT:=zb 26 1 (by decide)
  have XwU:=zb 33 4 (by decide)
  have XwV:=zp true [22,35,37] [] 0 0 (by decide)
  have XwW:=zb 11 4 (by decide)
  have XwX:=zb 37 4 (by decide)
  have XwY:=zb 61 0 (by decide)
  have XwZ:=zp false [3,27,63] [] 0 0 (by decide)
  have Xxa:=zb 17 2 (by decide)
  have Xxb:=zp false [9,27,63] [] 0 0 (by decide)
  have Xxc:=zb 48 4 (by decide)
  have Xxd:=zb 28 0 (by decide)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u22 := (R u86 (zs 21 (by decide)) 86)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk1.1.1.1.1.2.1
  have Xac:=bk65.1.2.2.1.2.1
  have Xad:=bk65.2.1.2.1.2.1
  have Xae:=bk65.1.1.1.1.2.1
  have Xag:=bk1.1.2.1.1.2.2
  have Xah:=bk65.2.1.1.1.2.1
  have Xai:=bk1.2.2.1.1.1
  have Xaj:=bk1.1.2.2.1.1
  have Xak:=bk1.2.1.2.1.1
  have Xal:=bk65.2.2.1.2.1.1
  have Xam:=bk65.1.2.1.2.1.2
  have Xan:=bk1.2.1.1.1.2.2
  have Xao:=bk1.1.1.2.1.2.1
  have Xaq:=bk65.1.2.1.2.2.2
  have Xar:=bk65.1.1.1.2.1
  have Xas:=bk1.2.2.1.1.2.2
  have Xat:=bk1.1.2.1.2.1.1
  have Xau:=bk65.1.2.1.1.2.1
  have Xav:=bk65.2.1.1.1.2.2
  have Xaw:=bk65.1.1.2.1.2.1
  have Xax:=bk65.2.2.1.2.1.2
  have Xaz:=bk65.1.1.2.2.2.1
  have XaA:=bk65.1.2.1.2.2.1
  have XaB:=bk65.2.1.2.1.2.2
  have XaE:=bk65.1.2.2.1.1
  have XaF:=bk65.2.1.1.2.1.2
  have XaG:=bk65.1.1.1.2.2.1
  have XaJ:=bk65.1.1.2.1.2.2
  have XaK:=bk1.2.1.1.2.1.2
  have XaM:=bk65.2.2.1.2.2.2
  have XaN:=bk65.1.2.1.1.2.2
  have XaO:=bk65.2.1.1.2.2.2
  have XaR:=bk65.2.1.1.2.2.1
  have XaS:=bk1.2.2.1.2.2.2
  have XaT:=bk1.1.2.1.2.2.2
  have XaU:=bk65.2.2.1.1.2.2
  have XaV:=bk1.1.2.1.1.2.1
  have XaW:=bk1.2.1.1.1.2.1
  have XaY:=bk65.1.2.1.2.1.1
  have XaZ:=bk65.2.1.2.1.1
  have Xbd:=bk49.2.1.2.2.1
  have Xbj:=bk45.2.1.2.1.2.1
  have Xbm:=bk113.1.2.1.2.2.2
  have Xbr:=bk107.2.1.1.1.1
  have Xbs:=bk107.1.1.1.2.1.2
  have Xbw:=bk113.2.1.2.1.2.2
  have XbJ:=bk109.1.2.2.1.2
  have XbK:=bk43.2.2.2.2.1.2
  have XbQ:=bk113.2.2.2.1.1
  have XbV:=bk109.2.2.1.1.2
  have Xce:=bk109.2.2.2.1.2.2
  have Xcl:=bk107.2.1.2.2.2.1
  have Xct:=bk109.1.2.1.2.2.1
  have Xcu:=bk43.2.2.1.2.2.2
  have Xcx:=bk49.1.2.1.2.2.2
  have XcC:=bk113.2.1.2.2.2.1
  have XcH:=bk43.2.2.1.1.2.2
  have XcT:=bk109.2.2.2.2.2.1
  have XcW:=bk113.2.1.1.1.2.1
  have Xdi:=bk65.2.2.2.2.1.1
  have Xdk:=bk107.2.2.2.2.1.2
  have Xdm:=bk43.1.1.2.1.2.2
  have Xdn:=bk49.1.2.2.2.1
  have Xdy:=bk107.2.2.1.1.2.2
  have XdT:=bk107.1.2.1.2.1.1
  have XdW:=bk107.2.2.1.2.2.2
  have XdY:=bk49.2.2.1.1.2.2
  have Xea:=bk113.2.2.1.2.1
  have Xeh:=bk113.1.2.1.2.2.1
  have Xej:=bk65.2.2.1.1.1
  have Xel:=bk107.1.2.2.2.1.1
  have Xem:=bk113.2.2.2.1.2.1
  have Xen:=bk107.1.1.1.2.2.1
  have Xet:=bk113.2.1.2.2.1
  have Xez:=bk109.1.1.2.1.1
  have XeE:=bk109.2.1.1.2.2.2
  have XeJ:=bk113.2.2.1.2.2.2
  have XeN:=bk109.2.1.2.1.2
  have XeP:=bk113.2.1.1.1.1
  have XeT:=bk107.1.2.1.2.2.2
  have XeY:=bk109.2.2.2.1.2.1
  have Xfb:=bk113.2.1.1.2.1
  have Xfg:=bk107.2.1.2.2.2.2
  have Xfj:=bk113.1.1.1.2.1
  have Xfo:=bk65.2.2.2.2.2.2
  have Xfp:=bk109.1.2.1.2.1
  have Xfq:=bk43.2.2.2.2.2.2
  have Xfx:=bk43.1.2.1.2.2.2
  have XfA:=bk43.2.2.1.2.1.1
  have XfY:=bk107.2.2.2.1.2.2
  have Xgb:=bk49.1.2.2.1.2.2
  have Xgh:=bk107.1.2.2.2.2.1
  have Xgj:=bk43.1.1.1.2.2.1
  have Xgl:=bk107.2.2.1.2.1.1
  have Xgp:=bk49.2.1.1.1.2.1
  have Xgx:=bk109.1.1.1.2.1
  have XgA:=bk45.1.1.2.2.2.1
  have XgF:=bk109.1.2.2.2.2.1
  have XgK:=bk107.1.2.1.2.1.2
  have XgM:=bk107.2.2.2.2.2.2
  have XgN:=bk49.1.2.1.1.2.2
  have XgR:=bk113.2.2.1.1.2.2
  have XgY:=bk113.1.2.2.2.2.1
  have Xhd:=bk107.1.1.1.2.2.2
  have Xhg:=bk45.2.2.2.2.2.2
  have Xhq:=bk109.1.1.2.2.1
  have Xhu:=bk43.2.2.2.1.2.1
  have XhE:=bk113.2.2.1.2.2.1
  have XhK:=bk113.1.2.2.2.2.2
  have XhS:=bk109.2.2.2.1.1
  have XhV:=bk113.2.1.1.1.2.2
  have Xib:=bk107.2.1.1.2.2.2
  have Xie:=bk113.1.1.1.2.2.1
  have Xil:=bk65.2.2.2.2.1.2
  have Xin:=bk109.2.1.2.1.1
  have Xio:=bk43.2.2.2.2.2.1
  have Xir:=bk49.1.2.1.2.2.1
  have Xix:=bk43.1.2.1.2.2.1
  have XiA:=bk43.2.2.1.1.2.1
  have XiD:=bk49.2.1.2.1.2.1
  have XiT:=bk113.1.1.2.1.2.2
  have XiZ:=bk45.2.2.1.1.1
  have Xja:=bk107.2.2.2.1.2.1
  have Xjc:=bk107.1.1.2.1.2.2
  have Xjd:=bk49.1.2.2.1.2.1
  have Xjl:=bk107.1.1.2.1.1
  have Xjn:=bk107.2.2.1.1.2.1
  have Xjo:=bk45.2.2.2.2.1.1
  have Xju:=bk109.1.1.1.1.2
  have Xjy:=bk45.1.2.1.1.2.1
  have XjC:=bk109.1.2.2.2.1
  have XjF:=bk113.1.2.1.1.1
  have XjM:=bk107.2.2.2.2.2.1
  have XjO:=bk113.1.2.2.1.1
  have XjQ:=bk49.2.1.2.2.2.2
  have XjS:=bk113.2.2.1.1.1
  have XjV:=bk109.2.1.2.2.2.2
  have XjX:=bk113.1.2.2.2.1
  have Xkg:=bk113.2.1.2.1.1
  have Xks:=bk1.2.2.2.2.1.2
  have Xku:=bk109.1.2.2.1.1
  have Xkv:=bk43.2.2.2.1.1
  have XkB:=bk113.2.1.2.2.2.2
  have XkG:=bk43.2.2.1.2.1.2
  have XkK:=bk113.1.2.1.2.1
  have XkQ:=bk107.2.1.1.2.1.2
  have XkU:=bk109.2.2.2.2.2.2
  have XkW:=bk113.2.1.1.2.2.2
  have Xlc:=bk45.1.2.2.2.1
  have Xlf:=bk113.1.1.1.2.2.2
  have Xll:=bk107.2.2.2.2.1.1
  have Xlo:=bk49.1.2.1.2.1
  have Xlw:=bk43.2.1.1.2.1.2
  have Xly:=bk107.2.2.1.2.1.2
  have XlA:=bk49.2.1.1.2.2.2
  have XlG:=bk49.1.1.1.1.2.2
  have XlI:=bk45.1.1.2.2.1
  have XlP:=bk45.1.2.1.2.2.1
  have XlT:=bk113.1.1.2.2.1
  have XlZ:=bk45.2.2.1.1.2.2
  have Xmb:=bk107.1.1.2.2.1.2
  have Xmj:=bk107.1.2.2.2.1.2
  have Xml:=bk107.1.1.2.1.2.1
  have Xmo:=bk49.2.1.1.1.1
  have Xmx:=bk49.1.1.2.1.2.1
  have XmD:=bk109.2.1.1.1.1
  have XmO:=bk107.2.2.1.2.2.1
  have XmQ:=bk113.1.2.2.1.2.1
  have XmS:=bk49.2.2.1.2.1
  have XmT:=bk65.1.2.2.2.1.2
  have XmU:=bk65.1.1.2.2.2.2
  have XmV:=bk65.2.1.2.2.2.2
  have XmW:=bk49.2.2.2.1.1
  have XmY:=bk45.2.2.2.1.2.1
  have Xnd:=bk49.1.1.2.1.2.2
  have Xni:=bk113.1.1.2.2.2.1
  have Xnl:=bk43.1.2.2.2.1.2
  have Xnm:=bk113.1.2.2.1.2.2
  have Xnq:=bk107.1.2.2.1.1
  have Xnt:=bk113.2.1.1.2.2.1
  have Xnu:=bk65.1.2.2.2.1.1
  have Xnz:=bk109.1.1.2.2.2.1
  have XnE:=bk65.1.1.1.1.2.2
  have XnF:=bk43.1.2.2.1.2.2
  have XnJ:=bk45.2.1.1.1.1
  have XnK:=bk65.2.1.2.2.1.1
  have XnL:=bk113.1.1.1.1.2.2
  have XnP:=bk43.1.2.1.1.2.1
  have XnS:=bk65.1.1.2.1.1
  have XnV:=bk49.2.1.1.1.2.2
  have XnX:=bk43.2.1.2.2.1.1
  have XnY:=bk49.1.1.1.2.1
  have XnZ:=bk45.1.1.2.2.2.2
  have Xoe:=bk113.1.1.2.1.2.1
  have Xok:=bk1.1.2.2.2.1.2
  have Xol:=bk107.1.1.2.2.2.2
  have Xom:=bk49.1.2.2.2.2.1
  have Xor:=bk65.1.2.2.2.2.1
  have Xos:=bk65.1.2.1.1.1
  have Xox:=bk43.2.1.1.2.2.2
  have XoA:=bk49.1.1.2.2.2.2
  have XoC:=bk65.2.1.1.2.1.1
  have XoF:=bk43.2.2.2.1.2.2
  have XoI:=bk113.1.2.1.1.2.2
  have XoL:=bk43.2.1.1.1.1
  have XoU:=bk1.2.1.2.2.1.1
  have XoZ:=bk49.1.2.2.1.1
  have Xpg:=bk1.1.2.2.1.2.2
  have Xpk:=bk1.2.1.2.1.2.1
  have Xpn:=bk45.2.1.1.1.2.2
  have Xpo:=bk65.2.1.2.2.1.2
  have Xpp:=bk113.1.1.1.1.2.1
  have Xps:=bk43.1.2.1.2.1.1
  have Xpv:=bk45.2.2.1.1.2.1
  have Xpx:=bk65.2.2.1.2.2.1
  have XpA:=bk49.1.1.1.2.2.1
  have XpF:=bk113.1.1.2.1.1
  have XpM:=bk45.2.1.2.2.1
  have XpN:=bk1.1.2.2.2.2.1
  have XpO:=bk107.1.1.2.2.2.1
  have XpQ:=bk49.2.2.1.1.1
  have XpR:=bk1.1.1.2.1.2.2
  have XpU:=bk65.1.2.2.2.2.2
  have XpW:=bk107.1.2.2.1.2.1
  have XpX:=bk113.2.2.2.2.1.2
  have XpY:=bk113.2.1.2.1.2.1
  have Xqd:=bk49.1.1.2.2.2.1
  have Xqg:=bk1.2.2.2.2.2.1
  have Xqh:=bk109.1.2.1.2.2.2
  have Xqi:=bk1.2.2.1.2.1.1
  have Xqk:=bk43.1.2.2.2.1.1
  have Xqn:=bk1.1.2.2.1.2.1
  have Xqq:=bk107.1.2.1.2.2.1
  have Xqs:=bk1.2.1.2.2.1.2
  have Xqx:=bk65.2.2.1.1.2.1
  have XqA:=bk1.1.2.2.2.1.1
  have XqC:=bk43.2.1.2.1.2.2
  have XqG:=bk45.1.2.2.1.1
  have XqI:=bk65.2.1.2.2.2.1
  have XqM:=bk43.1.2.1.2.1.2
  have XqN:=bk65.1.1.2.2.1.1
  have XqP:=bk107.1.2.2.2.2.2
  have XqQ:=bk49.2.1.1.2.2.1
  have XqT:=bk43.2.1.2.2.2.1
  have XqV:=bk49.1.1.1.1.2.1
  have Xre:=bk45.2.1.2.2.2.1
  have Xrf:=bk1.1.2.2.2.2.2
  have Xrj:=bk43.1.2.2.2.2.1
  have Xrl:=bk65.2.1.1.1.1
  have Xrq:=bk107.1.2.2.1.2.2
  have Xrr:=bk113.2.2.2.2.2.2
  have Xrt:=bk65.1.2.2.1.2.2
  have Xrw:=bk49.1.2.1.1.1
  have Xry:=bk109.1.1.2.2.2.2
  have XrE:=bk65.1.1.1.1.1
  have XrF:=bk43.1.2.2.1.2.1
  have XrI:=bk1.2.1.2.1.2.2
  have XrJ:=bk1.2.1.2.2.2.1
  have XrO:=bk65.2.2.2.1.2.1
  have XrQ:=bk65.1.1.1.2.2.2
  have XrY:=bk43.2.1.2.1.2.1
  have Xsd:=bk107.1.2.1.1.2.2
  have Xsf:=bk107.2.2.2.1.1
  have Xsg:=bk49.1.2.2.2.2.2
  have Xsh:=bk65.1.1.2.2.1.2
  have Xsi:=bk65.2.2.2.1.1
  have Xsk:=bk45.2.2.2.1.2.2
  have Xsm:=bk43.2.1.2.2.2.2
  have Xsn:=bk45.1.2.1.1.1
  have Xss:=bk113.1.1.2.2.2.2
  have Xsv:=bk1.2.1.1.1.1
  have Xsy:=bk1.2.1.2.2.2.2
  have Xsz:=bk1.1.1.1.2.1
  have XsA:=bk1.2.2.1.2.1.2
  have XsB:=bk1.1.2.1.2.1.2
  by_cases h14 : (∃ i, (z i).2.val=13 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
    have u13 := (R u45 (R u29 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 29) 45)
    have good : Claims4 f s30269 := ⟨⟨⟨⟨⟨⟨Xaa,XsC,Xaa,Xaa⟩,⟨(R Xbb u92 92),(zp true [14,19,26] [] 0 0 (by decide)),(R Xbb u92 92),(R Xbb u92 92)⟩,⟨Xbc,(zp true [31,38,55] [] 0 0 (by decide)),Xbc,Xbc⟩,⟨Xbd,(R (R (R XsD u30 30) u64 64) u128 128),Xbd,Xbd⟩⟩,⟨⟨(R (R Xab u72 72) u76 76),(zb 48 5 (by decide)),(R (R Xab u72 72) u76 76),(R (R Xab u72 72) u76 76)⟩,⟨Xbe,(R (R XsE u23 23) u87 87),Xbe,Xbe⟩,⟨Xbf,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Xbf,Xbf⟩,⟨(R Xbg u64 64),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),(R Xbg u64 64),(R Xbg u64 64)⟩⟩,⟨⟨(R u12 Xbh 12),(R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u87 87),(R u12 Xbh 12),(R u12 Xbh 12)⟩,⟨(R u29 Xbi 29),(R (R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u29 Xbi 29),(R u29 Xbi 29)⟩,⟨Xbj,(zp false [18,53] [40] 1 0 (by decide)),Xbj,Xbj⟩,⟨Xbk,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Xbk,Xbk⟩⟩,⟨⟨(R u113 XmT 113),(R (zp true [26,41] [32] 0 1 (by decide)) u106 106),(R u113 XmT 113),(R u113 XmT 113)⟩,⟨Xbl,(zp true [25,31,59] [] 0 0 (by decide)),Xbl,Xbl⟩,⟨Xbm,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Xbm,Xbm⟩,XsF⟩⟩,⟨⟨⟨XmU,XsG,XmU,XmU⟩,⟨(R u86 Xbn 86),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xbn 86),(R u86 Xbn 86)⟩,⟨Xbo,(zp true [31,61,62] [] 0 0 (by decide)),Xbo,Xbo⟩,⟨(R Xbp u22 22),(zp false [6,23,39] [] 0 0 (by decide)),(R Xbp u22 22),(R Xbp u22 22)⟩⟩,⟨⟨XmV,XsH,XmV,XmV⟩,⟨Xbq,(zp true [19,26,31] [] 0 0 (by decide)),Xbq,Xbq⟩,⟨Xbr,(zp false [6,17] [40] 1 0 (by decide)),Xbr,Xbr⟩,⟨XmW,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XmW,XmW⟩⟩,⟨⟨Xbs,(R (R (zp true [22,26] [32] 0 0 (by decide)) u23 23) u87 87),Xbs,Xbs⟩,⟨(R (R XmX u87 87) u93 93),(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),(R (R XmX u87 87) u93 93),(R (R XmX u87 87) u93 93)⟩,⟨(R Xbt u64 64),(zp false [24,57] [40] 1 0 (by decide)),(R Xbt u64 64),(R Xbt u64 64)⟩,⟨XmY,(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),XmY,XmY⟩⟩,⟨⟨Xbu,(zp true [31,55] [32] 0 1 (by decide)),Xbu,Xbu⟩,⟨Xbv,(R (zp true [25,41,61] [] 0 0 (by decide)) u106 106),Xbv,Xbv⟩,⟨Xbw,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Xbw,Xbw⟩,XsI⟩⟩,⟨⟨⟨Xac,XsJ,Xac,Xac⟩,⟨(R u8 Xbx 8),(R (zp true [14,26,41] [] 0 0 (by decide)) u106 106),(R u8 Xbx 8),(R u8 Xbx 8)⟩,⟨(R u8 Xby 8),(zp true [35,59,61] [] 0 0 (by decide)),(R u8 Xby 8),(R u8 Xby 8)⟩,⟨Xbz,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Xbz,Xbz⟩⟩,⟨⟨(R XmZ u72 72),XsK,(R XmZ u72 72),(R XmZ u72 72)⟩,⟨XbA,(zp true [19,35,62] [] 0 0 (by decide)),XbA,XbA⟩,⟨(R u43 (R u12 Xna 12) 43),(zp false [9,33] [40] 1 0 (by decide)),(R u43 (R u12 Xna 12) 43),(R u43 (R u12 Xna 12) 43)⟩,⟨Xnb,(zp false [17,24,57] [] 0 0 (by decide)),Xnb,Xnb⟩⟩,⟨⟨(R (R (R u14 (R Xnc u13 13) 14) u16 16) u30 30),(R (R (zp true [22,47] [32] 0 0 (by decide)) u23 23) u87 87),(R (R (R u14 (R Xnc u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Xnc u13 13) 14) u16 16) u30 30)⟩,⟨(R (R XbB u92 92) u128 128),(R (R (zp true [22,38,55] [] 0 0 (by decide)) u23 23) u87 87),(R (R XbB u92 92) u128 128),(R (R XbB u92 92) u128 128)⟩,⟨Xnd,(R (R (R XsL u30 30) u64 64) u128 128),Xnd,Xnd⟩,⟨(R (R Xne u30 30) u64 64),(R (R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R Xne u30 30) u64 64),(R (R Xne u30 30) u64 64)⟩⟩,⟨⟨XbC,(zp true [37,55] [16] 1 0 (by decide)),XbC,XbC⟩,⟨Xnf,(zp true [26,31,59] [] 0 0 (by decide)),Xnf,Xnf⟩,⟨XbD,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),XbD,XbD⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Xad,XsM,Xad,Xad⟩,⟨(R XbE u93 93),(zp true [14,37,55] [] 0 0 (by decide)),(R XbE u93 93),(R XbE u93 93)⟩,⟨XbF,(R (zp true [41,55,62] [] 0 0 (by decide)) u106 106),XbF,XbF⟩,⟨(R XbG u87 87),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R XbG u87 87),(R XbG u87 87)⟩⟩,⟨⟨(R (R u8 XbH 8) u16 16),(zp true [14,25] [16] 1 0 (by decide)),(R (R u8 XbH 8) u16 16),(R (R u8 XbH 8) u16 16)⟩,⟨(R u12 XbI 12),(zp true [19,61,62] [] 0 0 (by decide)),(R u12 XbI 12),(R u12 XbI 12)⟩,⟨XbJ,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),XbJ,XbJ⟩,⟨XbK,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),XbK,XbK⟩⟩,⟨⟨Xng,(zp true [25,31] [32] 0 1 (by decide)),Xng,Xng⟩,⟨Xnh,(R (R XsN u23 23) u87 87),Xnh,Xnh⟩,⟨Xni,(R (R (zp false [39,63] [40] 1 0 (by decide)) u64 64) u128 128),Xni,Xni⟩,⟨(R XbL u64 64),(zp false [33,39,54] [] 0 0 (by decide)),(R XbL u64 64),(R XbL u64 64)⟩⟩,⟨⟨XbM,(zp true [47,59] [32] 0 1 (by decide)),XbM,XbM⟩,⟨XbN,(R (zp true [26,41,62] [] 0 0 (by decide)) u106 106),XbN,XbN⟩,⟨Xnj,(zp false [5,9,24] [] 0 0 (by decide)),Xnj,Xnj⟩,XsO⟩⟩⟩,⟨⟨⟨⟨Xae,XbO,Xae,Xae⟩,⟨(R u86 XbP 86),(zp true [14,19,59] [] 0 0 (by decide)),(R u86 XbP 86),(R u86 XbP 86)⟩,⟨Xnk,(R (zp true [31,41,55] [] 0 0 (by decide)) u106 106),Xnk,Xnk⟩,⟨XbQ,(zp false [5,39,53] [] 0 0 (by decide)),XbQ,XbQ⟩⟩,⟨⟨(R (R Xaf u72 72) u76 76),XsP,(R (R Xaf u72 72) u76 76),(R (R Xaf u72 72) u76 76)⟩,⟨XbR,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),XbR,XbR⟩,⟨Xnl,(R (R XsQ u64 64) u128 128),Xnl,Xnl⟩,⟨XbS,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),XbS,XbS⟩⟩,⟨⟨(R (R (R XbT u76 76) u78 78) u106 106),(zp true [19,26] [16] 1 0 (by decide)),(R (R (R XbT u76 76) u78 78) u106 106),(R (R (R XbT u76 76) u78 78) u106 106)⟩,⟨XbU,(R (R XsR u23 23) u87 87),XbU,XbU⟩,⟨XbV,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),XbV,XbV⟩,⟨(R XbW u64 64),(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),(R XbW u64 64),(R XbW u64 64)⟩⟩,⟨⟨XbX,(zp true [26,59] [32] 0 1 (by decide)),XbX,XbX⟩,⟨XbY,(R (zp true [25,35,41] [] 0 0 (by decide)) u106 106),XbY,XbY⟩,⟨Xnm,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Xnm,Xnm⟩,Xnn⟩⟩,⟨⟨⟨Xag,XsS,Xag,Xag⟩,⟨(R u86 XbZ 86),(zp true [14,25,31] [] 0 0 (by decide)),(R u86 XbZ 86),(R u86 XbZ 86)⟩,⟨Xca,(zp true [35,37,62] [] 0 0 (by decide)),Xca,Xca⟩,⟨(R u86 Xno 86),(R (R (R XsT u30 30) u64 64) u128 128),(R u86 Xno 86),(R u86 Xno 86)⟩⟩,⟨⟨(R u14 (R u8 Xnp 8) 14),(zb 57 5 (by decide)),(R u14 (R u8 Xnp 8) 14),(R u14 (R u8 Xnp 8) 14)⟩,⟨Xcb,(zp true [19,26,47] [] 0 0 (by decide)),Xcb,Xcb⟩,⟨Xnq,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),Xnq,Xnq⟩,⟨Xnr,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xnr,Xnr⟩⟩,⟨⟨(R u12 Xcc 12),(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R u12 Xcc 12),(R u12 Xcc 12)⟩,⟨Xcd,(R (R XsU u23 23) u87 87),Xcd,Xcd⟩,⟨Xns,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Xns,Xns⟩,⟨Xce,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xce,Xce⟩⟩,⟨⟨Xcf,(zp true [31,61] [32] 0 1 (by decide)),Xcf,Xcf⟩,⟨Xcg,(zp true [25,47,61] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨Xnt,XsV,Xnt,Xnt⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Xnu,(zb 41 0 (by decide)),Xnu,Xnu⟩,⟨(R u86 Xch 86),(zp true [14,31,35] [] 0 0 (by decide)),(R u86 Xch 86),(R u86 Xch 86)⟩,⟨Xci,(zp true [37,47,61] [] 0 0 (by decide)),Xci,Xci⟩,⟨Xnv,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),Xnv,Xnv⟩⟩,⟨⟨(R u8 Xcj 8),XsW,(R u8 Xcj 8),(R u8 Xcj 8)⟩,⟨Xck,(zp true [19,37,62] [] 0 0 (by decide)),Xck,Xck⟩,⟨Xcl,(zp false [9,57] [40] 1 0 (by decide)),Xcl,Xcl⟩,⟨Xcm,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Xcm,Xcm⟩⟩,⟨⟨(R (R u14 (R Xnw u13 13) 14) u30 30),(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),(R (R u14 (R Xnw u13 13) 14) u30 30),(R (R u14 (R Xnw u13 13) 14) u30 30)⟩,⟨Xnx,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87) u106 106),Xnx,Xnx⟩,⟨(R u49 Xcn 49),(zp false [30,54] [40] 1 0 (by decide)),(R u49 Xcn 49),(R u49 Xcn 49)⟩,⟨Xny,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Xny,Xny⟩⟩,⟨⟨Xco,(zp true [37,62] [32] 0 1 (by decide)),Xco,Xco⟩,⟨Xnz,(R (zp true [26,35,41] [] 0 0 (by decide)) u106 106),Xnz,Xnz⟩,⟨Xcp,(R (R XsX u64 64) u128 128),Xcp,Xcp⟩,XsY⟩⟩,⟨⟨⟨Xah,XsZ,Xah,Xah⟩,⟨Xcq,(zp true [14,38,61] [] 0 0 (by decide)),Xcq,Xcq⟩,⟨(R Xcr u72 72),Xta,(R Xcr u72 72),(R Xcr u72 72)⟩,⟨(R Xcs u87 87),(zp false [9,39,57] [] 0 0 (by decide)),(R Xcs u87 87),(R Xcs u87 87)⟩⟩,⟨⟨(R XnA u13 13),(zp true [14,31] [32] 0 1 (by decide)),(R XnA u13 13),(R XnA u13 13)⟩,⟨XnB,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87),XnB,XnB⟩,⟨Xct,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),Xct,Xct⟩,⟨Xcu,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Xcu,Xcu⟩⟩,⟨⟨Xcv,(zp true [25,47] [16] 1 0 (by decide)),Xcv,Xcv⟩,⟨Xcw,(zp true [25,26,37] [] 0 0 (by decide)),Xcw,Xcw⟩,⟨Xcx,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Xcx,Xcx⟩,⟨XnC,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),XnC,XnC⟩⟩,⟨⟨Xcy,(zp true [47,61] [32] 0 1 (by decide)),Xcy,Xcy⟩,⟨XnD,Xtb,XnD,XnD⟩,⟨Xcz,(R (R Xtc u16 16) u92 92),Xcz,Xcz⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XnE,Xtd,XnE,XnE⟩,⟨(R u86 XcA 86),(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R u86 XcA 86),(R u86 XcA 86)⟩,⟨XcB,(zp true [31,47,55] [] 0 0 (by decide)),XcB,XcB⟩,⟨XcC,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),XcC,XcC⟩⟩,⟨⟨Xai,Xte,Xai,Xai⟩,⟨(R XcD u92 92),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R XcD u92 92),(R XcD u92 92)⟩,⟨XnF,(zp false [5,33] [40] 0 0 (by decide)),XnF,XnF⟩,⟨XcE,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),XcE,XcE⟩⟩,⟨⟨XcF,(zp true [19,37] [32] 0 1 (by decide)),XcF,XcF⟩,⟨(R u29 XcG 29),(R (R Xtf u23 23) u87 87),(R u29 XcG 29),(R u29 XcG 29)⟩,⟨(R u45 XcH 45),(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u45 XcH 45),(R u45 XcH 45)⟩,⟨(R (R XcI u92 92) u128 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),(R (R XcI u92 92) u128 128),(R (R XcI u92 92) u128 128)⟩⟩,⟨⟨XnG,(zp true [31,35] [16] 1 0 (by decide)),XnG,XnG⟩,⟨XcJ,(R (zp true [25,37,41] [] 0 0 (by decide)) u106 106),XcJ,XcJ⟩,⟨XnH,(R (R Xtg u64 64) u128 128),XnH,XnH⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨Xaj,(zb 36 2 (by decide)),Xaj,Xaj⟩,⟨(R u86 XcK 86),(R (zp true [14,25,41] [] 0 0 (by decide)) u106 106),(R u86 XcK 86),(R u86 XcK 86)⟩,⟨XnI,(R (zp true [35,41,47] [] 0 0 (by decide)) u106 106),XnI,XnI⟩,⟨(R u86 XcL 86),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u86 XcL 86),(R u86 XcL 86)⟩⟩,⟨⟨(R (R XcM u72 72) u78 78),Xth,(R (R XcM u72 72) u78 78),(R (R XcM u72 72) u78 78)⟩,⟨XcN,(zp true [19,31,37] [] 0 0 (by decide)),XcN,XcN⟩,⟨(R u107 XcO 107),(R (R Xti u64 64) u128 128),(R u107 XcO 107),(R u107 XcO 107)⟩,⟨XcP,(R (R Xtj u64 64) u128 128),XcP,XcP⟩⟩,⟨⟨(R (R u12 XcQ 12) u16 16),(R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87),(R (R u12 XcQ 12) u16 16),(R (R u12 XcQ 12) u16 16)⟩,⟨(R (R (R XcR u16 16) u30 30) u64 64),(R (R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R (R (R XcR u16 16) u30 30) u64 64),(R (R (R XcR u16 16) u30 30) u64 64)⟩,⟨(R XcS u128 128),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R XcS u128 128),(R XcS u128 128)⟩,⟨XcT,(R (R (R Xtk u64 64) u92 92) u128 128),XcT,XcT⟩⟩,⟨⟨(R XcU u87 87),(zp true [35,47] [32] 0 1 (by decide)),(R XcU u87 87),(R XcU u87 87)⟩,⟨XcV,(zp true [25,55,62] [] 0 0 (by decide)),XcV,XcV⟩,⟨XcW,Xtl,XcW,XcW⟩,Xtm⟩⟩,⟨⟨⟨Xak,Xtn,Xak,Xak⟩,⟨(R u29 XcX 29),(zp true [14,31,55] [] 0 0 (by decide)),(R u29 XcX 29),(R u29 XcX 29)⟩,⟨XcY,(R (zp true [38,41,62] [] 0 0 (by decide)) u106 106),XcY,XcY⟩,⟨XcZ,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),XcZ,XcZ⟩⟩,⟨⟨(R u8 Xda 8),Xto,(R u8 Xda 8),(R u8 Xda 8)⟩,⟨Xdb,(R (zp true [19,41,62] [] 0 0 (by decide)) u106 106),Xdb,Xdb⟩,⟨XnJ,(R (R Xtp u16 16) u92 92),XnJ,XnJ⟩,⟨Xdc,(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xdc,Xdc⟩⟩,⟨⟨(R (R Xdd u13 13) u16 16),(R (R (zp true [22,61] [16] 0 0 (by decide)) u23 23) u87 87),(R (R Xdd u13 13) u16 16),(R (R Xdd u13 13) u16 16)⟩,⟨(R u113 XnK 113),(R (R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u113 XnK 113),(R u113 XnK 113)⟩,⟨XnL,(zp false [33,39] [40] 1 0 (by decide)),XnL,XnL⟩,⟨(R Xde u128 128),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),(R Xde u128 128),(R Xde u128 128)⟩⟩,⟨⟨Xdf,(R (zp true [41,55] [32] 0 0 (by decide)) u106 106),Xdf,Xdf⟩,⟨XnM,(zp true [26,37,38] [] 0 0 (by decide)),XnM,XnM⟩,⟨Xdg,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xdg,Xdg⟩,Xtq⟩⟩,⟨⟨⟨(R u12 (R u8 XnN 8) 12),Xtr,(R u12 (R u8 XnN 8) 12),(R u12 (R u8 XnN 8) 12)⟩,⟨XnO,(R (zp true [14,41,61] [] 0 0 (by decide)) u106 106),XnO,XnO⟩,⟨(R u45 XnP 45),(zp true [59,61,62] [] 0 0 (by decide)),(R u45 XnP 45),(R u45 XnP 45)⟩,⟨Xdh,(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xdh,Xdh⟩⟩,⟨⟨Xdi,(R (zp true [14,41] [32] 0 1 (by decide)) u106 106),Xdi,Xdi⟩,⟨(R (R u29 (R XnQ u13 13) 29) u30 30),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u23 23) u87 87),(R (R u29 (R XnQ u13 13) 29) u30 30),(R (R u29 (R XnQ u13 13) 29) u30 30)⟩,⟨Xdj,(zp false [17,53] [40] 1 0 (by decide)),Xdj,Xdj⟩,⟨Xdk,(R (R (zp false [18,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xdk,Xdk⟩⟩,⟨⟨(R (R (R Xdl u72 72) u76 76) u78 78),(zp true [25,55] [32] 0 1 (by decide)),(R (R (R Xdl u72 72) u76 76) u78 78),(R (R (R Xdl u72 72) u76 76) u78 78)⟩,⟨Xdm,(zp true [25,26,59] [] 0 0 (by decide)),Xdm,Xdm⟩,⟨Xdn,(zp false [54,57] [40] 1 0 (by decide)),Xdn,Xdn⟩,⟨(R Xdo u128 128),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xdo u128 128),(R Xdo u128 128)⟩⟩,⟨⟨Xdp,(zp true [55,62] [32] 0 1 (by decide)),Xdp,Xdp⟩,⟨Xdq,(zp true [31,35,61] [] 0 0 (by decide)),Xdq,Xdq⟩,⟨XnR,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),XnR,XnR⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨XnS,(zb 33 1 (by decide)),XnS,XnS⟩,⟨(R u86 Xdr 86),(R (R (zp true [14,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xdr 86),(R u86 Xdr 86)⟩,⟨XnT,(zp true [31,55,61] [] 0 0 (by decide)),XnT,XnT⟩,⟨Xds,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Xds,Xds⟩⟩,⟨⟨Xal,Xts,Xal,Xal⟩,⟨(R Xdt u92 92),(zp true [19,25,31] [] 0 0 (by decide)),(R Xdt u92 92),(R Xdt u92 92)⟩,⟨(R u43 Xdu 43),(R (R (zp false [5,63] [40] 0 0 (by decide)) u64 64) u128 128),(R u43 Xdu 43),(R u43 Xdu 43)⟩,⟨(R Xdv u128 128),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R Xdv u128 128),(R Xdv u128 128)⟩⟩,⟨⟨(R u43 (R u12 Xdw 12) 43),(zp true [19,59] [32] 0 1 (by decide)),(R u43 (R u12 Xdw 12) 43),(R u43 (R u12 Xdw 12) 43)⟩,⟨Xdx,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u23 23) u87 87),Xdx,Xdx⟩,⟨(R u109 Xdy 109),(zp false [24,33] [40] 1 0 (by decide)),(R u109 Xdy 109),(R u109 Xdy 109)⟩,⟨(R (R Xdz u92 92) u128 128),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xdz u92 92) u128 128),(R (R Xdz u92 92) u128 128)⟩⟩,⟨⟨XnU,(zp true [31,38] [16] 1 0 (by decide)),XnU,XnU⟩,⟨XdA,(zp true [25,38,59] [] 0 0 (by decide)),XdA,XdA⟩,⟨XnV,(R (R Xtt u16 16) u92 92),XnV,XnV⟩,Xtu⟩⟩,⟨⟨⟨Xam,Xtv,Xam,Xam⟩,⟨XdB,(zp true [14,25,61] [] 0 0 (by decide)),XdB,XdB⟩,⟨(R u8 XdC 8),(R (zp true [35,41,62] [] 0 0 (by decide)) u106 106),(R u8 XdC 8),(R u8 XdC 8)⟩,⟨(R u86 XnW 86),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u86 XnW 86),(R u86 XnW 86)⟩⟩,⟨⟨(R u8 XdD 8),(zb 59 5 (by decide)),(R u8 XdD 8),(R u8 XdD 8)⟩,⟨(R XdE u92 92),(zp true [19,31,59] [] 0 0 (by decide)),(R XdE u92 92),(R XdE u92 92)⟩,⟨XnX,(zp false [9,23] [40] 1 0 (by decide)),XnX,XnX⟩,⟨XdF,Xtw,XdF,XdF⟩⟩,⟨⟨(R (R u12 XdG 12) u16 16),(R (R (R (zp true [22,41] [32] 0 0 (by decide)) u23 23) u87 87) u106 106),(R (R u12 XdG 12) u16 16),(R (R u12 XdG 12) u16 16)⟩,⟨XdH,(R (R Xtx u23 23) u87 87),XdH,XdH⟩,⟨XnY,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),XnY,XnY⟩,⟨(R XdI u64 64),(R (R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R XdI u64 64),(R XdI u64 64)⟩⟩,⟨⟨XdJ,(zp true [35,61] [32] 0 1 (by decide)),XdJ,XdJ⟩,⟨XnZ,(zp true [26,31,37] [] 0 0 (by decide)),XnZ,XnZ⟩,⟨Xoa,Xty,Xoa,Xoa⟩,Xtz⟩⟩,⟨⟨⟨Xan,XtA,Xan,Xan⟩,⟨XdK,(R (zp true [14,35,41] [] 0 0 (by decide)) u106 106),XdK,XdK⟩,⟨Xob,(R (zp true [41,47,61] [] 0 0 (by decide)) u106 106),Xob,Xob⟩,⟨XdL,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),XdL,XdL⟩⟩,⟨⟨(R u8 XdM 8),(zp true [14] [16,32] 0 1 (by decide)),(R u8 XdM 8),(R u8 XdM 8)⟩,⟨XdN,(zp true [19,55,59] [] 0 0 (by decide)),XdN,XdN⟩,⟨(R u45 (R XdO u13 13) 45),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R u45 (R XdO u13 13) 45),(R u45 (R XdO u13 13) 45)⟩,⟨(R Xoc u106 106),(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xoc u106 106),(R Xoc u106 106)⟩⟩,⟨⟨Xod,(R (R (zp true [22,62] [16] 0 0 (by decide)) u23 23) u87 87),Xod,Xod⟩,⟨XdP,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),XdP,XdP⟩,⟨Xoe,(zp false [39,51] [40] 1 0 (by decide)),Xoe,Xoe⟩,⟨(R XdQ u128 128),(R (R (R XtB u30 30) u64 64) u128 128),(R XdQ u128 128),(R XdQ u128 128)⟩⟩,⟨⟨XdR,(R (zp true [41,61] [32] 0 1 (by decide)) u106 106),XdR,XdR⟩,⟨XdS,(zp true [26,38,61] [] 0 0 (by decide)),XdS,XdS⟩,⟨Xof,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Xof,Xof⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨(R u12 Xog 12),XtC,(R u12 Xog 12),(R u12 Xog 12)⟩,⟨(R Xoh u30 30),(zp true [14,55,61] [] 0 0 (by decide)),(R Xoh u30 30),(R Xoh u30 30)⟩,⟨(R u109 XdT 109),(zp false [3,9] [40] 1 0 (by decide)),(R u109 XdT 109),(R u109 XdT 109)⟩,⟨XdU,(R (R (R XtD u16 16) u64 64) u128 128),XdU,XdU⟩⟩,⟨⟨(R u14 Xoi 14),(zp true [14,61] [16] 1 0 (by decide)),(R u14 Xoi 14),(R u14 Xoi 14)⟩,⟨(R u86 XdV 86),(R (R XtE u23 23) u87 87),(R u86 XdV 86),(R u86 XdV 86)⟩,⟨(R u45 (R u14 Xoj 14) 45),(zp false [18,24] [40] 1 0 (by decide)),(R u45 (R u14 Xoj 14) 45),(R u45 (R u14 Xoj 14) 45)⟩,⟨XdW,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),XdW,XdW⟩⟩,⟨⟨(R u49 Xok 49),(zp true [26,31] [32] 0 1 (by decide)),(R u49 Xok 49),(R u49 Xok 49)⟩,⟨Xol,(zp true [25,31,37] [] 0 0 (by decide)),Xol,Xol⟩,⟨Xom,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xom,Xom⟩,(zb 0 0 (by decide))⟩,⟨⟨(R XdX u92 92),(zp true [59,62] [32] 0 1 (by decide)),(R XdX u92 92),(R XdX u92 92)⟩,⟨Xon,(zp true [31,37,59] [] 0 0 (by decide)),Xon,Xon⟩,⟨XdY,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),XdY,XdY⟩,XtF⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xao,XtG,Xao,Xao⟩,⟨Xoo,(zp true [14,19,35] [] 0 0 (by decide)),Xoo,Xoo⟩,⟨XdZ,(zp true [31,38,59] [] 0 0 (by decide)),XdZ,XdZ⟩,⟨Xea,(R (R XtH u64 64) u128 128),Xea,Xea⟩⟩,⟨⟨(R Xap u72 72),XtI,(R Xap u72 72),(R Xap u72 72)⟩,⟨Xeb,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u87 87),Xeb,Xeb⟩,⟨Xec,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),Xec,Xec⟩,⟨(R Xed u64 64),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R Xed u64 64),(R Xed u64 64)⟩⟩,⟨⟨(R u14 Xop 14),(R (R (zp true [19,22] [32] 0 0 (by decide)) u23 23) u87 87),(R u14 Xop 14),(R u14 Xop 14)⟩,⟨(R u29 Xee 29),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),(R u29 Xee 29),(R u29 Xee 29)⟩,⟨(R u45 (R u14 Xoq 14) 45),(zp false [18,54] [40] 1 0 (by decide)),(R u45 (R u14 Xoq 14) 45),(R u45 (R u14 Xoq 14) 45)⟩,⟨Xef,(R (R (R XtJ u30 30) u64 64) u128 128),Xef,Xef⟩⟩,⟨⟨(R u113 Xor 113),(zp true [26,47] [16] 0 0 (by decide)),(R u113 Xor 113),(R u113 Xor 113)⟩,⟨Xeg,(zp true [25,31,61] [] 0 0 (by decide)),Xeg,Xeg⟩,⟨Xeh,(zp false [3,6,23] [] 0 0 (by decide)),Xeh,Xeh⟩,XtK⟩⟩,⟨⟨⟨Xos,XtL,Xos,Xos⟩,⟨(R u86 Xei 86),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xei 86),(R u86 Xei 86)⟩,⟨Xot,XtM,Xot,Xot⟩,⟨(R Xou u22 22),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xou u22 22),(R Xou u22 22)⟩⟩,⟨⟨Xej,Xnn,Xej,Xej⟩,⟨Xek,(zp true [19,26,35] [] 0 0 (by decide)),Xek,Xek⟩,⟨Xel,(zp false [6,18] [40] 1 0 (by decide)),Xel,Xel⟩,⟨Xem,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xem,Xem⟩⟩,⟨⟨Xen,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),Xen,Xen⟩,⟨(R Xeo u93 93),(R (R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R Xeo u93 93),(R Xeo u93 93)⟩,⟨(R Xep u16 16),(R (R (zp false [24,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Xep u16 16),(R Xep u16 16)⟩,⟨(R u45 (R u29 Xeq 29) 45),(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),(R u45 (R u29 Xeq 29) 45),(R u45 (R u29 Xeq 29) 45)⟩⟩,⟨⟨(R Xer u23 23),(zp true [31,59] [16] 1 0 (by decide)),(R Xer u23 23),(R Xer u23 23)⟩,⟨Xes,(R (zp true [25,41,62] [] 0 0 (by decide)) u106 106),Xes,Xes⟩,⟨Xet,(R (R (R XtN u16 16) u64 64) u128 128),Xet,Xet⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨Xaq,XtO,Xaq,Xaq⟩,⟨(R (R Xeu u22 22) u23 23),(zp true [14,26,59] [] 0 0 (by decide)),(R (R Xeu u22 22) u23 23),(R (R Xeu u22 22) u23 23)⟩,⟨Xov,XtP,Xov,Xov⟩,⟨Xow,(zp false [9,17,39] [] 0 0 (by decide)),Xow,Xow⟩⟩,⟨⟨(R (R Xev u72 72) u87 87),XtQ,(R (R Xev u72 72) u87 87),(R (R Xev u72 72) u87 87)⟩,⟨Xew,(R (zp true [19,37,41] [] 0 0 (by decide)) u106 106),Xew,Xew⟩,⟨Xox,(zp false [9,51] [40] 1 0 (by decide)),Xox,Xox⟩,⟨Xoy,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xoy,Xoy⟩⟩,⟨⟨(R (R u14 (R Xoz u13 13) 14) u16 16),(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R (R u14 (R Xoz u13 13) 14) u16 16),(R (R u14 (R Xoz u13 13) 14) u16 16)⟩,⟨(R (R Xex u92 92) u128 128),(R (R XtR u23 23) u87 87),(R (R Xex u92 92) u128 128),(R (R Xex u92 92) u128 128)⟩,⟨XoA,(R (R (R XtS u30 30) u64 64) u128 128),XoA,XoA⟩,⟨XoB,(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),XoB,XoB⟩⟩,⟨⟨Xey,(zp true [37,55] [32] 0 1 (by decide)),Xey,Xey⟩,⟨Xez,(zp true [26,31,61] [] 0 0 (by decide)),Xez,Xez⟩,⟨XeA,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),XeA,XeA⟩,XtT⟩⟩,⟨⟨⟨XoC,XtU,XoC,XoC⟩,⟨XeB,(zp true [14,37,59] [] 0 0 (by decide)),XeB,XeB⟩,⟨XeC,(R (zp true [41,59,61] [] 0 0 (by decide)) u106 106),XeC,XeC⟩,⟨(R XeD u87 87),(R (R (R XtV u30 30) u64 64) u128 128),(R XeD u87 87),(R XeD u87 87)⟩⟩,⟨⟨(R (R u8 XoD 8) u16 16),(zp true [14,25] [32] 0 1 (by decide)),(R (R u8 XoD 8) u16 16),(R (R u8 XoD 8) u16 16)⟩,⟨XoE,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u23 23) u87 87),XoE,XoE⟩,⟨XeE,(zp false [17,18] [40] 1 0 (by decide)),XeE,XeE⟩,⟨XoF,XtW,XoF,XoF⟩⟩,⟨⟨XoG,(zp true [25,37] [32] 0 1 (by decide)),XoG,XoG⟩,⟨XoH,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),XoH,XoH⟩,⟨XoI,(zp false [51,53] [40] 1 0 (by decide)),XoI,XoI⟩,⟨(R XeF u64 64),(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R XeF u64 64),(R XeF u64 64)⟩⟩,⟨⟨XeG,(zp true [47,61] [16] 0 0 (by decide)),XeG,XeG⟩,⟨XoJ,(zp true [26,47,59] [] 0 0 (by decide)),XoJ,XoJ⟩,⟨XeH,(zp false [5,9,39] [] 0 0 (by decide)),XeH,XeH⟩,XtX⟩⟩⟩,⟨⟨⟨⟨Xar,XtY,Xar,Xar⟩,⟨(R u86 XoK 86),(zp true [14,19,61] [] 0 0 (by decide)),(R u86 XoK 86),(R u86 XoK 86)⟩,⟨XeI,(R (zp true [31,41,59] [] 0 0 (by decide)) u106 106),XeI,XeI⟩,⟨XeJ,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),XeJ,XeJ⟩⟩,⟨⟨Xas,XtZ,Xas,Xas⟩,⟨XeK,(R (R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),XeK,XeK⟩,⟨XoL,(zp false [5,9] [40] 1 0 (by decide)),XoL,XoL⟩,⟨XeL,(R (R (R Xua u16 16) u64 64) u128 128),XeL,XeL⟩⟩,⟨⟨(R (R XoM u76 76) u106 106),(zp true [19,26] [32] 0 1 (by decide)),(R (R XoM u76 76) u106 106),(R (R XoM u76 76) u106 106)⟩,⟨XeM,(R (R Xub u23 23) u87 87),XeM,XeM⟩,⟨XeN,(zp false [23,24] [40] 1 0 (by decide)),XeN,XeN⟩,⟨XoN,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92),XoN,XoN⟩⟩,⟨⟨(R XoO u22 22),(zp true [26,61] [16] 1 0 (by decide)),(R XoO u22 22),(R XoO u22 22)⟩,⟨XeO,(zp true [25,35,55] [] 0 0 (by decide)),XeO,XeO⟩,⟨XeP,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),XeP,XeP⟩,XoP⟩⟩,⟨⟨⟨Xat,Xuc,Xat,Xat⟩,⟨(R u86 XoQ 86),(zp true [14,25,35] [] 0 0 (by decide)),(R u86 XoQ 86),(R u86 XoQ 86)⟩,⟨XoR,(R (zp true [35,38,41] [] 0 0 (by decide)) u106 106),XoR,XoR⟩,⟨(R u86 XeQ 86),(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u86 XeQ 86),(R u86 XeQ 86)⟩⟩,⟨⟨(R u14 (R u8 XoS 8) 14),XeR,(R u14 (R u8 XoS 8) 14),(R u14 (R u8 XoS 8) 14)⟩,⟨XeS,(zp true [19,26,61] [] 0 0 (by decide)),XeS,XeS⟩,⟨XeT,(zp false [6,30] [40] 1 0 (by decide)),XeT,XeT⟩,⟨XeU,Xud,XeU,XeU⟩⟩,⟨⟨(R u12 XeV 12),(R (R (zp true [22,35] [16] 1 0 (by decide)) u23 23) u87 87),(R u12 XeV 12),(R u12 XeV 12)⟩,⟨XeW,(R (R Xue u23 23) u87 87),XeW,XeW⟩,⟨XeX,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),XeX,XeX⟩,⟨XeY,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92),XeY,XeY⟩⟩,⟨⟨XeZ,(zp true [35,37] [32] 0 1 (by decide)),XeZ,XeZ⟩,⟨Xfa,(zp true [25,47,62] [] 0 0 (by decide)),Xfa,Xfa⟩,⟨Xfb,(R (R Xuf u64 64) u128 128),Xfb,Xfb⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Xau,Xug,Xau,Xau⟩,⟨Xfc,(zp true [14,31,37] [] 0 0 (by decide)),Xfc,Xfc⟩,⟨(R u8 Xfd 8),(zp true [37,59,61] [] 0 0 (by decide)),(R u8 Xfd 8),(R u8 Xfd 8)⟩,⟨XoT,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),XoT,XoT⟩⟩,⟨⟨(R u8 Xfe 8),Xuh,(R u8 Xfe 8),(R u8 Xfe 8)⟩,⟨(R u12 Xff 12),(R (zp true [19,41,47] [] 0 0 (by decide)) u106 106),(R u12 Xff 12),(R u12 Xff 12)⟩,⟨Xfg,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),Xfg,Xfg⟩,⟨Xfh,(R (R (R Xui u64 64) u92 92) u128 128),Xfh,Xfh⟩⟩,⟨⟨Xfi,(R (R (zp true [22,59] [16] 0 0 (by decide)) u23 23) u87 87),Xfi,Xfi⟩,⟨(R u49 XoU 49),(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u49 XoU 49),(R u49 XoU 49)⟩,⟨Xfj,(zp false [30,57] [40] 1 0 (by decide)),Xfj,Xfj⟩,⟨XoV,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),XoV,XoV⟩⟩,⟨⟨Xfk,(zp true [38,47] [32] 0 1 (by decide)),Xfk,Xfk⟩,⟨XoW,(zp true [26,35,47] [] 0 0 (by decide)),XoW,XoW⟩,⟨Xfl,Xuj,Xfl,Xfl⟩,Xuk⟩⟩,⟨⟨⟨Xav,Xul,Xav,Xav⟩,⟨XoX,(R (zp true [14,41,47] [] 0 0 (by decide)) u106 106),XoX,XoX⟩,⟨(R Xfm u72 72),(zp true [47,59,61] [] 0 0 (by decide)),(R Xfm u72 72),(R Xfm u72 72)⟩,⟨Xfn,(R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xfn,Xfn⟩⟩,⟨⟨Xfo,(zp true [14,35] [32] 0 1 (by decide)),Xfo,Xfo⟩,⟨(R u29 XoY 29),(R (R (zp true [22,25,38] [] 0 0 (by decide)) u23 23) u87 87),(R u29 XoY 29),(R u29 XoY 29)⟩,⟨Xfp,(zp false [17,30] [40] 1 0 (by decide)),Xfp,Xfp⟩,⟨Xfq,(R (R (R Xum u64 64) u92 92) u128 128),Xfq,Xfq⟩⟩,⟨⟨Xfr,(zp true [25,47] [32] 0 0 (by decide)),Xfr,Xfr⟩,⟨(R Xfs u106 106),(zp true [25,26,38] [] 0 0 (by decide)),(R Xfs u106 106),(R Xfs u106 106)⟩,⟨XoZ,(zp false [53,54] [40] 1 0 (by decide)),XoZ,XoZ⟩,⟨Xpa,(zp false [39,53,54] [] 0 0 (by decide)),Xpa,Xpa⟩⟩,⟨⟨Xft,(zp true [47,62] [32] 0 1 (by decide)),Xft,Xft⟩,⟨Xpb,(R (zp true [31,35,41] [] 0 0 (by decide)) u106 106),Xpb,Xpb⟩,⟨Xfu,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Xfu,Xfu⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xaw,Xun,Xaw,Xaw⟩,⟨(R u86 Xfv 86),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xfv 86),(R u86 Xfv 86)⟩,⟨Xpc,(zp true [31,47,59] [] 0 0 (by decide)),Xpc,Xpc⟩,⟨Xpd,(R (R (zp false [6,9,63] [] 0 0 (by decide)) u64 64) u128 128),Xpd,Xpd⟩⟩,⟨⟨Xax,Xuo,Xax,Xax⟩,⟨(R Xfw u92 92),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R Xfw u92 92),(R Xfw u92 92)⟩,⟨Xfx,(zp false [5,39] [40] 0 0 (by decide)),Xfx,Xfx⟩,⟨Xfy,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),Xfy,Xfy⟩⟩,⟨⟨(R u43 (R u12 Xpe 12) 43),(R (zp true [19,41] [32] 0 1 (by decide)) u106 106),(R u43 (R u12 Xpe 12) 43),(R u43 (R u12 Xpe 12) 43)⟩,⟨Xfz,(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),Xfz,Xfz⟩,⟨(R u45 XfA 45),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u45 XfA 45),(R u45 XfA 45)⟩,⟨(R (R XfB u92 92) u128 128),(R (R (R Xup u30 30) u64 64) u128 128),(R (R XfB u92 92) u128 128),(R (R XfB u92 92) u128 128)⟩⟩,⟨⟨(R Xpf u22 22),(zp true [31,35] [32] 0 1 (by decide)),(R Xpf u22 22),(R Xpf u22 22)⟩,⟨XfC,(zp true [25,37,59] [] 0 0 (by decide)),XfC,XfC⟩,⟨XfD,(R Xuq u16 16),XfD,XfD⟩,Xur⟩⟩,⟨⟨⟨Xpg,(zb 36 4 (by decide)),Xpg,Xpg⟩,⟨(R u86 XfE 86),(zp true [14,25,47] [] 0 0 (by decide)),(R u86 XfE 86),(R u86 XfE 86)⟩,⟨XfF,(R (zp true [35,41,55] [] 0 0 (by decide)) u106 106),XfF,XfF⟩,⟨XfG,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),XfG,XfG⟩⟩,⟨⟨XfH,Xus,XfH,XfH⟩,⟨XfI,(R (zp true [19,31,41] [] 0 0 (by decide)) u106 106),XfI,XfI⟩,⟨Xph,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Xph,Xph⟩,⟨Xpi,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),Xpi,Xpi⟩⟩,⟨⟨(R (R u12 XfJ 12) u16 16),(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),(R (R u12 XfJ 12) u16 16),(R (R u12 XfJ 12) u16 16)⟩,⟨(R (R XfK u16 16) u64 64),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R XfK u16 16) u64 64),(R (R XfK u16 16) u64 64)⟩,⟨(R XfL u128 128),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R XfL u128 128),(R XfL u128 128)⟩,⟨(R XfM u93 93),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R XfM u93 93),(R XfM u93 93)⟩⟩,⟨⟨(R XfN u87 87),(zp true [35,55] [16] 1 0 (by decide)),(R XfN u87 87),(R XfN u87 87)⟩,⟨XfO,(zp true [25,59,61] [] 0 0 (by decide)),XfO,XfO⟩,⟨Xpj,(R (R Xut u64 64) u128 128),Xpj,Xpj⟩,Xuu⟩⟩,⟨⟨⟨Xpk,Xuv,Xpk,Xpk⟩,⟨(R u29 Xpl 29),(zp true [14,31,59] [] 0 0 (by decide)),(R u29 Xpl 29),(R u29 Xpl 29)⟩,⟨XfP,(zp true [38,55,61] [] 0 0 (by decide)),XfP,XfP⟩,⟨Xpm,(zp false [9,24,57] [] 0 0 (by decide)),Xpm,Xpm⟩⟩,⟨⟨(R u8 XfQ 8),Xuw,(R u8 XfQ 8),(R u8 XfQ 8)⟩,⟨(R u12 XfR 12),(zp true [19,47,55] [] 0 0 (by decide)),(R u12 XfR 12),(R u12 XfR 12)⟩,⟨Xpn,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Xpn,Xpn⟩,⟨XfS,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),XfS,XfS⟩⟩,⟨⟨(R XfT u16 16),(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),(R XfT u16 16),(R XfT u16 16)⟩,⟨(R u113 Xpo 113),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u23 23) u87 87),(R u113 Xpo 113),(R u113 Xpo 113)⟩,⟨Xpp,(zp false [33,51] [40] 1 0 (by decide)),Xpp,Xpp⟩,⟨(R XfU u128 128),(R (R (R Xux u30 30) u64 64) u128 128),(R XfU u128 128),(R XfU u128 128)⟩⟩,⟨⟨XfV,(R (zp true [41,55] [32] 0 1 (by decide)) u106 106),XfV,XfV⟩,⟨Xpq,(zp true [26,37,47] [] 0 0 (by decide)),Xpq,Xpq⟩,⟨XfW,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),XfW,XfW⟩,Xuy⟩⟩,⟨⟨⟨(R u12 (R u8 Xay 8) 12),Xuz,(R u12 (R u8 Xay 8) 12),(R u12 (R u8 Xay 8) 12)⟩,⟨Xpr,(R (zp true [14,41,62] [] 0 0 (by decide)) u106 106),Xpr,Xpr⟩,⟨(R u45 Xps 45),(zp false [3,5] [40] 0 0 (by decide)),(R u45 Xps 45),(R u45 Xps 45)⟩,⟨XfX,(R (R XuA u64 64) u128 128),XfX,XfX⟩⟩,⟨⟨Xpt,(zp true [14,47] [32] 0 1 (by decide)),Xpt,Xpt⟩,⟨(R u29 (R Xpu u13 13) 29),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u23 23) u87 87),(R u29 (R Xpu u13 13) 29),(R u29 (R Xpu u13 13) 29)⟩,⟨Xpv,(zp false [17,54] [40] 1 0 (by decide)),Xpv,Xpv⟩,⟨XfY,(R (R (zp false [18,33,63] [] 0 0 (by decide)) u64 64) u128 128),XfY,XfY⟩⟩,⟨⟨(R (R XfZ u76 76) u78 78),(zp true [25,59] [16] 1 0 (by decide)),(R (R XfZ u76 76) u78 78),(R (R XfZ u76 76) u78 78)⟩,⟨Xga,(zp true [25,26,61] [] 0 0 (by decide)),Xga,Xga⟩,⟨Xgb,(R (R XuB u64 64) u128 128),Xgb,Xgb⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Xgc,(zp true [59,61] [16] 0 0 (by decide)),Xgc,Xgc⟩,⟨Xpw,(zp true [31,35,62] [] 0 0 (by decide)),Xpw,Xpw⟩,⟨Xgd,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),Xgd,Xgd⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xaz,XuC,Xaz,Xaz⟩,⟨(R u86 Xge 86),(R (R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u86 Xge 86),(R u86 Xge 86)⟩,⟨Xgf,(zp true [31,55,62] [] 0 0 (by decide)),Xgf,Xgf⟩,⟨Xgg,(R (R (R XuD u16 16) u64 64) u128 128),Xgg,Xgg⟩⟩,⟨⟨Xpx,XuE,Xpx,Xpx⟩,⟨Xpy,(R (zp true [19,25,41] [] 0 0 (by decide)) u106 106),Xpy,Xpy⟩,⟨Xgh,(R (R (zp false [5,63] [46] 0 0 (by decide)) u64 64) u128 128),Xgh,Xgh⟩,⟨(R Xgi u128 128),(R (R (R XuF u16 16) u64 64) u128 128),(R Xgi u128 128),(R Xgi u128 128)⟩⟩,⟨⟨Xgj,(zp true [19,61] [32] 0 1 (by decide)),Xgj,Xgj⟩,⟨Xgk,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u87 87),Xgk,Xgk⟩,⟨(R u109 Xgl 109),(zp false [24,51] [40] 1 0 (by decide)),(R u109 Xgl 109),(R u109 Xgl 109)⟩,⟨Xgm,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),Xgm,Xgm⟩⟩,⟨⟨(R u86 Xgn 86),(R (zp true [31,41] [16] 1 0 (by decide)) u106 106),(R u86 Xgn 86),(R u86 Xgn 86)⟩,⟨Xgo,(R (zp true [25,41,47] [] 0 0 (by decide)) u106 106),Xgo,Xgo⟩,⟨Xgp,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xgp,Xgp⟩,XuG⟩⟩,⟨⟨⟨XaA,(zb 37 2 (by decide)),XaA,XaA⟩,⟨(R u8 Xgq 8),(zp true [14,25,62] [] 0 0 (by decide)),(R u8 Xgq 8),(R u8 Xgq 8)⟩,⟨(R u8 Xgr 8),(zp true [35,47,61] [] 0 0 (by decide)),(R u8 Xgr 8),(R u8 Xgr 8)⟩,⟨(R u86 Xgs 86),(R (R (R XuH u16 16) u64 64) u128 128),(R u86 Xgs 86),(R u86 Xgs 86)⟩⟩,⟨⟨Xpz,Xgt,Xpz,Xpz⟩,⟨(R Xgu u92 92),(zp true [19,31,61] [] 0 0 (by decide)),(R Xgu u92 92),(R Xgu u92 92)⟩,⟨(R u43 (R u12 Xgv 12) 43),(zp false [9,24] [40] 1 0 (by decide)),(R u43 (R u12 Xgv 12) 43),(R u43 (R u12 Xgv 12) 43)⟩,⟨Xgw,(R (R XuI u64 64) u128 128),Xgw,Xgw⟩⟩,⟨⟨Xgx,(R (R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87) u106 106),Xgx,Xgx⟩,⟨Xgy,(R (R XuJ u23 23) u87 87),Xgy,Xgy⟩,⟨XpA,(R (zp false [29,54] [40] 1 0 (by decide)) u30 30),XpA,XpA⟩,⟨(R (R XpB u30 30) u64 64),(R (R (R XuK u64 64) u92 92) u128 128),(R (R XpB u30 30) u64 64),(R (R XpB u30 30) u64 64)⟩⟩,⟨⟨Xgz,(zp true [35,62] [32] 0 1 (by decide)),Xgz,Xgz⟩,⟨XgA,(zp true [26,31,38] [] 0 0 (by decide)),XgA,XgA⟩,⟨XpC,(R (R XuL u64 64) u128 128),XpC,XpC⟩,XuM⟩⟩,⟨⟨⟨XaB,XuN,XaB,XaB⟩,⟨(R XpD u93 93),(zp true [14,35,47] [] 0 0 (by decide)),(R XpD u93 93),(R XpD u93 93)⟩,⟨XgB,(R (zp true [41,47,62] [] 0 0 (by decide)) u106 106),XgB,XgB⟩,⟨XgC,(R XuO u92 92),XgC,XgC⟩⟩,⟨⟨(R u8 XgD 8),(zp true [59] [16,32] 0 1 (by decide)),(R u8 XgD 8),(R u8 XgD 8)⟩,⟨(R u12 XgE 12),(zp true [19,55,61] [] 0 0 (by decide)),(R u12 XgE 12),(R u12 XgE 12)⟩,⟨XgF,(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),XgF,XgF⟩,⟨(R XgG u106 106),(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R XgG u106 106),(R XgG u106 106)⟩⟩,⟨⟨XpE,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),XpE,XpE⟩,⟨XgH,(R (R XuP u23 23) u87 87),XgH,XgH⟩,⟨XpF,(zp false [39,54] [40] 1 0 (by decide)),XpF,XpF⟩,⟨XpG,(R (R (R XuQ u30 30) u64 64) u128 128),XpG,XpG⟩⟩,⟨⟨XgI,(R (zp true [41,62] [16] 1 0 (by decide)) u106 106),XgI,XgI⟩,⟨XgJ,(R (zp true [26,41,47] [] 0 0 (by decide)) u106 106),XgJ,XgJ⟩,⟨XpH,(zp false [5,6,39] [] 0 0 (by decide)),XpH,XpH⟩,XuR⟩⟩,⟨⟨⟨XpI,XuS,XpI,XpI⟩,⟨XpJ,(zp true [14,59,61] [] 0 0 (by decide)),XpJ,XpJ⟩,⟨(R u109 XgK 109),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u109 XgK 109),(R u109 XgK 109)⟩,⟨(R XpK u64 64),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),(R XpK u64 64),(R XpK u64 64)⟩⟩,⟨⟨(R u14 (R u12 XpL 12) 14),(zp true [14,61] [32] 0 1 (by decide)),(R u14 (R u12 XpL 12) 14),(R u14 (R u12 XpL 12) 14)⟩,⟨(R u86 XgL 86),(R (R XuT u23 23) u87 87),(R u86 XgL 86),(R u86 XgL 86)⟩,⟨XpM,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),XpM,XpM⟩,⟨XgM,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),XgM,XgM⟩⟩,⟨⟨(R u49 XpN 49),(zp true [26,35] [32] 0 1 (by decide)),(R u49 XpN 49),(R u49 XpN 49)⟩,⟨XpO,(zp true [25,31,38] [] 0 0 (by decide)),XpO,XpO⟩,⟨XgN,(zp false [3,5,23] [] 0 0 (by decide)),XgN,XgN⟩,Xgt⟩,⟨⟨XpP,(zp true [61,62] [32] 0 1 (by decide)),XpP,XpP⟩,⟨XgO,(zp true [31,37,61] [] 0 0 (by decide)),XgO,XgO⟩,⟨XpQ,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),XpQ,XpQ⟩,XuU⟩⟩⟩⟩,⟨⟨⟨⟨⟨XpR,(zb 28 5 (by decide)),XpR,XpR⟩,⟨(R (R XgP u22 22) u23 23),(zp true [14,19,37] [] 0 0 (by decide)),(R (R XgP u22 22) u23 23),(R (R XgP u22 22) u23 23)⟩,⟨XgQ,(zp true [31,38,61] [] 0 0 (by decide)),XgQ,XgQ⟩,⟨XgR,(zp false [5,33,53] [] 0 0 (by decide)),XgR,XgR⟩⟩,⟨⟨(R XaC u76 76),XuV,(R XaC u76 76),(R XaC u76 76)⟩,⟨XgS,(R (R XuW u23 23) u87 87),XgS,XgS⟩,⟨XgT,(zp false [3,39] [40] 1 0 (by decide)),XgT,XgT⟩,⟨XgU,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),XgU,XgU⟩⟩,⟨⟨(R (R XpS u76 76) u78 78),(R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R XpS u76 76) u78 78),(R (R XpS u76 76) u78 78)⟩,⟨(R u29 XgV 29),(R (R XuX u23 23) u87 87),(R u29 XgV 29),(R u29 XgV 29)⟩,⟨(R u45 (R u14 XpT 14) 45),(zp false [18,57] [40] 1 0 (by decide)),(R u45 (R u14 XpT 14) 45),(R u45 (R u14 XpT 14) 45)⟩,⟨XgW,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),XgW,XgW⟩⟩,⟨⟨(R u113 XpU 113),(zp true [26,47] [32] 0 0 (by decide)),(R u113 XpU 113),(R u113 XpU 113)⟩,⟨XgX,(zp true [25,31,62] [] 0 0 (by decide)),XgX,XgX⟩,⟨XgY,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),XgY,XgY⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨(R u65 XaD 65),XuY,(R u65 XaD 65),(R u65 XaD 65)⟩,⟨(R u86 XgZ 86),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R u86 XgZ 86),(R u86 XgZ 86)⟩,⟨Xha,(zp true [35,37,47] [] 0 0 (by decide)),Xha,Xha⟩,⟨XpV,(R (R (R XuZ u64 64) u92 92) u128 128),XpV,XpV⟩⟩,⟨⟨Xhb,(zb 57 0 (by decide)),Xhb,Xhb⟩,⟨Xhc,(zp true [19,26,37] [] 0 0 (by decide)),Xhc,Xhc⟩,⟨XpW,(zp false [6,24] [40] 1 0 (by decide)),XpW,XpW⟩,⟨XpX,(R (R (R Xva u16 16) u64 64) u128 128),XpX,XpX⟩⟩,⟨⟨Xhd,(R (R (zp true [22,31] [16] 0 0 (by decide)) u23 23) u87 87),Xhd,Xhd⟩,⟨(R (R Xhe u87 87) u93 93),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xhe u87 87) u93 93),(R (R Xhe u87 87) u93 93)⟩,⟨(R (R Xhf u16 16) u64 64),(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),(R (R Xhf u16 16) u64 64),(R (R Xhf u16 16) u64 64)⟩,⟨Xhg,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Xhg,Xhg⟩⟩,⟨⟨(R Xhh u23 23),(zp true [31,59] [32] 0 1 (by decide)),(R Xhh u23 23),(R Xhh u23 23)⟩,⟨Xhi,(zp true [25,47,55] [] 0 0 (by decide)),Xhi,Xhi⟩,⟨XpY,Xvb,XpY,XpY⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨XaE,Xvc,XaE,XaE⟩,⟨(R u86 Xhj 86),(zp true [14,26,61] [] 0 0 (by decide)),(R u86 Xhj 86),(R u86 Xhj 86)⟩,⟨(R u8 Xhk 8),(R (zp true [37,41,59] [] 0 0 (by decide)) u106 106),(R u8 Xhk 8),(R u8 Xhk 8)⟩,⟨XpZ,(zp false [9,17,57] [] 0 0 (by decide)),XpZ,XpZ⟩⟩,⟨⟨(R (R Xhl u72 72) u87 87),Xvd,(R (R Xhl u72 72) u87 87),(R (R Xhl u72 72) u87 87)⟩,⟨(R u12 Xhm 12),(zp true [19,37,47] [] 0 0 (by decide)),(R u12 Xhm 12),(R u12 Xhm 12)⟩,⟨(R u43 (R u12 Xqa 12) 43),(zp false [9,53] [40] 1 0 (by decide)),(R u43 (R u12 Xqa 12) 43),(R u43 (R u12 Xqa 12) 43)⟩,⟨Xqb,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),Xqb,Xqb⟩⟩,⟨⟨(R (R (R u14 (R Xqc u13 13) 14) u16 16) u30 30),(R (R (zp true [22,55] [16] 0 0 (by decide)) u23 23) u87 87),(R (R (R u14 (R Xqc u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Xqc u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Xhn u92 92) u128 128),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xhn u92 92) u128 128),(R (R Xhn u92 92) u128 128)⟩,⟨Xqd,(R (R (R Xve u30 30) u64 64) u128 128),Xqd,Xqd⟩,⟨Xho,(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),Xho,Xho⟩⟩,⟨⟨Xhp,(zp true [37,59] [32] 0 1 (by decide)),Xhp,Xhp⟩,⟨Xhq,Xvf,Xhq,Xhq⟩,⟨Xhr,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Xhr,Xhr⟩,Xvg⟩⟩,⟨⟨⟨XaF,Xvh,XaF,XaF⟩,⟨Xqe,(zp true [14,37,61] [] 0 0 (by decide)),Xqe,Xqe⟩,⟨Xqf,(R (zp true [41,59,62] [] 0 0 (by decide)) u106 106),Xqf,Xqf⟩,⟨(R Xhs u87 87),(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xhs u87 87),(R Xhs u87 87)⟩⟩,⟨⟨Xqg,(zp true [14,26] [16] 1 0 (by decide)),Xqg,Xqg⟩,⟨(R u12 Xht 12),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u23 23) u87 87),(R u12 Xht 12),(R u12 Xht 12)⟩,⟨Xqh,(zp false [17,24] [40] 1 0 (by decide)),Xqh,Xqh⟩,⟨Xhu,(R (R Xvi u64 64) u128 128),Xhu,Xhu⟩⟩,⟨⟨Xhv,(R (zp true [25,41] [16] 1 0 (by decide)) u106 106),Xhv,Xhv⟩,⟨(R Xhw u106 106),(R (R Xvj u23 23) u87 87),(R Xhw u106 106),(R Xhw u106 106)⟩,⟨(R u113 Xhx 113),(zp false [51,54] [40] 1 0 (by decide)),(R u113 Xhx 113),(R u113 Xhx 113)⟩,⟨Xhy,(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xhy,Xhy⟩⟩,⟨⟨Xhz,(zp true [47,61] [16] 1 0 (by decide)),Xhz,Xhz⟩,⟨XhA,(zp true [26,47,62] [] 0 0 (by decide)),XhA,XhA⟩,⟨XhB,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u128 128),XhB,XhB⟩,Xvk⟩⟩⟩,⟨⟨⟨⟨XaG,Xvl,XaG,XaG⟩,⟨(R u86 XhC 86),(zp true [14,19,62] [] 0 0 (by decide)),(R u86 XhC 86),(R u86 XhC 86)⟩,⟨XhD,(R (zp true [31,41,61] [] 0 0 (by decide)) u106 106),XhD,XhD⟩,⟨XhE,(zp false [5,51,53] [] 0 0 (by decide)),XhE,XhE⟩⟩,⟨⟨Xqi,Xvm,Xqi,Xqi⟩,⟨Xqj,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),Xqj,Xqj⟩,⟨Xqk,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Xqk,Xqk⟩,⟨XhF,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),XhF,XhF⟩⟩,⟨⟨(R (R Xql u78 78) u106 106),(zp true [19,31] [32] 0 1 (by decide)),(R (R Xql u78 78) u106 106),(R (R Xql u78 78) u106 106)⟩,⟨(R u29 XhG 29),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),(R u29 XhG 29),(R u29 XhG 29)⟩,⟨(R (R Xqm u78 78) u106 106),(zp false [23,53] [40] 1 0 (by decide)),(R (R Xqm u78 78) u106 106),(R (R Xqm u78 78) u106 106)⟩,⟨(R XhH u64 64),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R XhH u64 64),(R XhH u64 64)⟩⟩,⟨⟨(R XhI u22 22),(zp true [26,61] [32] 0 1 (by decide)),(R XhI u22 22),(R XhI u22 22)⟩,⟨XhJ,(zp true [25,35,59] [] 0 0 (by decide)),XhJ,XhJ⟩,⟨XhK,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),XhK,XhK⟩,XhL⟩⟩,⟨⟨⟨Xqn,(zb 35 4 (by decide)),Xqn,Xqn⟩,⟨(R u86 XhM 86),(zp true [14,25,37] [] 0 0 (by decide)),(R u86 XhM 86),(R u86 XhM 86)⟩,⟨XhN,Xvn,XhN,XhN⟩,⟨Xqo,(zp false [6,51,57] [] 0 0 (by decide)),Xqo,Xqo⟩⟩,⟨⟨(R u86 Xqp 86),Xvo,(R u86 Xqp 86),(R u86 Xqp 86)⟩,⟨XhO,(zp true [19,26,62] [] 0 0 (by decide)),XhO,XhO⟩,⟨Xqq,(zp false [6,54] [40] 1 0 (by decide)),Xqq,Xqq⟩,⟨XhP,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),XhP,XhP⟩⟩,⟨⟨(R u12 Xqr 12),(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),(R u12 Xqr 12),(R u12 Xqr 12)⟩,⟨(R (R XhQ u16 16) u30 30),(R (R Xvp u23 23) u87 87),(R (R XhQ u16 16) u30 30),(R (R XhQ u16 16) u30 30)⟩,⟨(R XhR u128 128),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R XhR u128 128),(R XhR u128 128)⟩,⟨XhS,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),XhS,XhS⟩⟩,⟨⟨XhT,(R (zp true [35,41] [16] 1 0 (by decide)) u106 106),XhT,XhT⟩,⟨XhU,(zp true [25,55,59] [] 0 0 (by decide)),XhU,XhU⟩,⟨XhV,Xvq,XhV,XhV⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨XaH,Xvr,XaH,XaH⟩,⟨(R (R XhW u72 72) u87 87),(zp true [14,31,38] [] 0 0 (by decide)),(R (R XhW u72 72) u87 87),(R (R XhW u72 72) u87 87)⟩,⟨(R u8 XhX 8),(R (zp true [38,41,55] [] 0 0 (by decide)) u106 106),(R u8 XhX 8),(R u8 XhX 8)⟩,⟨(R XhY u23 23),(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),(R XhY u23 23),(R XhY u23 23)⟩⟩,⟨⟨(R u8 XhZ 8),Xvs,(R u8 XhZ 8),(R u8 XhZ 8)⟩,⟨Xia,(R (zp true [19,41,55] [] 0 0 (by decide)) u106 106),Xia,Xia⟩,⟨Xib,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Xib,Xib⟩,⟨Xic,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),Xic,Xic⟩⟩,⟨⟨(R (R Xid u13 13) u16 16),(R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87),(R (R Xid u13 13) u16 16),(R (R Xid u13 13) u16 16)⟩,⟨(R u49 Xqs 49),(R (R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u49 Xqs 49),(R u49 Xqs 49)⟩,⟨Xie,(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),Xie,Xie⟩,⟨Xif,(R (R (R Xvt u30 30) u64 64) u128 128),Xif,Xif⟩⟩,⟨⟨Xig,(R (zp true [41,47] [32] 0 1 (by decide)) u106 106),Xig,Xig⟩,⟨Xih,(zp true [26,35,61] [] 0 0 (by decide)),Xih,Xih⟩,⟨Xii,(zp false [3,33,51] [] 0 0 (by decide)),Xii,Xii⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨XaI,Xvu,XaI,XaI⟩,⟨Xqt,(R (zp true [14,41,55] [] 0 0 (by decide)) u106 106),Xqt,Xqt⟩,⟨(R Xij u72 72),(zp true [47,61,62] [] 0 0 (by decide)),(R Xij u72 72),(R Xij u72 72)⟩,⟨Xik,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xik,Xik⟩⟩,⟨⟨Xil,(zp true [14,37] [32] 0 1 (by decide)),Xil,Xil⟩,⟨(R (R u29 (R Xim u13 13) 29) u30 30),(R (R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R (R u29 (R Xim u13 13) 29) u30 30),(R (R u29 (R Xim u13 13) 29) u30 30)⟩,⟨Xin,(zp false [17,39] [40] 1 0 (by decide)),Xin,Xin⟩,⟨Xio,(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),Xio,Xio⟩⟩,⟨⟨Xip,(zp true [25,47] [32] 0 1 (by decide)),Xip,Xip⟩,⟨(R Xiq u106 106),(R (zp true [25,26,41] [] 0 0 (by decide)) u106 106),(R Xiq u106 106),(R Xiq u106 106)⟩,⟨Xir,(zp false [53,57] [40] 1 0 (by decide)),Xir,Xir⟩,⟨Xqu,(R (R Xvv u64 64) u128 128),Xqu,Xqu⟩⟩,⟨⟨Xis,(zp true [55,59] [32] 0 1 (by decide)),Xis,Xis⟩,⟨Xit,(zp true [31,35,55] [] 0 0 (by decide)),Xit,Xit⟩,⟨Xiu,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xiu,Xiu⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaJ,XhL,XaJ,XaJ⟩,⟨(R u86 Xqv 86),(R (R (zp true [14,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xqv 86),(R u86 Xqv 86)⟩,⟨Xqw,(zp true [31,47,61] [] 0 0 (by decide)),Xqw,Xqw⟩,⟨Xiv,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Xiv,Xiv⟩⟩,⟨⟨Xqx,Xvw,Xqx,Xqx⟩,⟨(R Xiw u92 92),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R Xiw u92 92),(R Xiw u92 92)⟩,⟨Xix,(zp false [5,53] [40] 0 0 (by decide)),Xix,Xix⟩,⟨Xiy,(R (R (R (R Xvx u16 16) u30 30) u64 64) u128 128),Xiy,Xiy⟩⟩,⟨⟨(R u43 (R u12 Xiz 12) 43),(zp true [19,47] [32] 0 0 (by decide)),(R u43 (R u12 Xiz 12) 43),(R u43 (R u12 Xiz 12) 43)⟩,⟨(R Xqy u23 23),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xqy u23 23),(R Xqy u23 23)⟩,⟨(R u45 XiA 45),(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),(R u45 XiA 45),(R u45 XiA 45)⟩,⟨(R XiB u92 92),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R XiB u92 92),(R XiB u92 92)⟩⟩,⟨⟨(R u86 XiC 86),(zp true [31,37] [16] 1 0 (by decide)),(R u86 XiC 86),(R u86 XiC 86)⟩,⟨Xqz,(zp true [25,37,62] [] 0 0 (by decide)),Xqz,Xqz⟩,⟨XiD,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),XiD,XiD⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨XqA,(zb 36 5 (by decide)),XqA,XqA⟩,⟨(R u86 XiE 86),(zp true [14,25,55] [] 0 0 (by decide)),(R u86 XiE 86),(R u86 XiE 86)⟩,⟨(R u8 XiF 8),(R (zp true [35,41,59] [] 0 0 (by decide)) u106 106),(R u8 XiF 8),(R u8 XiF 8)⟩,⟨(R u86 XiG 86),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u86 XiG 86),(R u86 XiG 86)⟩⟩,⟨⟨(R u8 XiH 8),Xvy,(R u8 XiH 8),(R u8 XiH 8)⟩,⟨XqB,(zp true [19,31,47] [] 0 0 (by decide)),XqB,XqB⟩,⟨XqC,(zp false [9,17] [40] 1 0 (by decide)),XqC,XqC⟩,⟨XiI,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),XiI,XiI⟩⟩,⟨⟨(R u12 XiJ 12),(R (R (R (zp true [22,41] [16] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u12 XiJ 12),(R u12 XiJ 12)⟩,⟨(R (R (R XiK u16 16) u30 30) u64 64),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R XiK u16 16) u30 30) u64 64),(R (R (R XiK u16 16) u30 30) u64 64)⟩,⟨(R XiL u128 128),(R (R (R Xvz u64 64) u92 92) u128 128),(R XiL u128 128),(R XiL u128 128)⟩,⟨XqD,(R (R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XqD,XqD⟩⟩,⟨⟨XiM,(zp true [35,55] [32] 0 1 (by decide)),XiM,XiM⟩,⟨XqE,(zp true [25,59,62] [] 0 0 (by decide)),XqE,XqE⟩,⟨XiN,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),XiN,XiN⟩,XvA⟩⟩,⟨⟨⟨XaK,XvB,XaK,XaK⟩,⟨XiO,(zp true [14,31,61] [] 0 0 (by decide)),XiO,XiO⟩,⟨XiP,(zp true [38,59,61] [] 0 0 (by decide)),XiP,XiP⟩,⟨XiQ,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),XiQ,XiQ⟩⟩,⟨⟨(R u8 XiR 8),XvC,(R u8 XiR 8),(R u8 XiR 8)⟩,⟨XqF,(zp true [19,47,61] [] 0 0 (by decide)),XqF,XqF⟩,⟨XqG,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),XqG,XqG⟩,⟨(R XiS u106 106),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R XiS u106 106),(R XiS u106 106)⟩⟩,⟨⟨XqH,(R (R (zp true [22,61] [32] 0 0 (by decide)) u23 23) u87 87),XqH,XqH⟩,⟨(R u113 XqI 113),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87),(R u113 XqI 113),(R u113 XqI 113)⟩,⟨XiT,(zp false [33,57] [40] 1 0 (by decide)),XiT,XiT⟩,⟨(R XiU u128 128),(R (R (R XvD u30 30) u64 64) u128 128),(R XiU u128 128),(R XiU u128 128)⟩⟩,⟨⟨XiV,(R (zp true [41,59] [32] 0 1 (by decide)) u106 106),XiV,XiV⟩,⟨XqJ,(R (zp true [26,38,41] [] 0 0 (by decide)) u106 106),XqJ,XqJ⟩,⟨XqK,(R XvE u16 16),XqK,XqK⟩,XvF⟩⟩,⟨⟨⟨(R u12 (R u8 XaL 8) 12),XoP,(R u12 (R u8 XaL 8) 12),(R u12 (R u8 XaL 8) 12)⟩,⟨XqL,(zp true [14,47,61] [] 0 0 (by decide)),XqL,XqL⟩,⟨(R u45 XqM 45),(zp false [3,5] [40] 1 0 (by decide)),(R u45 XqM 45),(R u45 XqM 45)⟩,⟨XiW,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),XiW,XiW⟩⟩,⟨⟨XiX,(zp true [14,55] [32] 0 1 (by decide)),XiX,XiX⟩,⟨(R u86 XiY 86),(R (R (zp true [22,25,61] [] 0 0 (by decide)) u23 23) u87 87),(R u86 XiY 86),(R u86 XiY 86)⟩,⟨XiZ,(zp false [17,57] [40] 1 0 (by decide)),XiZ,XiZ⟩,⟨Xja,(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xja,Xja⟩⟩,⟨⟨(R (R Xjb u72 72) u78 78),(zp true [25,59] [32] 0 1 (by decide)),(R (R Xjb u72 72) u78 78),(R (R Xjb u72 72) u78 78)⟩,⟨Xjc,(zp true [25,26,62] [] 0 0 (by decide)),Xjc,Xjc⟩,⟨Xjd,(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),Xjd,Xjd⟩,(R XvG u128 128)⟩,⟨⟨Xje,(zp true [59,61] [32] 0 0 (by decide)),Xje,Xje⟩,⟨Xjf,(zp true [31,37,38] [] 0 0 (by decide)),Xjf,Xjf⟩,⟨Xjg,(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),Xjg,Xjg⟩,XvH⟩⟩⟩,⟨⟨⟨⟨XqN,(zb 33 3 (by decide)),XqN,XqN⟩,⟨(R u86 Xjh 86),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xjh 86),(R u86 Xjh 86)⟩,⟨Xji,(zp true [31,59,61] [] 0 0 (by decide)),Xji,Xji⟩,⟨(R Xjj u22 22),(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xjj u22 22),(R Xjj u22 22)⟩⟩,⟨⟨XaM,XvI,XaM,XaM⟩,⟨XqO,(zp true [19,25,59] [] 0 0 (by decide)),XqO,XqO⟩,⟨XqP,(zp false [6,9] [40] 1 0 (by decide)),XqP,XqP⟩,⟨(R Xjk u128 128),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R Xjk u128 128),(R Xjk u128 128)⟩⟩,⟨⟨Xjl,(R (R (zp true [22,25] [16] 1 0 (by decide)) u23 23) u87 87),Xjl,Xjl⟩,⟨Xjm,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),Xjm,Xjm⟩,⟨(R u109 Xjn 109),(zp false [24,53] [40] 1 0 (by decide)),(R u109 Xjn 109),(R u109 Xjn 109)⟩,⟨Xjo,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Xjo,Xjo⟩⟩,⟨⟨(R u86 Xjp 86),(R (zp true [31,41] [32] 0 1 (by decide)) u106 106),(R u86 Xjp 86),(R u86 Xjp 86)⟩,⟨Xjq,(R (zp true [25,41,55] [] 0 0 (by decide)) u106 106),Xjq,Xjq⟩,⟨XqQ,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),XqQ,XqQ⟩,XvJ⟩⟩,⟨⟨⟨XaN,XvK,XaN,XaN⟩,⟨Xjr,(zp true [14,26,35] [] 0 0 (by decide)),Xjr,Xjr⟩,⟨XqR,(zp true [35,47,62] [] 0 0 (by decide)),XqR,XqR⟩,⟨(R u86 Xjs 86),(zp false [9,17,24] [] 0 0 (by decide)),(R u86 Xjs 86),(R u86 Xjs 86)⟩⟩,⟨⟨XqS,XvL,XqS,XqS⟩,⟨(R Xjt u92 92),(zp true [19,31,62] [] 0 0 (by decide)),(R Xjt u92 92),(R Xjt u92 92)⟩,⟨XqT,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),XqT,XqT⟩,⟨XqU,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),XqU,XqU⟩⟩,⟨⟨Xju,(R (R (zp true [22,47] [16] 0 0 (by decide)) u23 23) u87 87),Xju,Xju⟩,⟨Xjv,(R (R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87) u106 106),Xjv,Xjv⟩,⟨XqV,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),XqV,XqV⟩,⟨(R (R Xjw u30 30) u64 64),(R (R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R Xjw u30 30) u64 64),(R (R Xjw u30 30) u64 64)⟩⟩,⟨⟨Xjx,(R (zp true [37,41] [16] 1 0 (by decide)) u106 106),Xjx,Xjx⟩,⟨Xjy,(R (zp true [26,31,41] [] 0 0 (by decide)) u106 106),Xjy,Xjy⟩,⟨Xjz,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Xjz,Xjz⟩,XvM⟩⟩,⟨⟨⟨XaO,XvN,XaO,XaO⟩,⟨(R XjA u93 93),(zp true [14,35,61] [] 0 0 (by decide)),(R XjA u93 93),(R XjA u93 93)⟩,⟨XjB,(R (zp true [41,55,59] [] 0 0 (by decide)) u106 106),XjB,XjB⟩,⟨XqW,(R XvO u92 92),XqW,XqW⟩⟩,⟨⟨(R (R u8 XqX 8) u16 16),(zp true [14,19] [32] 0 1 (by decide)),(R (R u8 XqX 8) u16 16),(R (R u8 XqX 8) u16 16)⟩,⟨XqY,(zp true [19,55,62] [] 0 0 (by decide)),XqY,XqY⟩,⟨XjC,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128),XjC,XjC⟩,⟨(R XjD u106 106),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R XjD u106 106),(R XjD u106 106)⟩⟩,⟨⟨XjE,(zp true [25,26] [16] 1 0 (by decide)),XjE,XjE⟩,⟨XqZ,(R (R XvP u23 23) u87 87),XqZ,XqZ⟩,⟨XjF,(zp false [39,57] [40] 1 0 (by decide)),XjF,XjF⟩,⟨(R XjG u64 64),(R (R (zp false [30,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R XjG u64 64),(R XjG u64 64)⟩⟩,⟨⟨XjH,(R (zp true [41,62] [32] 0 1 (by decide)) u106 106),XjH,XjH⟩,⟨XjI,(R (zp true [26,41,59] [] 0 0 (by decide)) u106 106),XjI,XjI⟩,⟨XjJ,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),XjJ,XjJ⟩,XvQ⟩⟩,⟨⟨⟨Xra,XvR,Xra,Xra⟩,⟨Xrb,(zp true [14,61,62] [] 0 0 (by decide)),Xrb,Xrb⟩,⟨Xrc,(zp false [3,23] [40] 1 0 (by decide)),Xrc,Xrc⟩,⟨(R XjK u64 64),(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XjK u64 64),(R XjK u64 64)⟩⟩,⟨⟨(R u14 (R u12 Xrd 12) 14),(zp true [14,62] [32] 0 1 (by decide)),(R u14 (R u12 Xrd 12) 14),(R u14 (R u12 Xrd 12) 14)⟩,⟨(R (R XjL u78 78) u93 93),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87),(R (R XjL u78 78) u93 93),(R (R XjL u78 78) u93 93)⟩,⟨Xre,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Xre,Xre⟩,⟨XjM,(R (R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XjM,XjM⟩⟩,⟨⟨(R u49 Xrf 49),(zp true [26,37] [32] 0 1 (by decide)),(R u49 Xrf 49),(R u49 Xrf 49)⟩,⟨XjN,(R (zp true [25,31,41] [] 0 0 (by decide)) u106 106),XjN,XjN⟩,⟨XjO,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),XjO,XjO⟩,(zb 0 2 (by decide))⟩,⟨⟨(R Xrg u92 92),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),(R Xrg u92 92),(R Xrg u92 92)⟩,⟨XjP,(zp true [31,37,62] [] 0 0 (by decide)),XjP,XjP⟩,⟨XjQ,(R (R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XjQ,XjQ⟩,(zb 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XaP 1),(zb 30 3 (by decide)),(R u1 XaP 1),(R u1 XaP 1)⟩,⟨(R (R XjR u87 87) u93 93),(zp true [14,19,47] [] 0 0 (by decide)),(R (R XjR u87 87) u93 93),(R (R XjR u87 87) u93 93)⟩,⟨Xrh,(R (zp true [31,41,47] [] 0 0 (by decide)) u106 106),Xrh,Xrh⟩,⟨XjS,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),XjS,XjS⟩⟩,⟨⟨(R (R XaQ u72 72) u76 76),XvS,(R (R XaQ u72 72) u76 76),(R (R XaQ u72 72) u76 76)⟩,⟨Xri,(R (R XvT u23 23) u87 87),Xri,Xri⟩,⟨Xrj,(zp false [3,53] [40] 1 0 (by decide)),Xrj,Xrj⟩,⟨XjT,(R (R (R XvU u16 16) u64 64) u128 128),XjT,XjT⟩⟩,⟨⟨(R (R (R XjU u76 76) u78 78) u106 106),(zp true [19,25] [16] 1 0 (by decide)),(R (R (R XjU u76 76) u78 78) u106 106),(R (R (R XjU u76 76) u78 78) u106 106)⟩,⟨Xrk,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87),Xrk,Xrk⟩,⟨XjV,(R (R XvV u64 64) u128 128),XjV,XjV⟩,⟨(R XjW u64 64),(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R XjW u64 64),(R XjW u64 64)⟩⟩,⟨⟨(R u113 Xrl 113),(zp true [26,47] [32] 0 1 (by decide)),(R u113 Xrl 113),(R u113 Xrl 113)⟩,⟨Xrm,(zp true [25,35,37] [] 0 0 (by decide)),Xrm,Xrm⟩,⟨XjX,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),XjX,XjX⟩,XbO⟩⟩,⟨⟨⟨Xrn,XvW,Xrn,Xrn⟩,⟨(R u86 XjY 86),(zp true [14,25,26] [] 0 0 (by decide)),(R u86 XjY 86),(R u86 XjY 86)⟩,⟨XjZ,XvX,XjZ,XjZ⟩,⟨(R u86 Xka 86),(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),(R u86 Xka 86),(R u86 Xka 86)⟩⟩,⟨⟨(R u14 (R u8 Xro 8) 14),(zb 57 3 (by decide)),(R u14 (R u8 Xro 8) 14),(R u14 (R u8 Xro 8) 14)⟩,⟨Xrp,(R (zp true [19,26,41] [] 0 0 (by decide)) u106 106),Xrp,Xrp⟩,⟨Xrq,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Xrq,Xrq⟩,⟨Xrr,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xrr,Xrr⟩⟩,⟨⟨(R Xrs u76 76),(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),(R Xrs u76 76),(R Xrs u76 76)⟩,⟨(R (R Xkb u87 87) u93 93),(R (R XvY u23 23) u87 87),(R (R Xkb u87 87) u93 93),(R (R Xkb u87 87) u93 93)⟩,⟨(R (R Xkc u16 16) u64 64),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R (R Xkc u16 16) u64 64),(R (R Xkc u16 16) u64 64)⟩,⟨(R u45 (R u29 Xkd 29) 45),(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R u45 (R u29 Xkd 29) 45),(R u45 (R u29 Xkd 29) 45)⟩⟩,⟨⟨(R Xke u23 23),(zp true [31,61] [16] 1 0 (by decide)),(R Xke u23 23),(R Xke u23 23)⟩,⟨Xkf,(zp true [25,47,59] [] 0 0 (by decide)),Xkf,Xkf⟩,⟨Xkg,XvZ,Xkg,Xkg⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Xrt,Xwa,Xrt,Xrt⟩,⟨(R u86 Xkh 86),(zp true [14,26,62] [] 0 0 (by decide)),(R u86 Xkh 86),(R u86 Xkh 86)⟩,⟨(R u8 Xki 8),(R (zp true [37,41,61] [] 0 0 (by decide)) u106 106),(R u8 Xki 8),(R u8 Xki 8)⟩,⟨Xkj,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xkj,Xkj⟩⟩,⟨⟨(R (R Xkk u72 72) u87 87),Xwb,(R (R Xkk u72 72) u87 87),(R (R Xkk u72 72) u87 87)⟩,⟨Xkl,Xwc,Xkl,Xkl⟩,⟨(R u43 (R u12 Xru 12) 43),(zp false [9,54] [40] 1 0 (by decide)),(R u43 (R u12 Xru 12) 43),(R u43 (R u12 Xru 12) 43)⟩,⟨Xkm,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Xkm,Xkm⟩⟩,⟨⟨(R (R (R u14 (R Xrv u13 13) 14) u16 16) u30 30),(R (R (zp true [22,55] [32] 0 0 (by decide)) u23 23) u87 87),(R (R (R u14 (R Xrv u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Xrv u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Xkn u92 92) u128 128),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xkn u92 92) u128 128),(R (R Xkn u92 92) u128 128)⟩,⟨Xrw,(zp false [30,53] [40] 1 0 (by decide)),Xrw,Xrw⟩,⟨Xrx,(R (R (R Xwd u30 30) u64 64) u128 128),Xrx,Xrx⟩⟩,⟨⟨Xko,(zp true [37,61] [32] 0 1 (by decide)),Xko,Xko⟩,⟨Xry,(zp true [26,35,37] [] 0 0 (by decide)),Xry,Xry⟩,⟨Xrz,(R (R (R Xwe u30 30) u64 64) u128 128),Xrz,Xrz⟩,Xwf⟩⟩,⟨⟨⟨XaR,(zb 44 5 (by decide)),XaR,XaR⟩,⟨Xkp,(R (zp true [14,38,41] [] 0 0 (by decide)) u106 106),Xkp,Xkp⟩,⟨(R Xkq u72 72),(R (zp true [41,61,62] [] 0 0 (by decide)) u106 106),(R Xkq u72 72),(R Xkq u72 72)⟩,⟨(R Xkr u87 87),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xkr u87 87),(R Xkr u87 87)⟩⟩,⟨⟨Xks,(zp true [14,26] [32] 0 1 (by decide)),Xks,Xks⟩,⟨(R u12 Xkt 12),(R (R Xwg u23 23) u87 87),(R u12 Xkt 12),(R u12 Xkt 12)⟩,⟨Xku,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Xku,Xku⟩,⟨Xkv,(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Xkv,Xkv⟩⟩,⟨⟨Xkw,(R (zp true [25,41] [32] 0 1 (by decide)) u106 106),Xkw,Xkw⟩,⟨(R XrA u106 106),Xwh,(R XrA u106 106),(R XrA u106 106)⟩,⟨XrB,(zp false [51,57] [40] 1 0 (by decide)),XrB,XrB⟩,⟨XrC,(R (R Xwi u64 64) u128 128),XrC,XrC⟩⟩,⟨⟨Xkx,(zp true [47,61] [32] 0 0 (by decide)),Xkx,Xkx⟩,⟨XrD,(zp true [26,59,61] [] 0 0 (by decide)),XrD,XrD⟩,⟨Xky,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Xky,Xky⟩,Xwj⟩⟩⟩,⟨⟨⟨⟨XrE,Xwk,XrE,XrE⟩,⟨(R u86 Xkz 86),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xkz 86),(R u86 Xkz 86)⟩,⟨XkA,(R (zp true [31,41,62] [] 0 0 (by decide)) u106 106),XkA,XkA⟩,⟨XkB,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),XkB,XkB⟩⟩,⟨⟨XaS,Xwl,XaS,XaS⟩,⟨(R XkC u92 92),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R XkC u92 92),(R XkC u92 92)⟩,⟨XrF,(zp false [5,24] [40] 1 0 (by decide)),XrF,XrF⟩,⟨XkD,(R (R (R (R Xwm u16 16) u64 64) u92 92) u128 128),XkD,XkD⟩⟩,⟨⟨(R (R (R XkE u76 76) u78 78) u106 106),(zp true [19,35] [32] 0 1 (by decide)),(R (R (R XkE u76 76) u78 78) u106 106),(R (R (R XkE u76 76) u78 78) u106 106)⟩,⟨(R u29 XkF 29),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),(R u29 XkF 29),(R u29 XkF 29)⟩,⟨(R u45 XkG 45),(R (R Xwn u64 64) u128 128),(R u45 XkG 45),(R u45 XkG 45)⟩,⟨(R XkH u128 128),(R (R (R Xwo u64 64) u92 92) u128 128),(R XkH u128 128),(R XkH u128 128)⟩⟩,⟨⟨(R XkI u22 22),(zp true [26,62] [32] 0 1 (by decide)),(R XkI u22 22),(R XkI u22 22)⟩,⟨XkJ,(zp true [25,37,38] [] 0 0 (by decide)),XkJ,XkJ⟩,⟨XkK,(zp false [3,9,54] [] 0 0 (by decide)),XkK,XkK⟩,Xwp⟩⟩,⟨⟨⟨XaT,Xwq,XaT,XaT⟩,⟨(R u86 XkL 86),(zp true [14,25,38] [] 0 0 (by decide)),(R u86 XkL 86),(R u86 XkL 86)⟩,⟨(R u8 XkM 8),(zp true [35,38,61] [] 0 0 (by decide)),(R u8 XkM 8),(R u8 XkM 8)⟩,⟨XkN,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),XkN,XkN⟩⟩,⟨⟨(R u86 XkO 86),Xwr,(R u86 XkO 86),(R u86 XkO 86)⟩,⟨XkP,(zp true [19,31,35] [] 0 0 (by decide)),XkP,XkP⟩,⟨XkQ,(zp false [6,57] [40] 1 0 (by decide)),XkQ,XkQ⟩,⟨XkR,Xws,XkR,XkR⟩⟩,⟨⟨(R (R u12 XrG 12) u16 16),(R (R (zp true [22,37] [16] 1 0 (by decide)) u23 23) u87 87),(R (R u12 XrG 12) u16 16),(R (R u12 XrG 12) u16 16)⟩,⟨(R (R (R XkS u16 16) u30 30) u64 64),(R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R XkS u16 16) u30 30) u64 64),(R (R (R XkS u16 16) u30 30) u64 64)⟩,⟨XkT,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),XkT,XkT⟩,⟨XkU,(R (R (R (R Xwt u30 30) u64 64) u92 92) u128 128),XkU,XkU⟩⟩,⟨⟨(R XkV u87 87),(R (zp true [35,41] [32] 0 1 (by decide)) u106 106),(R XkV u87 87),(R XkV u87 87)⟩,⟨XrH,(zp true [25,55,61] [] 0 0 (by decide)),XrH,XrH⟩,⟨XkW,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),XkW,XkW⟩,Xwu⟩⟩,⟨⟨⟨XrI,Xwv,XrI,XrI⟩,⟨XkX,(R (zp true [14,31,41] [] 0 0 (by decide)) u106 106),XkX,XkX⟩,⟨(R u8 XkY 8),(R (zp true [38,41,61] [] 0 0 (by decide)) u106 106),(R u8 XkY 8),(R u8 XkY 8)⟩,⟨(R XkZ u23 23),(R (R Xww u64 64) u128 128),(R XkZ u23 23),(R XkZ u23 23)⟩⟩,⟨⟨(R u8 Xla 8),Xwx,(R u8 Xla 8),(R u8 Xla 8)⟩,⟨(R u12 Xlb 12),(R (zp true [19,41,61] [] 0 0 (by decide)) u106 106),(R u12 Xlb 12),(R u12 Xlb 12)⟩,⟨Xlc,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Xlc,Xlc⟩,⟨Xld,(R (R (R Xwy u30 30) u64 64) u128 128),Xld,Xld⟩⟩,⟨⟨(R (R Xle u13 13) u16 16),(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R (R Xle u13 13) u16 16),(R (R Xle u13 13) u16 16)⟩,⟨(R u49 XrJ 49),(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u87 87) u106 106),(R u49 XrJ 49),(R u49 XrJ 49)⟩,⟨Xlf,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),Xlf,Xlf⟩,⟨(R Xlg u128 128),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),(R Xlg u128 128),(R Xlg u128 128)⟩⟩,⟨⟨Xlh,(R (zp true [41,55] [16] 0 0 (by decide)) u106 106),Xlh,Xlh⟩,⟨XrK,(zp true [26,35,62] [] 0 0 (by decide)),XrK,XrK⟩,⟨XrL,(R (R Xwz u64 64) u128 128),XrL,XrL⟩,XwA⟩⟩,⟨⟨⟨(R u12 (R u8 XrM 8) 12),XwB,(R u12 (R u8 XrM 8) 12),(R u12 (R u8 XrM 8) 12)⟩,⟨XrN,(R (zp true [14,41,59] [] 0 0 (by decide)) u106 106),XrN,XrN⟩,⟨(R Xli u72 72),(zp true [55,59,61] [] 0 0 (by decide)),(R Xli u72 72),(R Xli u72 72)⟩,⟨Xlj,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xlj,Xlj⟩⟩,⟨⟨XrO,(R (zp true [14,41] [16] 1 0 (by decide)) u106 106),XrO,XrO⟩,⟨(R (R u29 (R XrP u13 13) 29) u30 30),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R u29 (R XrP u13 13) 29) u30 30),(R (R u29 (R XrP u13 13) 29) u30 30)⟩,⟨(R u109 Xlk 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 Xlk 109),(R u109 Xlk 109)⟩,⟨Xll,(R (R (R XwC u30 30) u64 64) u128 128),Xll,Xll⟩⟩,⟨⟨(R (R (R Xlm u72 72) u76 76) u78 78),(zp true [25,55] [16] 1 0 (by decide)),(R (R (R Xlm u72 72) u76 76) u78 78),(R (R (R Xlm u72 72) u76 76) u78 78)⟩,⟨Xln,(zp true [25,26,47] [] 0 0 (by decide)),Xln,Xln⟩,⟨Xlo,(R (R XwD u64 64) u128 128),Xlo,Xlo⟩,⟨(R Xlp u128 128),(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xlp u128 128),(R Xlp u128 128)⟩⟩,⟨⟨Xlq,(zp true [55,61] [32] 0 1 (by decide)),Xlq,Xlq⟩,⟨Xlr,(zp true [31,35,59] [] 0 0 (by decide)),Xlr,Xlr⟩,⟨Xls,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xls,Xls⟩,(zb 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨XrQ,XwE,XrQ,XrQ⟩,⟨(R u86 Xlt 86),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xlt 86),(R u86 Xlt 86)⟩,⟨Xlu,(zp true [31,55,59] [] 0 0 (by decide)),Xlu,Xlu⟩,⟨Xlv,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xlv,Xlv⟩⟩,⟨⟨XaU,XsF,XaU,XaU⟩,⟨XrR,(zp true [19,25,26] [] 0 0 (by decide)),XrR,XrR⟩,⟨Xlw,(zp false [5,57] [40] 1 0 (by decide)),Xlw,Xlw⟩,⟨(R XrS u128 128),(R (R (R XwF u16 16) u64 64) u128 128),(R XrS u128 128),(R XrS u128 128)⟩⟩,⟨⟨(R u43 (R u12 XrT 12) 43),(zp true [19,55] [32] 0 0 (by decide)),(R u43 (R u12 XrT 12) 43),(R u43 (R u12 XrT 12) 43)⟩,⟨Xlx,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u23 23) u87 87),Xlx,Xlx⟩,⟨(R u109 Xly 109),(zp false [24,30] [40] 1 0 (by decide)),(R u109 Xly 109),(R u109 Xly 109)⟩,⟨(R (R Xlz u92 92) u128 128),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xlz u92 92) u128 128),(R (R Xlz u92 92) u128 128)⟩⟩,⟨⟨(R u86 XrU 86),(zp true [31,37] [32] 0 1 (by decide)),(R u86 XrU 86),(R u86 XrU 86)⟩,⟨XrV,(R (zp true [25,38,41] [] 0 0 (by decide)) u106 106),XrV,XrV⟩,⟨XlA,(R XwG u16 16),XlA,XlA⟩,XwH⟩⟩,⟨⟨⟨XaV,(zb 37 0 (by decide)),XaV,XaV⟩,⟨(R u86 XlB 86),(zp true [14,25,59] [] 0 0 (by decide)),(R u86 XlB 86),(R u86 XlB 86)⟩,⟨XrW,(R (zp true [35,41,61] [] 0 0 (by decide)) u106 106),XrW,XrW⟩,⟨(R u86 XlC 86),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u86 XlC 86),(R u86 XlC 86)⟩⟩,⟨⟨(R u8 XrX 8),XwI,(R u8 XrX 8),(R u8 XrX 8)⟩,⟨(R XlD u92 92),(zp true [19,31,55] [] 0 0 (by decide)),(R XlD u92 92),(R XlD u92 92)⟩,⟨XrY,(zp false [9,18] [40] 1 0 (by decide)),XrY,XrY⟩,⟨XlE,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),XlE,XlE⟩⟩,⟨⟨(R (R u12 XlF 12) u16 16),(R (R (R (zp true [22,41] [16] 1 0 (by decide)) u23 23) u87 87) u106 106),(R (R u12 XlF 12) u16 16),(R (R u12 XlF 12) u16 16)⟩,⟨XrZ,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),XrZ,XrZ⟩,⟨XlG,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),XlG,XlG⟩,⟨Xsa,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Xsa,Xsa⟩⟩,⟨⟨(R XlH u87 87),(zp true [35,59] [32] 0 1 (by decide)),(R XlH u87 87),(R XlH u87 87)⟩,⟨XlI,(zp true [26,31,35] [] 0 0 (by decide)),XlI,XlI⟩,⟨XlJ,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),XlJ,XlJ⟩,XwJ⟩⟩,⟨⟨⟨XaW,XwK,XaW,XaW⟩,⟨XlK,(zp true [14,31,62] [] 0 0 (by decide)),XlK,XlK⟩,⟨XlL,(R (zp true [41,47,59] [] 0 0 (by decide)) u106 106),XlL,XlL⟩,⟨XlM,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),XlM,XlM⟩⟩,⟨⟨(R u8 XlN 8),XwL,(R u8 XlN 8),(R u8 XlN 8)⟩,⟨(R u12 XlO 12),(zp true [19,47,62] [] 0 0 (by decide)),(R u12 XlO 12),(R u12 XlO 12)⟩,⟨XlP,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),XlP,XlP⟩,⟨(R XlQ u106 106),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R XlQ u106 106),(R XlQ u106 106)⟩⟩,⟨⟨XlR,(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),XlR,XlR⟩,⟨XlS,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u87 87),XlS,XlS⟩,⟨XlT,(R (R XwM u64 64) u128 128),XlT,XlT⟩,⟨Xsb,(R (R (R XwN u30 30) u64 64) u128 128),Xsb,Xsb⟩⟩,⟨⟨XlU,(R (zp true [41,61] [16] 1 0 (by decide)) u106 106),XlU,XlU⟩,⟨XlV,(zp true [26,38,47] [] 0 0 (by decide)),XlV,XlV⟩,⟨XlW,(zp false [5,6,23] [] 0 0 (by decide)),XlW,XlW⟩,XwO⟩⟩,⟨⟨⟨(R u8 XaX 8),XwP,(R u8 XaX 8),(R u8 XaX 8)⟩,⟨Xsc,(zp true [14,47,62] [] 0 0 (by decide)),Xsc,Xsc⟩,⟨(R u109 Xsd 109),(zp false [3,6] [40] 1 0 (by decide)),(R u109 Xsd 109),(R u109 Xsd 109)⟩,⟨XlX,(R (R (R XwQ u16 16) u64 64) u128 128),XlX,XlX⟩⟩,⟨⟨(R u14 (R u12 Xse 12) 14),(zp true [14,59] [32] 0 1 (by decide)),(R u14 (R u12 Xse 12) 14),(R u14 (R u12 Xse 12) 14)⟩,⟨XlY,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u23 23) u87 87),XlY,XlY⟩,⟨XlZ,(R (R XwR u64 64) u128 128),XlZ,XlZ⟩,⟨Xsf,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xsf,Xsf⟩⟩,⟨⟨(R (R (R Xma u72 72) u76 76) u78 78),(zp true [25,61] [32] 0 1 (by decide)),(R (R (R Xma u72 72) u76 76) u78 78),(R (R (R Xma u72 72) u76 76) u78 78)⟩,⟨Xmb,(zp true [25,31,35] [] 0 0 (by decide)),Xmb,Xmb⟩,⟨Xsg,(zp false [3,5,6] [] 0 0 (by decide)),Xsg,Xsg⟩,XwS⟩,⟨⟨(R Xmc u92 92),(zp true [59,61] [32] 0 1 (by decide)),(R Xmc u92 92),(R Xmc u92 92)⟩,⟨Xmd,(R (zp true [31,37,41] [] 0 0 (by decide)) u106 106),Xmd,Xmd⟩,⟨Xme,(zp false [5,23,39] [] 0 0 (by decide)),Xme,Xme⟩,XwT⟩⟩⟩,⟨⟨⟨⟨Xsh,XwU,Xsh,Xsh⟩,⟨(R u86 Xmf 86),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R u86 Xmf 86),(R u86 Xmf 86)⟩,⟨Xmg,(zp true [31,59,62] [] 0 0 (by decide)),Xmg,Xmg⟩,⟨(R Xmh u22 22),(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),(R Xmh u22 22),(R Xmh u22 22)⟩⟩,⟨⟨Xsi,(zb 55 2 (by decide)),Xsi,Xsi⟩,⟨Xmi,(zp true [19,25,62] [] 0 0 (by decide)),Xmi,Xmi⟩,⟨Xmj,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Xmj,Xmj⟩,⟨(R Xmk u128 128),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R Xmk u128 128),(R Xmk u128 128)⟩⟩,⟨⟨Xml,(R (R (zp true [22,25] [32] 0 1 (by decide)) u23 23) u87 87),Xml,Xml⟩,⟨(R (R Xsj u87 87) u93 93),(R (R XwV u23 23) u87 87),(R (R Xsj u87 87) u93 93),(R (R Xsj u87 87) u93 93)⟩,⟨Xmm,(zp false [24,54] [40] 1 0 (by decide)),Xmm,Xmm⟩,⟨Xsk,(R (R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xsk,Xsk⟩⟩,⟨⟨Xmn,(zp true [31,47] [32] 0 1 (by decide)),Xmn,Xmn⟩,⟨Xsl,(R (zp true [25,41,59] [] 0 0 (by decide)) u106 106),Xsl,Xsl⟩,⟨Xmo,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Xmo,Xmo⟩,XwW⟩⟩,⟨⟨⟨XaY,XwX,XaY,XaY⟩,⟨(R u8 Xmp 8),(zp true [14,26,37] [] 0 0 (by decide)),(R u8 Xmp 8),(R u8 Xmp 8)⟩,⟨Xmq,(zp true [35,55,61] [] 0 0 (by decide)),Xmq,Xmq⟩,⟨Xmr,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Xmr,Xmr⟩⟩,⟨⟨(R (R Xms u72 72) u87 87),XwY,(R (R Xms u72 72) u87 87),(R (R Xms u72 72) u87 87)⟩,⟨(R Xmt u92 92),(R (zp true [19,35,41] [] 0 0 (by decide)) u106 106),(R Xmt u92 92),(R Xmt u92 92)⟩,⟨Xsm,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Xsm,Xsm⟩,⟨Xmu,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Xmu,Xmu⟩⟩,⟨⟨(R (R Xmv u78 78) u93 93),(R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87),(R (R Xmv u78 78) u93 93),(R (R Xmv u78 78) u93 93)⟩,⟨(R Xmw u92 92),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xmw u92 92),(R Xmw u92 92)⟩,⟨Xmx,(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u30 30) u64 64) u128 128),Xmx,Xmx⟩,⟨(R (R Xmy u30 30) u64 64),(R (R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R Xmy u30 30) u64 64),(R (R Xmy u30 30) u64 64)⟩⟩,⟨⟨Xmz,(R (zp true [37,41] [32] 0 1 (by decide)) u106 106),Xmz,Xmz⟩,⟨Xsn,(zp true [26,31,47] [] 0 0 (by decide)),Xsn,Xsn⟩,⟨XmA,(R (R (R XwZ u64 64) u92 92) u128 128),XmA,XmA⟩,Xxa⟩⟩,⟨⟨⟨XaZ,(zb 44 0 (by decide)),XaZ,XaZ⟩,⟨(R XmB u93 93),(zp true [14,35,62] [] 0 0 (by decide)),(R XmB u93 93),(R XmB u93 93)⟩,⟨Xso,(R (zp true [41,55,61] [] 0 0 (by decide)) u106 106),Xso,Xso⟩,⟨Xsp,(R (R (R Xxb u64 64) u92 92) u128 128),Xsp,Xsp⟩⟩,⟨⟨(R (R u8 Xsq 8) u16 16),(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R u8 Xsq 8) u16 16),(R (R u8 Xsq 8) u16 16)⟩,⟨(R u12 XmC 12),(zp true [19,59,62] [] 0 0 (by decide)),(R u12 XmC 12),(R u12 XmC 12)⟩,⟨XmD,(R (R (R (zp false [15,63] [46] 0 0 (by decide)) u16 16) u64 64) u128 128),XmD,XmD⟩,⟨XmE,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),XmE,XmE⟩⟩,⟨⟨XmF,(zp true [25,26] [32] 0 1 (by decide)),XmF,XmF⟩,⟨Xsr,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u23 23) u87 87),Xsr,Xsr⟩,⟨Xss,(R (R (zp false [39,63] [40] 0 0 (by decide)) u64 64) u128 128),Xss,Xss⟩,⟨(R XmG u64 64),(zp false [33,39,51] [] 0 0 (by decide)),(R XmG u64 64),(R XmG u64 64)⟩⟩,⟨⟨XmH,(zp true [47,55] [32] 0 1 (by decide)),XmH,XmH⟩,⟨XmI,(R (zp true [26,41,61] [] 0 0 (by decide)) u106 106),XmI,XmI⟩,⟨XmJ,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),XmJ,XmJ⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨(R (R Xba u72 72) u76 76),Xxc,(R (R Xba u72 72) u76 76),(R (R Xba u72 72) u76 76)⟩,⟨XmK,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u23 23) u87 87),XmK,XmK⟩,⟨XmL,(zp false [3,24] [40] 1 0 (by decide)),XmL,XmL⟩,⟨(R XmM u64 64),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R XmM u64 64),(R XmM u64 64)⟩⟩,⟨⟨(R u14 (R u12 Xst 12) 14),(R (R (zp true [19,22] [16] 0 0 (by decide)) u23 23) u87 87),(R u14 (R u12 Xst 12) 14),(R u14 (R u12 Xst 12) 14)⟩,⟨XmN,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),XmN,XmN⟩,⟨(R u45 (R u14 Xsu 14) 45),(zp false [18,30] [40] 1 0 (by decide)),(R u45 (R u14 Xsu 14) 45),(R u45 (R u14 Xsu 14) 45)⟩,⟨XmO,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),XmO,XmO⟩⟩,⟨⟨(R u49 Xsv 49),(R (zp true [26,41] [16] 1 0 (by decide)) u106 106),(R u49 Xsv 49),(R u49 Xsv 49)⟩,⟨XmP,(zp true [25,31,55] [] 0 0 (by decide)),XmP,XmP⟩,⟨XmQ,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),XmQ,XmQ⟩,XeR⟩,⟨⟨(R XmR u92 92),(zp true [14,19,25] [] 0 0 (by decide)),(R XmR u92 92),(R XmR u92 92)⟩,⟨Xsw,(R (zp true [31,38,41] [] 0 0 (by decide)) u106 106),Xsw,Xsw⟩,⟨XmS,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),XmS,XmS⟩,Xxd⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
    have u17 := (R (R (R (R (zp true [13,22] [16] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u81 := (R (R (R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u33 := (R (R (R (R (zp true [13,22] [32] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u97 := (R (R (R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u42 := (R (R (R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87) u106 106)
    have u41 := (R u45 (R u43 (R u42 (zu 40 0 [41,42,44] (by decide)) 42) 43) 45)
    have u44 := (R u43 (R u42 (R u12 Xgv 12) 42) 43)
    have good : Claims4 f s16054 := ⟨⟨⟨⟨⟨⟨Xaa,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Xaa,Xaa⟩,XkP,XgY,Xvl⟩,⟨(R u8 XiH 8),(R (R XbB u92 92) u128 128),(R Xjj u22 22),XuE⟩,⟨Xip,XeI,XlE,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xkz 86),bk45.2.1.1.2.2.2,(R XiU u128 128),(R (R Xue u23 23) u87 87)⟩⟩,⟨⟨⟨XaV,(R (R (R XtD u16 16) u64 64) u128 128),XaV,XaV⟩,(R u12 Xlb 12),XcW,Xtv⟩,⟨(R (R u8 XbH 8) u16 16),(R XjN u97 97),Xkj,XtQ⟩,⟨(R (R Xke u17 17) u23 23),(R u8 XiF 8),XbK,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XcK 86),XlZ,(zb 5 0 (by decide)),(zp true [37,47,55] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XaZ,(R (R (R Xui u64 64) u92 92) u128 128),XaZ,XaZ⟩,(R u86 XdV 86),XmJ,XuN⟩,⟨Xjl,Xes,Xlj,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xko,XjB,XgW,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u29 XcX 29),(R (R Xbt u44 44) u64 64),XwJ,(R (R XuB u64 64) u128 128)⟩⟩,⟨⟨⟨Xsx,(R (R (R Xvt u30 30) u64 64) u128 128),Xsx,Xsx⟩,Xjm,Xea,XvR⟩,⟨Xju,XgJ,XhF,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xkx,Xlw,Xhg,(zp true [14,47,55] [] 0 0 (by decide))⟩,⟨XeK,Xlf,XvQ,(R (R XuL u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xae,(R (R (R XsT u30 30) u64 64) u128 128),Xae,Xae⟩,(R XdE u92 92),XkK,Xun⟩,⟨(R (R Xhl u72 72) u87 87),XlS,(R u86 Xka 86),(zb 55 4 (by decide))⟩,⟨(R (R Xjb u72 72) u78 78),(zl 38 0 [36,34,46,54,6] (by decide)),Xkm,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xlt 86),XmD,(R XbL u64 64),(R (R XtR u23 23) u87 87)⟩⟩,⟨⟨⟨XaY,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),XaY,XaY⟩,XdN,XmA,XtO⟩,⟨Xdi,XgX,XcZ,XsW⟩,⟨(R (R XkV u81 81) u87 87),(R u8 Xby 8),Xfq,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XdB,XjV,(zb 7 2 (by decide)),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨⟨Xah,(R (R (R Xum u64 64) u92 92) u128 128),Xah,Xah⟩,(R u29 Xbi 29),Xcz,(zb 44 3 (by decide))⟩,⟨Xhd,Xfa,XiW,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xlh,(R Xcr u72 72),(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u44 44) u64 64),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R XjA u81 81) u93 93),(R (R (R Xkc u16 16) u44 44) u64 64),Xxa,(R (R Xtt u16 16) u92 92)⟩⟩,⟨⟨⟨Xsy,(R (R (R XtB u30 30) u64 64) u128 128),Xsy,Xsy⟩,Xcd,XbQ,XvS⟩,⟨(R Xle u16 16),XhA,(zu 55 1 [53,39,23] (by decide)),(R (R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xlq,Xbr,XhS,(zp true [19,35,37] [] 0 0 (by decide))⟩,⟨(R Xiw u92 92),(R u113 (R (R Xhx u81 81) u97 97) 113),Xwj,(R (R XsX u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨XaJ,(zp false [9,23,33] [] 0 0 (by decide)),XaJ,XaJ⟩,XbA,Xgp,XwU⟩,⟨(R u8 XhZ 8),(R Xcw u97 97),XfG,Xth⟩,⟨(R (R XkI u17 17) u22 22),Xmg,Xld,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xmf 86),Xct,(R Xdo u128 128),(R (R Xvj u23 23) u87 87)⟩⟩,⟨⟨⟨Xau,(R (R (R XwF u16 16) u64 64) u128 128),Xau,Xau⟩,(R u12 Xht 12),Xhr,Xvr⟩,⟨(R u42 (R u12 Xbh 12) 42),(R XkJ u44 44),XgC,Xto⟩,⟨(R (R XlH u81 81) u87 87),(R u8 Xfd 8),XfY,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u8 Xbx 8),(R u45 XcH 45),XuG,(R (R XvV u64 64) u128 128)⟩⟩,⟨⟨⟨(R u12 (R u8 XaL 8) 12),(R (R (R Xup u30 30) u64 64) u128 128),(R u12 (R u8 XaL 8) 12),(R u12 (R u8 XaL 8) 12)⟩,XeM,Xgd,Xvu⟩,⟨(R (R (R u12 XcQ 12) u16 16) u44 44),XlI,(zl 55 0 [54,53,51,39,23] (by decide)),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XlU,(R u109 XdT 109),(R (R XcI u92 92) u128 128),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xkp,(R XcS u128 128),XsY,XvZ⟩⟩,⟨⟨⟨Xal,(R (R Xvv u64 64) u128 128),Xal,Xal⟩,(R (R (R XkS u16 16) u30 30) u64 64),XcC,XtZ⟩,⟨XlR,Xdq,(R Xjk u128 128),(R (R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R Xmc u92 92),(R u107 XcO 107),(R XdI u64 64),(R (R XuT u23 23) u87 87)⟩,⟨Xek,Xdn,XtF,(R (R Xwz u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xag,(R (R (R Xxb u64 64) u92 92) u128 128),Xag,Xag⟩,Xkl,Xkg,XvW⟩,⟨(R u8 XiR 8),Xdm,(R u86 Xjs 86),Xgt⟩,⟨(R Xmn u81 81),Xca,(R XlQ u106 106),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XjY 86),(R u109 Xlk 109),XeR,XtM⟩⟩,⟨⟨⟨XaW,Xws,XaW,XaW⟩,(R (R u29 (zl 28 0 [29,30,24,20,60] (by decide)) 29) u30 30),Xdg,XvB⟩,⟨XcF,(zu 35 1 [34,51,3] (by decide)),(R Xkr u87 87),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xmz,XfP,XjM,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xch 86),(R u109 Xdy 109),Xwu,(R (R (R XtS u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Xap u72 72),(R (R (R (R Xwt u30 30) u64 64) u92 92) u128 128),(R Xap u72 72),(R Xap u72 72)⟩,Xfz,XjQ,XoP⟩,⟨(R (R (R u12 XdG 12) u16 16) u44 44),Xhq,XgU,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XmH,(R (R u42 (R Xec u41 41) 42) u44 44),(R (R Xdz u92 92) u128 128),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xbe,Xmx,Xuy,Xtl⟩⟩,⟨⟨(R (R (zl 5 0 [4,1,13,21,37] (by decide)) u14 14) u22 22),XdH,Xds,Xuo⟩,⟨Xkw,XjP,XhP,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R (R XgP u17 17) u22 22) u23 23),Xlc,Xif,(R (R Xtf u23 23) u87 87)⟩,⟨Xcb,XjO,XsC,(R (R (R XsD u30 30) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xsz,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Xsz,Xsz⟩,XcN,XjX,Xwk⟩,⟨(R u8 XdD 8),(R (R Xex u92 92) u128 128),(R Xmh u22 22),XvI⟩,⟨(R (R (R Xlm u72 72) u76 76) u78 78),XhD,(R u42 XdF 42),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XcA 86),(R u45 (R XdO u41 41) 45),(R XdQ u128 128),(R (R Xvp u23 23) u87 87)⟩⟩,⟨⟨⟨Xam,(R (R (R XvU u16 16) u64 64) u128 128),Xam,Xam⟩,Xdb,XiN,XvK⟩,⟨Xks,XmP,(zl 54 0 [55,52,50,62,38] (by decide)),Xvd⟩,⟨(R Xcf u17 17),(R u8 XdC 8),Xhu,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XfE 86),(R u45 (R u42 (zu 45 0 [44,41,37] (by decide)) 42) 45),(zb 5 2 (by decide)),Xta⟩⟩,⟨⟨⟨Xad,(R (R (R Xwy u30 30) u64 64) u128 128),Xad,Xad⟩,(R u86 XgL 86),XeH,XvN⟩,⟨Xml,Xhi,Xdh,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xco,XbF,(R (R XjW u44 44) u64 64),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R XiO u17 17),(R (R Xep u16 16) u44 44),Xtz,(R (R Xtg u64 64) u128 128)⟩⟩,⟨⟨⟨XsA,(R (R (R Xux u30 30) u64 64) u128 128),XsA,XsA⟩,(R Xeo u93 93),XgR,Xxc⟩,⟨(R (R Xmv u78 78) u93 93),XjI,XkD,(R (R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xcy,(R (R u43 (R Xdu u41 41) 43) u44 44),(R u45 (R u29 Xkd 29) 45),(R (R XsE u23 23) u87 87)⟩,⟨(R XkC u92 92),XiT,XsO,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨Xar,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xar,Xar⟩,(R Xgu u92 92),XfD,XhL⟩,⟨(R (R Xkk u72 72) u87 87),(R u42 XdP 42),(R u86 XeQ 86),XeR⟩,⟨(R (R (R Xma u72 72) u76 76) u78 78),Xlu,Xcm,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xdr 86),XbJ,(R XeF u64 64),(R (R XuP u23 23) u87 87)⟩⟩,⟨⟨⟨Xac,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Xac,Xac⟩,(R u12 XgE 12),XbD,Xvc⟩,⟨XiX,XbY,XiQ,Xuh⟩,⟨(R (R XcU u81 81) u87 87),(R u8 Xhk 8),Xio,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u8 Xgq 8),XbV,Xur,(R (R Xti u64 64) u128 128)⟩⟩,⟨⟨⟨Xav,(R (R (R XwC u30 30) u64 64) u128 128),Xav,Xav⟩,(R u29 Xee 29),Xfu,Xvh⟩,⟨(R u12 (zu 11 0 [10,9,27] (by decide)) 12),XhU,XlX,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xdf,(R Xfm u72 72),(zu 59 1 [58,57,51] (by decide)),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R XmB u81 81) u93 93),XeX,XtT,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16)⟩⟩,⟨⟨⟨Xai,(R (R (R XuQ u30 30) u64 64) u128 128),Xai,Xai⟩,XeW,XeJ,(zb 51 4 (by decide))⟩,⟨(R Xdd u16 16),Xit,Xiy,(R (R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xdp,Xel,XkU,Xwc⟩,⟨(R Xdt u92 92),Xcx,(zb 25 1 (by decide)),Xuj⟩⟩⟩,⟨⟨⟨⟨Xaz,(R (R Xww u64 64) u128 128),Xaz,Xaz⟩,Xew,Xmo,XsG⟩,⟨(R u8 Xla 8),(R (R Xfs u97 97) u106 106),(R u86 XiG 86),Xus⟩,⟨(R u86 XiC 86),Xbo,Xdc,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xbn 86),Xfp,(R XvG u128 128),Xwh⟩⟩,⟨⟨⟨XaH,(R (R (R XuF u16 16) u64 64) u128 128),XaH,XaH⟩,(R u12 Xkt 12),Xcp,Xwv⟩,⟨(R (R (R XjU u76 76) u78 78) u106 106),(R XcJ u44 44),(R XbG u87 87),Xuw⟩,⟨XdJ,(R u8 XhX 8),Xja,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R Xeu u22 22) u23 23),(R u45 XfA 45),XvJ,(R (R Xwn u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 XaX 8),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u8 XaX 8),(R u8 XaX 8)⟩,(R u29 XhG 29),Xjg,XwB⟩,⟨(R (R (R u12 XfJ 12) u16 16) u44 44),XgA,(R XmM u64 64),(R (R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨XdR,(R u109 XgK 109),(R (R XfB u92 92) u128 128),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xcq,(R XfL u128 128),Xuk,XsV⟩⟩,⟨⟨⟨XaM,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u64 64) u128 128),XaM,XaM⟩,(R (R (R XcR u16 16) u30 30) u64 64),Xiv,Xvm⟩,⟨XjE,Xjf,(R Xmk u128 128),(R (R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R XdX u92 92),Xcl,(R (R Xjw u30 30) u64 64),(R (R XuX u23 23) u87 87)⟩,⟨Xhc,Xgb,(zb 26 4 (by decide)),(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xat,(R (R (R XtV u30 30) u64 64) u128 128),Xat,Xat⟩,Xck,Xfb,XsS⟩,⟨(R u8 XlN 8),(R Xga u33 33),Xmr,XvL⟩,⟨Xbu,XhN,(R XgG u106 106),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XbZ 86),Xdj,XtK,XvX⟩⟩,⟨⟨⟨Xan,(R (R Xtj u64 64) u128 128),Xan,Xan⟩,(R (R u29 Xim 29) u30 30),XfW,XwK⟩,⟨(R u43 (R u12 Xiz 12) 43),Xgo,(R Xcs u87 87),(R (R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨XbC,XiP,XmO,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xfc,(R u109 Xgl 109),Xtm,(R (R (R Xve u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R XaC u76 76),(R (R (R Xtk u64 64) u92 92) u128 128),(R XaC u76 76),(R XaC u76 76)⟩,Xlx,XmS,XwP⟩,⟨(R u45 (R u29 (zu 12 0 [14,28,44] (by decide)) 29) 45),Xih,XjT,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XbM,(R (R u42 (R XgT u41 41) 42) u44 44),Xgm,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xeb,(R u49 (R (R Xcn u17 17) u33 33) 49),XvF,(R (R Xut u64 64) u128 128)⟩⟩,⟨⟨(R u86 XkO 86),Xgy,(zu 53 0 [55,49,37] (by decide)),Xvw⟩,⟨(zl 14 1 [15,12,6,30,46] (by decide)),Xbc,(R u42 XkR 42),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R (R XjR u81 81) u87 87) u93 93),bk45.1.2.2.1.2.2,(R Xlg u128 128),(R (R XwV u23 23) u87 87)⟩,⟨XeS,XmQ,XtG,(R (R XtH u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xao,(R (R (R XuD u16 16) u64 64) u128 128),Xao,Xao⟩,XfI,XeP,(zb 31 3 (by decide))⟩,⟨(R (R Xms u72 72) u87 87),(R (R Xhn u92 92) u128 128),(R Xbp u22 22),XsH⟩,⟨(R (R (R Xdl u72 72) u76 76) u78 78),XkA,(R u42 Xgw 42),(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xfv 86),XgF,(R XjG u64 64),(R (R Xtx u23 23) u87 87)⟩⟩,⟨⟨⟨XaA,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),XaA,XaA⟩,(R u12 XfR 12),XlJ,XwX⟩,⟨Xfo,Xbl,(R XhY u23 23),(zb 61 3 (by decide))⟩,⟨XeZ,(R u8 Xgr 8),Xkv,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XiE 86),(R u45 (R u42 (zu 45 0 [44,41,61] (by decide)) 42) 45),(zb 5 4 (by decide)),(zp true [47,55,62] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XaF,XtW,XaF,XaF⟩,(R (R XjL u78 78) u93 93),XhB,XsM⟩,⟨Xbs,Xkf,(zu 55 0 [54,51,39] (by decide)),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xfk,XeC,(R (R XbW u44 44) u64 64),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XlK,(R (R (R Xhf u16 16) u44 44) u64 64),XuM,(R Xuq u16 16)⟩⟩,⟨⟨⟨Xas,(R (R (R XvD u30 30) u64 64) u128 128),Xas,Xas⟩,(R (R Xhe u87 87) u93 93),bk113.2.2.1.1.2.1,XtI⟩,⟨Xfi,XmI,XcE,(R (R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xft,Xgh,Xce,(R (R XuW u23 23) u87 87)⟩,⟨(R XcD u92 92),XlT,XtX,(R (R (R XwZ u64 64) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨XaG,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u64 64) u128 128),XaG,XaG⟩,(R Xjt u92 92),XiD,XwE⟩,⟨(R u8 Xcj 8),(R XgH u33 33),XkN,Xvo⟩,⟨XbX,Xgf,Xfh,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xge 86),XeE,Xhy,(R (R XvP u23 23) u87 87)⟩⟩,⟨⟨⟨Xaq,(R (R (R (R Xwm u16 16) u64 64) u92 92) u128 128),Xaq,Xaq⟩,(R u12 XmC 12),(zl 51 0 [50,49,55,59,35] (by decide)),Xwa⟩,⟨(R u42 (R u12 (zu 9 0 [8,11,41] (by decide)) 12) 42),XeO,XlM,Xvs⟩,⟨(R (R XfN u81 81) u87 87),(R u8 Xki 8),Xll,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xjr,XeN,XwH,(R (R Xtp u16 16) u92 92)⟩⟩,⟨⟨⟨XaI,(R (R (R XtJ u30 30) u64 64) u128 128),XaI,XaI⟩,(R u29 XgV 29),Xiu,XsZ⟩,⟨(R u12 Xcc 12),XcV,XdU,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XfV,(R Xij u72 72),(zu 59 1 [57,51,43] (by decide)),(R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R XbE u81 81) u93 93),(R XhR u128 128),Xvg,(R (R (R XtN u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨Xax,(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xax,Xax⟩,(R (R XhQ u16 16) u30 30),XhE,XsP⟩,⟨(R XfT u16 16),Xlr,(R Xdv u128 128),(R (R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xgc,XeT,XcT,(R (R Xwg u23 23) u87 87)⟩,⟨Xmi,Xir,XvH,(zp false [3,33,53] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 XaD 65) u81 81) u97 97),(R XuO u92 92),(R (R (R u65 XaD 65) u81 81) u97 97),(R (R (R u65 XaD 65) u81 81) u97 97)⟩,(zu 27 0 [26,25,19] (by decide)),Xbw,XtL⟩,⟨(R u8 Xda 8),(R (R Xiq u97 97) u106 106),(R u86 XlC 86),Xvy⟩,⟨(R u86 Xgn 86),Xha,XfS,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xei 86),bk109.1.2.1.1.2,XwS,Xvf⟩⟩,⟨⟨⟨Xak,(R (R (R Xva u16 16) u64 64) u128 128),Xak,Xak⟩,(R u29 (zu 28 0 [24,20,12] (by decide)) 29),Xfl,Xtn⟩,⟨(R (R (R XbT u76 76) u78 78) u106 106),(R XfC u44 44),(R XeD u87 87),XvC⟩,⟨Xgz,(R u8 XkY 8),XdW,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xhj 86),(R u45 XiA 45),XwW,(R (R (R Xvz u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R (R Xba u72 72) u76 76),(zp false [23,33,53] [] 0 0 (by decide)),(R (R Xba u72 72) u76 76),(R (R Xba u72 72) u76 76)⟩,(R u29 XkF 29),Xme,Xtr⟩,⟨(R (R u12 XiJ 12) u44 44),Xjy,(R Xbg u64 64),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XgI,(R u42 XmL 42),(R XiB u92 92),(R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (zl 25 0 [24,27,29,17,57] (by decide)) u30 30),(R XiL u128 128),XwA,(R (R Xuf u64 64) u128 128)⟩⟩,⟨⟨Xej,(R (R XfK u16 16) u64 64),Xlv,Xwl⟩,⟨XmF,Xmd,Xem,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R XmR u92 92),Xfg,(R (R Xmy u30 30) u64 64),(R (R XsR u23 23) u87 87)⟩,⟨(zl 26 0 [27,24,30,18,10] (by decide)),Xjd,XuU,(R XvE u16 16)⟩⟩⟩,⟨⟨⟨⟨XaT,(R (R XuA u64 64) u128 128),XaT,XaT⟩,(R u12 Xff 12),XhV,Xuc⟩,⟨(R u8 XdM 8),Xjc,Xbz,XwY⟩,⟨(R (R Xer u17 17) u23 23),(R u8 XkM 8),(R XjD u106 106),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XhM 86),(R u45 (R u42 (zu 45 0 [44,47,41] (by decide)) 42) 45),XbO,Xvn⟩⟩,⟨⟨⟨XaB,Xtw,XaB,XaB⟩,(R u86 XiY 86),XlW,XtA⟩,⟨(R u43 (R u12 Xdw 12) 43),Xjq,Xfn,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xey,XlL,Xbk,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R XhW u72 72) u87 87),(R u109 Xjn 109),Xuu,(R (R XwM u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R XaQ u72 72) u76 76),(R (R (R XuK u64 64) u92 92) u128 128),(R (R XaQ u72 72) u76 76),(R (R XaQ u72 72) u76 76)⟩,Xdx,Xbd,XtC⟩,⟨(R u45 (R u29 (zu 12 0 [4,28,44] (by decide)) 29) 45),XlV,XbS,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XeG,Xfx,Xjo,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XgS,Xfj,XwO,Xty⟩⟩,⟨⟨(R (R XcM u72 72) u78 78),Xjv,Xgg,(zb 54 2 (by decide))⟩,⟨Xcv,XdZ,(R u42 XcP 42),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XbP 86),XlP,(R Xde u128 128),(R (R XvY u23 23) u87 87)⟩,⟨XhO,Xbm,XbO,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 XaP 1) u17 17) u33 33),(R (R (R XuZ u64 64) u92 92) u128 128),(R (R (R u1 XaP 1) u17 17) u33 33),(R (R (R u1 XaP 1) u17 17) u33 33)⟩,(R XlD u92 92),XhK,Xtd⟩,⟨(R (R Xev u72 72) u87 87),(R (R Xkn u92 92) u128 128),(zu 53 1 [52,55,37] (by decide)),Xnn⟩,⟨(R (R XfZ u76 76) u78 78),XcB,(R u42 Xmu 42),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 (zu 21 1 [20,17,53] (by decide)) 86),XjC,(R XmG u64 64),(R (R XuJ u23 23) u87 87)⟩⟩,⟨⟨⟨XaN,(R (R (R Xua u16 16) u64 64) u128 128),XaN,XaN⟩,(R u12 XlO 12),Xjz,XsJ⟩,⟨Xil,Xeg,(R XkZ u23 23),Xwb⟩,⟨XhT,Xmq,Xcu,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XlB 86),Xbj,Xwp,(R (R XsQ u64 64) u128 128)⟩⟩,⟨⟨⟨XaR,(R (R Xvi u64 64) u128 128),XaR,XaR⟩,XmN,Xky,XtU⟩,⟨Xen,Xcg,XfX,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xig,(R Xkq u72 72),(R (R XhH u44 44) u64 64),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XdK,(R (R (zl 47 0 [46,45,39,63,15] (by decide)) u16 16) u64 64),XvM,(R XwG u16 16)⟩⟩,⟨⟨⟨XaS,(R (R (R XwN u30 30) u64 64) u128 128),XaS,XaS⟩,(R (R Xkb u87 87) u93 93),XjS,XuV⟩,⟨(R Xid u16 16),XbN,Xfy,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xis,Xmj,XeY,(R (R XvT u23 23) u87 87)⟩,⟨(R Xfw u92 92),XjF,Xvk,(R (R (R Xwe u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xaw,(R (R (R XuH u16 16) u64 64) u128 128),Xaw,Xaw⟩,(R Xmt u92 92),XlA,XuC⟩,⟨(R u8 Xfe 8),(R (R Xhw u97 97) u106 106),(R u86 XcL 86),Xwr⟩,⟨(R (R XhI u17 17) u22 22),Xji,Xic,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xjh 86),Xku,(R Xlp u128 128),(R (R XsN u23 23) u87 87)⟩⟩,⟨⟨⟨XaE,(R (R (R (R Xvx u16 16) u30 30) u64 64) u128 128),XaE,XaE⟩,(R u12 XbI 12),XeA,Xug⟩,⟨(R u42 (R u12 (zu 9 0 [11,1,41] (by decide)) 12) 42),(R XhJ u44 44),XdL,Xwx⟩,⟨(R XiM u81 81),Xci,Xdk,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u8 Xmp 8),(R u45 XkG 45),Xtu,(R (R XwR u64 64) u128 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Xay 8) 12),(R (R (R Xwo u64 64) u92 92) u128 128),(R u12 (R u8 Xay 8) 12),(R u12 (R u8 Xay 8) 12)⟩,XbU,Xls,Xul⟩,⟨(R u12 XeV 12),XfO,(R XjK u64 64),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XiV,(R Xli u72 72),(R XkH u128 128),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XeB,XkT,Xwf,Xvb⟩⟩,⟨⟨⟨XaU,(R (R Xwi u64 64) u128 128),XaU,XaU⟩,(R (R (zl 31 0 [30,29,27,23,63] (by decide)) u30 30) u64 64),XkB,(zb 52 3 (by decide))⟩,⟨(zl 14 0 [12,10,6,30,46] (by decide)),(zu 37 1 [39,45,5] (by decide)),(R Xgi u128 128),(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xje,XkQ,(R XfM u93 93),(R (R XtE u23 23) u87 87)⟩,⟨Xbq,Xlo,XwT,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨XsB,(R XvO u92 92),XsB,XsB⟩,(R u12 Xhm 12),Xet,XuY⟩,⟨(R u8 XfQ 8),Xln,(R u86 Xgs 86),XwI⟩,⟨(R u86 Xjp 86),XjZ,(R XiS u106 106),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XgZ 86),Xin,Xgt,Xtb⟩⟩,⟨⟨⟨XaK,Xud,XaK,XaK⟩,(R (R u29 (zl 28 0 [29,30,24,20,12] (by decide)) 29) u30 30),Xii,Xuv⟩,⟨(R (R (R XkE u76 76) u78 78) u106 106),XdA,(R Xhs u87 87),XwL⟩,⟨Xjx,XcY,XgM,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 Xkh 86),(R u109 Xly 109),XsI,(R (R (R XsL u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Xab u72 72) u76 76),(zp false [24,33,53] [] 0 0 (by decide)),(R (R Xab u72 72) u76 76),(R (R Xab u72 72) u76 76)⟩,(R u29 XcG 29),XdY,Xuz⟩,⟨(R (R (R u12 XlF 12) u16 16) u44 44),Xez,(R Xed u64 64),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XjH,(R (R u42 (R Xbf u41 41) 42) u44 44),(R (R Xlz u92 92) u128 128),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XmK,XlG,Xtq,Xvq⟩⟩,⟨⟨Xhb,(R (R (R XiK u16 16) u30 30) u64 64),(zu 53 0 [52,55,37] (by decide)),Xte⟩,⟨Xhv,XgO,XeU,(R (R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R Xbb u92 92),Xib,Xho,(R (R Xub u23 23) u87 87)⟩,⟨(zl 26 0 [27,24,30,18,58] (by decide)),XgN,Xxd,(R (R Xtc u16 16) u92 92)⟩⟩⟩,⟨⟨⟨⟨Xaj,(R (R (R XwQ u16 16) u64 64) u128 128),Xaj,Xaj⟩,Xia,XkW,Xwq⟩,⟨(R u8 XgD 8),Xmb,(zu 54 0 [55,52,38] (by decide)),XsK⟩,⟨(R (R Xhh u17 17) u23 23),XfF,XmE,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XkL 86),XiZ,XhL,XtP⟩⟩,⟨⟨⟨XaO,(R (R XuI u64 64) u128 128),XaO,XaO⟩,XlY,XjJ,(zb 42 3 (by decide))⟩,⟨Xgj,Xbv,Xik,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xhp,XgB,Xef,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XkX,Xmm,XvA,(R (R XwD u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Xaf u72 72) u76 76),(R (R (R Xwd u30 30) u64 64) u128 128),(R (R Xaf u72 72) u76 76),(R (R Xaf u72 72) u76 76)⟩,Xgk,(zl 52 0 [53,54,60,36,20] (by decide)),XuS⟩,⟨Xgx,XdS,XeL,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xhz,Xix,(R u45 (R u29 Xeq 29) 45),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XbR,Xie,XuR,(zp false [3,23,53] [] 0 0 (by decide))⟩⟩,⟨⟨XfH,(R Xmw u92 92),(zl 53 0 [52,55,49,61,37] (by decide)),Xts⟩,⟨Xfr,XgQ,(R u42 XiI 42),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u86 XhC 86),bk45.1.2.1.2.1,(R XfU u128 128),(R (R XsU u23 23) u87 87)⟩,⟨(zl 26 0 [24,30,18,10,58] (by decide)),Xeh,XtY,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p16054 ok16054)
